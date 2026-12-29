import CubeCount.Remainder

/-! # Return probabilities of the walk on the cube -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

theorem adjm_cube_pow (q n : ℕ) : ∀ a b : Fin q → Bool, (adjm (cube q) ^ n) a b =
    #{w : Fin n → Fin q | vec a + ∑ k, (Pi.single (w k) 1 : Fin q → ZMod 2) = vec b} := by
  induction n with
  | zero =>
    intro a b
    have hv : vec a = vec b ↔ a = b := by
      refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
      have := congrFun h i
      simp only [vec] at this
      cases h1 : a i <;> cases h2 : b i <;> simp_all
    rw [pow_zero, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · have : ¬vec a = vec b := fun e => h (hv.mp e)
      simp [h, this]
  | succ n ih =>
    intro a b
    rw [pow_succ', Matrix.mul_apply]
    have h1 : ∑ c, adjm (cube q) a c * (adjm (cube q) ^ n) c b =
        ∑ i, (adjm (cube q) ^ n) (flip i a) b := by
      have : ∀ c, adjm (cube q) a c * (adjm (cube q) ^ n) c b =
          if (cube q).Adj a c then (adjm (cube q) ^ n) c b else 0 := fun c => by
        rw [adjm, Matrix.of_apply]; split_ifs <;> simp
      rw [sum_congr rfl fun c _ => this c, ← sum_filter]
      have h2 : (univ.filter fun c => (cube q).Adj a c) = univ.image fun i => flip i a := by
        ext c; simp [cube_adj, eq_comm]
      rw [h2, sum_image fun i _ j _ h => flip_index h]
    rw [h1, sum_congr rfl fun i _ => ih (flip i a) b, ← Nat.cast_sum, ← card_sigma]
    norm_cast
    refine card_nbij' (fun p => Fin.cons p.1 p.2) (fun w => ⟨w 0, fun k => w k.succ⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, w⟩ hp
      have h3 := (mem_filter.mp (mem_sigma.mp hp).2).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Fin.sum_univ_succ, ← add_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← vec_flip]; exact h3
    · intro w hw
      have h3 := (mem_filter.mp hw).2
      rw [Fin.sum_univ_succ, ← add_assoc, ← vec_flip] at h3
      exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h3⟩⟩
    · rintro ⟨i, w⟩ _; simp
    · intro w _; exact Fin.cons_self_tail w

theorem trace_cube (q n : ℕ) : trace (adjm (cube q) ^ n) = 2 ^ q * (evenWords q n).card := by
  rw [trace]
  have : ∀ a, (adjm (cube q) ^ n).diag a = (evenWords q n).card := fun a => by
    rw [Matrix.diag_apply, adjm_cube_pow, evenWords]
    congr 2
    ext w; simp
  rw [sum_congr rfl fun a _ => this a]
  simp

/-- The return probability decreases along even times. -/
theorem evenWords_mono (q k : ℕ) :
    ((evenWords q (2 * k + 2)).card : ℝ) ≤ q ^ 2 * (evenWords q (2 * k)).card := by
  have hsum : ∀ a, ∑ b, adjm (cube q) a b = q := fun a => by
    simp only [adjm, Matrix.of_apply]
    rw [← sum_filter, sum_const, card_nbrs]; simp
  have hsum' : ∀ b, ∑ a, adjm (cube q) a b = q := fun b => by
    rw [← hsum b]
    refine sum_congr rfl fun a _ => ?_
    conv_lhs => rw [← adjm_transpose]
    rfl
  have h1 := hs_mul_le (M := adjm (cube q)) adjm_nonneg (κ := q) (Nat.cast_nonneg q)
    (fun a => (hsum a).le) (fun b => (hsum' b).le) (adjm (cube q) ^ k)
  rw [← pow_succ, hs_adjm_pow, hs_adjm_pow, trace_cube, trace_cube] at h1
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) h2
  ring

theorem evenWords_odd (q k : ℕ) : (evenWords q (2 * k + 1)).card = 0 := by
  induction k with
  | zero =>
    have := card_evenWords_le q 1
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    have h := (mem_filter.mp hw).2
    rw [Fin.sum_univ_one] at h
    have := congrFun h (w 0)
    simp at this
  | succ k ih =>
    have := card_evenWords_step q (2 * k + 1)
    rw [ih, mul_zero] at this
    exact Nat.le_zero.mp this

/-- Closed walks against `(q/e) ^ l`, for short lengths. -/
theorem evenWords_short {q : ℕ} (hq : 0 < q) (k : ℕ) (hk : 32 * (2 * k + 4) ≤ q) :
    ((evenWords q (2 * k + 4)).card : ℝ) * (Real.exp 1 / q) ^ (2 * k + 4) ≤
      180 / q ^ 2 * (1 / 4) ^ k := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := Real.exp_pos 1
  have he2 : Real.exp 1 ^ 2 ≤ 7.4 := by nlinarith [Real.exp_one_lt_d9]
  have step : ∀ l : ℕ, ((evenWords q (l + 2)).card : ℝ) * (Real.exp 1 / q) ^ (l + 2) ≤
      ((l + 1) * Real.exp 1 ^ 2 / q) * ((evenWords q l).card * (Real.exp 1 / q) ^ l) := by
    intro l
    have h1 : ((evenWords q (l + 2)).card : ℝ) ≤ (l + 1) * q * (evenWords q l).card := by
      exact_mod_cast card_evenWords_step q l
    calc _ ≤ ((l + 1) * q * (evenWords q l).card) * (Real.exp 1 / q) ^ (l + 2) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  induction k with
  | zero =>
    have h0 : ((evenWords q 0).card : ℝ) ≤ 1 := by simpa using card_evenWords_le q 0
    have h1 := step 0
    have h2 := step 2
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] at h1
    rw [pow_zero, mul_one]
    refine h2.trans ?_
    have h3 : ((evenWords q 2).card : ℝ) * (Real.exp 1 / q) ^ 2 ≤ Real.exp 1 ^ 2 / q := by
      refine h1.trans (mul_le_of_le_one_right (by positivity) h0)
    calc _ ≤ (((2 : ℕ) + 1) * Real.exp 1 ^ 2 / q) * (Real.exp 1 ^ 2 / q) := by gcongr
      _ = 3 * (Real.exp 1 ^ 2 * Real.exp 1 ^ 2) / q ^ 2 := by push_cast; field_simp; ring
      _ ≤ 3 * (7.4 * 7.4) / q ^ 2 := by gcongr
      _ ≤ _ := by gcongr; norm_num
  | succ k ih =>
    have h1 := step (2 * k + 4)
    rw [show 2 * (k + 1) + 4 = 2 * k + 4 + 2 by ring]
    refine h1.trans ?_
    have h2 := ih (by omega)
    have h3 : (((2 * k + 4 : ℕ) : ℝ) + 1) * Real.exp 1 ^ 2 / q ≤ 1 / 4 := by
      rw [div_le_iff₀ hq']
      have h4 : 32 * (((2 * k + 4 : ℕ) : ℝ) + 1) ≤ q := by
        have : 32 * (2 * k + 4 + 1) ≤ q := by omega
        exact_mod_cast this
      nlinarith
    refine (mul_le_mul h3 h2 (by positivity) (by norm_num)).trans_eq ?_
    rw [pow_succ (1 / 4 : ℝ) k]; ring

/-- Return probabilities for long times. -/
theorem evenWords_long {q : ℕ} (hq : 256 ≤ q) {l : ℕ} (hl : q ≤ 32 * l) :
    ((evenWords q l).card : ℝ) / q ^ l ≤ Real.exp (-(q / 64)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  swap
  · rw [evenWords_odd]; simp; positivity
  -- compare with an even time near `q / 32`
  obtain ⟨j, hj⟩ : ∃ j, j = q / 64 - 2 := ⟨_, rfl⟩
  have hjk : j + 2 ≤ k := by omega
  have mono : ∀ i, ((evenWords q (2 * (j + 2 + i))).card : ℝ) / q ^ (2 * (j + 2 + i)) ≤
      ((evenWords q (2 * (j + 2))).card : ℝ) / q ^ (2 * (j + 2)) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      refine le_trans ?_ ih
      have := evenWords_mono q (j + 2 + i)
      rw [show 2 * (j + 2 + (i + 1)) = 2 * (j + 2 + i) + 2 by ring, div_le_div_iff₀ (by positivity)
        (by positivity)]
      calc _ ≤ (q : ℝ) ^ 2 * (evenWords q (2 * (j + 2 + i))).card * q ^ (2 * (j + 2 + i)) := by gcongr
        _ = _ := by ring
  have h1 := mono (k - (j + 2))
  rw [Nat.add_sub_cancel' hjk] at h1
  refine h1.trans ?_
  have h2 := evenWords_short (by omega) j (show 32 * (2 * j + 4) ≤ q by omega)
  rw [show 2 * (j + 2) = 2 * j + 4 by ring]
  have h3 : ((evenWords q (2 * j + 4)).card : ℝ) / q ^ (2 * j + 4) =
      (evenWords q (2 * j + 4)).card * (Real.exp 1 / q) ^ (2 * j + 4) *
        Real.exp (-(2 * j + 4 : ℕ)) := by
    rw [div_pow, ← Real.exp_natCast_mul, Real.exp_neg, mul_one]; field_simp
  rw [h3]
  have h4 : 180 / (q : ℝ) ^ 2 * (1 / 4) ^ j ≤ 1 := by
    have a1 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have a2 : 180 / (q : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (256 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    calc _ ≤ (1 : ℝ) * 1 := by gcongr
      _ = 1 := by norm_num
  calc _ ≤ 1 * Real.exp (-(2 * j + 4 : ℕ)) :=
        mul_le_mul_of_nonneg_right (h2.trans h4) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [one_mul, Real.exp_le_exp, neg_le_neg_iff]
      have : q ≤ 64 * (2 * j + 4) := by omega
      have : (q : ℝ) ≤ 64 * (2 * j + 4 : ℕ) := by exact_mod_cast this
      linarith

/-- Elementary symmetric functions. -/
theorem esymm_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (t : ℕ) : ∑ T ∈ s.powersetCard t, ∏ i ∈ T, x i ≤ (∑ i ∈ s, x i) ^ t / t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : ((t : ℝ) + 1) * ∑ T ∈ s.powersetCard (t + 1), ∏ i ∈ T, x i =
        ∑ T ∈ s.powersetCard (t + 1), ∑ i ∈ T, x i * ∏ j ∈ T.erase i, x j := by
      rw [mul_sum]
      refine sum_congr rfl fun T hT => ?_
      rw [sum_congr rfl fun i hi => mul_prod_erase T x hi, sum_const, (mem_powersetCard.mp hT).2]
      simp
    have h2 : ∑ T ∈ s.powersetCard (t + 1), ∑ i ∈ T, x i * ∏ j ∈ T.erase i, x j ≤
        ∑ i ∈ s, ∑ T ∈ s.powersetCard t, x i * ∏ j ∈ T, x j := by
      rw [sum_sigma', sum_sigma']
      refine sum_le_sum_of_injOn (fun p => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨T, i⟩ hp ⟨T', i'⟩ hp' h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, h⟩ := h
        have a := (mem_sigma.mp hp).2
        have b := (mem_sigma.mp hp').2
        simp only at a b
        have : T = T' := by rw [← insert_erase a, h, insert_erase b]
        rw [this]
      · intro z hz
        obtain ⟨⟨T, i⟩, hp, rfl⟩ := mem_image.mp hz
        obtain ⟨a, b⟩ := mem_sigma.mp hp
        obtain ⟨c, d⟩ := mem_powersetCard.mp a
        simp only at b c d ⊢
        exact mem_sigma.mpr ⟨c b, mem_powersetCard.mpr ⟨(erase_subset _ _).trans c, by
          rw [card_erase_of_mem b, d]; rfl⟩⟩
      · intro z _; exact le_rfl
      · rintro ⟨i, T⟩ hz _
        obtain ⟨a, b⟩ := mem_sigma.mp hz
        exact mul_nonneg (hx i a) (prod_nonneg fun j hj => hx j ((mem_powersetCard.mp b).1 hj))
    simp only [← mul_sum, ← sum_mul] at h2
    have h3 : (0 : ℝ) ≤ ∑ i ∈ s, x i := sum_nonneg hx
    have h4 := h1.le.trans (h2.trans (mul_le_mul_of_nonneg_left ih h3))
    have h5 : (0 : ℝ) < t + 1 := by positivity
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) h5
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

end CubeCount
