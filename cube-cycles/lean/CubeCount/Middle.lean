import CubeCount.Returns

/-! # Covers with many short or intermediate cycles are rare (Lemma 3.2) -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-! ### Short cycles -/

theorem le_gr {q : ℕ} (hq : 0 < q) : (q : ℝ) / Real.exp 1 ≤ gr q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc (q : ℝ) / Real.exp 1 = Real.exp (Real.log q - 1) := by rw [Real.exp_sub, Real.exp_log hq']
    _ ≤ _ := by
      rw [gr, Real.exp_le_exp]
      have : (0 : ℝ) ≤ 2 ^ 32 * (q : ℝ) ^ (-(11 / 10) : ℝ) := by positivity
      linarith

/-- The cycles with a given range of lengths. -/
noncomputable def cycR (q a b : ℕ) : Finset (Perm (Fin q → Bool)) :=
  (cyc₃ q).filter fun c => a < c.supportFinset.card ∧ c.supportFinset.card ≤ b

theorem mem_cycR {q a b : ℕ} {c : Perm (Fin q → Bool)} : c ∈ cycR q a b ↔
    c ∈ cyc₃ q ∧ a < c.supportFinset.card ∧ c.supportFinset.card ≤ b := by simp [cycR]

theorem sum_cycR_le {q a b : ℕ} (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) :
    ∑ c ∈ cycR q a b, f c.supportFinset.card ≤
      ∑ l ∈ Ioc a b, 2 ^ q * ((evenWords q l).card * f l) := by
  rw [← sum_fiberwise_of_maps_to (t := Ioc a b) (g := fun c => c.supportFinset.card)
    fun c hc => mem_Ioc.mpr (mem_cycR.mp hc).2]
  refine sum_le_sum fun l _ => ?_
  rw [sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2], sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf l)
  have h1 := card_cycles_le_words q l
  have h2 : ((cycR q a b).filter fun c => c.supportFinset.card = l).card ≤ 2 ^ q *
      (evenWords q l).card := by
    refine le_trans (card_le_card fun c hc => ?_) h1
    obtain ⟨h3, h4⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_cycR.mp h3).1).1, h4⟩
  exact_mod_cast h2

theorem sum_short₃ {q L : ℕ} (hq : 0 < q) (hL : 32 * L ≤ q) :
    ∑ c ∈ cyc₃ q ∩ cycR q 2 L, (gr q ^ c.supportFinset.card)⁻¹ ≤ 2 ^ q * (720 / q ^ 2) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := Real.exp_pos 1
  have hg := le_gr hq
  have h1 : ∑ c ∈ cyc₃ q ∩ cycR q 2 L, (gr q ^ c.supportFinset.card)⁻¹ ≤
      ∑ c ∈ cycR q 2 L, (Real.exp 1 / q) ^ c.supportFinset.card := by
    refine (sum_le_sum fun c _ => ?_).trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun c _ _ => by positivity)
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr (gr_pos q).le) ?_ _
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hg
  refine h1.trans ((sum_cycR_le (fun l => (Real.exp 1 / q) ^ l) fun l => by positivity).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∀ l ∈ Ioc 2 L, ((evenWords q l).card : ℝ) * (Real.exp 1 / q) ^ l ≤
      2880 / q ^ 2 * (1 / 2) ^ l := by
    intro l hl
    obtain ⟨h3, h4⟩ := mem_Ioc.mp hl
    rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have h5 := evenWords_short hq j (by omega)
      rw [show 2 * (j + 2) = 2 * j + 4 by ring]
      refine h5.trans_eq ?_
      rw [pow_add, pow_mul]
      norm_num
      ring
    · rw [evenWords_odd]; simp; positivity
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  have h3 : ∑ l ∈ Ioc 2 L, (1 / 2 : ℝ) ^ l ≤ 1 / 4 := by
    have h4 : Ioc 2 L = Ico 3 (L + 1) := by ext x; rw [mem_Ioc, mem_Ico]; omega
    rw [h4]
    refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
    norm_num
  calc 2880 / (q : ℝ) ^ 2 * ∑ l ∈ Ioc 2 L, (1 / 2 : ℝ) ^ l ≤ 2880 / (q : ℝ) ^ 2 * (1 / 4) := by gcongr
    _ = _ := by ring

theorem card_univ_cube (q : ℕ) : (univ : Finset (Fin q → Bool)).card = 2 ^ q := by simp

theorem short₃_rare {q L b : ℕ} (hq : 4 ≤ q) (hL : 32 * L ≤ q) (hb : 0 < b) :
    (#{σ ∈ covers₂ (cube q) | b ≤ (σ.cycleFactorsFinset ∩ cycR q 2 L).card} : ℝ) ≤
      (2 ^ q * (2160 / q ^ 2) / b) ^ b * gr q ^ 2 ^ q := by
  have h := card_marked (cyc₃ q) (cycR q 2 L) (M := 1) (g := gr q) zero_le_one (gr_pos q)
    (fun U => by rw [one_mul]; exact cov₂_le hq U) b univ
  rw [cov₃_univ, one_mul, card_univ_cube] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (gr_pos q).le _))
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 : (0 : ℝ) < ((b : ℝ) / Real.exp 1) ^ b := by positivity
  have he := Real.exp_one_lt_d9
  have hg := gr_pos q
  calc _ ≤ (2 ^ q * (720 / (q : ℝ) ^ 2)) ^ b / ((b : ℝ) / Real.exp 1) ^ b := by
        refine div_le_div₀ (by positivity) ?_ h2 (factorial_ge b)
        exact pow_le_pow_left₀ (sum_nonneg fun c _ => inv_nonneg.mpr (pow_nonneg hg.le _)) (sum_short₃ (by omega) hL) b
    _ = (2 ^ q * (720 * Real.exp 1 / (q : ℝ) ^ 2) / b) ^ b := by
        rw [← div_pow]; congr 1; field_simp
    _ ≤ _ := by gcongr; linarith

/-! ### Completions of a set of cycles -/

/-- Twice the number of edges inside a set. -/
def e₂ {q : ℕ} (W : Finset (Fin q → Bool)) : ℕ := ∑ w ∈ W, #{u ∈ W | (cube q).Adj w u}

theorem G_le_linear {q r : ℕ} (hq : 8 ≤ q) (hr : r ≤ q) :
    G r ≤ Real.log q - 2 + r / q + 16 * Real.log q / q := by
  have hq' : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 2.07 ≤ Real.log q := by
    have h1 : Real.log 8 ≤ Real.log q := Real.log_le_log (by norm_num) hq'
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hpos : 0 ≤ (r : ℝ) / q + 16 * Real.log q / q := by positivity
  rcases r.eq_zero_or_pos with rfl | hr0
  · have : G 0 = 0 := by simp [G]
    rw [this]; linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr0' : (0 : ℝ) < r := by linarith
  rcases le_or_gt q (8 * r) with h | h
  · have h1 := G_le hr0
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r / q by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at h2
    have h3 : (1 + Real.log r) / r ≤ 16 * Real.log q / q := by
      have a1 : Real.log r ≤ Real.log q := Real.log_le_log hr0' (by exact_mod_cast hr)
      have a2 : (q : ℝ) ≤ 8 * r := by exact_mod_cast h
      rw [div_le_div_iff₀ hr0' (by linarith)]
      calc (1 + Real.log r) * q ≤ (2 * Real.log q) * (8 * r) := by
            refine mul_le_mul (by linarith) a2 (by linarith) (by linarith)
        _ = _ := by ring
    linarith
  · -- few neighbours
    have h1 : G r ≤ Real.log r := by
      rw [G, div_le_iff₀ hr0', mul_comm, ← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast r.factorial_pos) (by
        exact_mod_cast r.factorial_le_pow)
    have h2 : Real.log r ≤ Real.log q - 2.07 := by
      have a1 : (r : ℝ) ≤ q / 8 := by
        rw [le_div_iff₀ (by norm_num)]
        have : 8 * r ≤ q := h.le
        have : ((8 * r : ℕ) : ℝ) ≤ q := by exact_mod_cast this
        push_cast at this; linarith
      have a2 := Real.log_le_log hr0' a1
      rw [Real.log_div (by linarith) (by norm_num)] at a2
      have a3 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    linarith

theorem completions_le {q : ℕ} (hq : 8 ≤ q) (W : Finset (Fin q → Bool)) :
    ((cov (graphCycles (cube q)) Wᶜ).card : ℝ) ≤ Real.exp (2 ^ q * (Real.log q - 1) -
      W.card * Real.log q + e₂ W / q + 2 ^ q * (16 * Real.log q / q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  refine (card_cov_le_sum Wᶜ).trans (Real.exp_le_exp.mpr ?_)
  -- degrees inside the complement
  have h1 : ∀ u, #{w ∈ Wᶜ | (cube q).Adj u w} + #{w ∈ W | (cube q).Adj u w} = q := by
    intro u
    rw [← card_union_of_disjoint, ← filter_union]
    · rw [union_comm, union_compl]; exact card_nbrs u
    · exact disjoint_filter_filter (disjoint_compl_left)
  have h2 : ∑ u ∈ Wᶜ, G (#{w ∈ Wᶜ | (cube q).Adj u w}) ≤ ∑ u ∈ Wᶜ, (Real.log q - 1 +
      16 * Real.log q / q - (#{w ∈ W | (cube q).Adj u w} : ℝ) / q) := by
    refine sum_le_sum fun u _ => ?_
    have h3 := h1 u
    have h4 := G_le_linear hq (show #{w ∈ Wᶜ | (cube q).Adj u w} ≤ q by omega)
    have h5 := congrArg (Nat.cast (R := ℝ)) h3
    rw [Nat.cast_add] at h5
    refine h4.trans_eq ?_
    have h6 : (#{w ∈ Wᶜ | (cube q).Adj u w} : ℝ) / q =
        1 - (#{w ∈ W | (cube q).Adj u w} : ℝ) / q := by
      rw [eq_sub_iff_add_eq, ← add_div, h5, div_self hq'.ne']
    rw [h6]; ring
  refine h2.trans ?_
  -- edges between `W` and its complement
  have h3 : ∑ u ∈ Wᶜ, #{w ∈ W | (cube q).Adj u w} + e₂ W = q * W.card := by
    have h4 : ∑ u ∈ Wᶜ, #{w ∈ W | (cube q).Adj u w} = ∑ w ∈ W, #{u ∈ Wᶜ | (cube q).Adj w u} := by
      simp only [card_filter]
      rw [sum_comm]
      simp only [(cube q).adj_comm]
    rw [h4, e₂, ← sum_add_distrib, sum_congr rfl fun w _ => h1 w, sum_const, smul_eq_mul, mul_comm]
  have h5 := congrArg (Nat.cast (R := ℝ)) h3
  push_cast at h5
  have h6 : (Wᶜ.card : ℝ) = 2 ^ q - W.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ W), card_cube]; push_cast; rfl
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h6, ← sum_div]
  have h7 : (∑ u ∈ Wᶜ, (#{w ∈ W | (cube q).Adj u w} : ℝ)) / q = W.card - e₂ W / q := by
    rw [eq_sub_iff_add_eq, ← add_div, h5]; field_simp
  rw [h7]
  have h8 : 0 ≤ (W.card : ℝ) * (16 * Real.log q / q) := by positivity
  nlinarith

/-! ### Choosing cycles with few edges between them -/

/-- Edges from one set to another. -/
def cross {q : ℕ} (C W : Finset (Fin q → Bool)) : ℕ := ∑ w ∈ C, #{u ∈ W | (cube q).Adj w u}

theorem cross_comm {q : ℕ} (C W : Finset (Fin q → Bool)) : cross C W = cross W C := by
  simp only [cross, card_filter]
  rw [sum_comm]
  simp only [(cube q).adj_comm]

theorem e₂_union {q : ℕ} {C W : Finset (Fin q → Bool)} (h : Disjoint C W) :
    e₂ (C ∪ W) = e₂ C + e₂ W + 2 * cross C W := by
  have h1 : ∀ w, #{u ∈ C ∪ W | (cube q).Adj w u} =
      #{u ∈ C | (cube q).Adj w u} + #{u ∈ W | (cube q).Adj w u} := fun w => by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rw [e₂, sum_union h]
  simp only [h1, sum_add_distrib]
  have h2 := cross_comm C W
  rw [cross, cross] at h2
  rw [e₂, e₂, cross]
  omega

/-- A set of `n` vertices spans few edges, since two vertices have at most two common neighbours. -/
theorem e₂_le {q : ℕ} (C : Finset (Fin q → Bool)) {L Y : ℕ} (hL : C.card ≤ L)
    (hY : 2 * L ^ 3 + L * Y ≤ Y ^ 2) (hYL : L ≤ Y) : e₂ C ≤ Y := by
  have h1 : (e₂ C) ^ 2 ≤ C.card * ∑ w ∈ C, #{u ∈ C | (cube q).Adj w u} ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq C (fun _ => 1) fun w => #{u ∈ C | (cube q).Adj w u}
    simpa [e₂] using this
  have h2 : ∑ w ∈ C, #{u ∈ C | (cube q).Adj w u} ^ 2 ≤ 2 * C.card ^ 2 + e₂ C := by
    have h3 : ∀ w, #{u ∈ C | (cube q).Adj w u} ^ 2 =
        ∑ u ∈ C, ∑ u' ∈ C, if (cube q).Adj w u ∧ (cube q).Adj w u' then 1 else 0 := by
      intro w
      rw [sq, card_filter, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_
      split_ifs <;> simp_all
    simp only [h3]
    rw [sum_comm]
    have h4 : ∀ u ∈ C, ∑ w ∈ C, ∑ u' ∈ C, (if (cube q).Adj w u ∧ (cube q).Adj w u' then 1 else 0) ≤
        2 * C.card + #{w ∈ C | (cube q).Adj u w} := by
      intro u hu
      rw [sum_comm, ← add_sum_erase C _ hu, add_comm]
      refine add_le_add ?_ ?_
      · refine (sum_le_card_nsmul _ _ 2 fun u' hu' => ?_).trans ?_
        · rw [← card_filter]
          refine le_trans (card_le_card fun w hw => ?_) (cube_co u u' (mem_erase.mp hu').1.symm)
          obtain ⟨_, a, b⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_univ _, a.symm, b.symm⟩
        · rw [smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
      · rw [← card_filter]
        refine card_le_card fun w hw => ?_
        obtain ⟨a, b, _⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨a, b.symm⟩
    refine (sum_le_sum h4).trans_eq ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, e₂]
    ring
  by_contra hn
  push Not at hn
  have h5 : (e₂ C) ^ 2 ≤ L * (2 * L ^ 2 + e₂ C) := by
    refine h1.trans (Nat.mul_le_mul hL (h2.trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)) _
  nlinarith

/-- The vertices of a set of cycles. -/
def verts {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (Perm V)) : Finset V :=
  T.biUnion fun c => c.supportFinset

theorem select {q L Y b : ℕ} (B : Finset (Perm (Fin q → Bool)))
    (hdis : ∀ c ∈ B, ∀ c' ∈ B, c ≠ c' → Disjoint c.supportFinset c'.supportFinset)
    (hL : ∀ c ∈ B, c.supportFinset.card ≤ L) (hY : 2 * L ^ 3 + L * Y ≤ Y ^ 2) (hYL : L ≤ Y)
    (hb : b ≤ B.card) (t : ℕ) (ht : 2 * t ≤ b) :
    ∃ T ⊆ B, T.card = t ∧ b * e₂ (verts T) ≤ t * (b * Y + 4 * t * L * q) := by
  induction t with
  | zero => exact ⟨∅, by simp, rfl, by simp [verts, e₂]⟩
  | succ t ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih (by omega)
    have hW : (verts T).card ≤ t * L := by
      refine (card_biUnion_le).trans ((sum_le_card_nsmul _ _ L fun c hc => hL c (h1 hc)).trans_eq ?_)
      rw [h2, smul_eq_mul]
    -- a cycle with few edges to the chosen ones
    have hne : (B \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset h1]; omega
    obtain ⟨c, hc, hmin⟩ := exists_min_image (B \ T) (fun c => cross c.supportFinset (verts T)) hne
    obtain ⟨hcB, hcT⟩ := mem_sdiff.mp hc
    have h4 : (B \ T).card * cross c.supportFinset (verts T) ≤ t * L * q := by
      calc (B \ T).card * cross c.supportFinset (verts T) ≤
          ∑ c' ∈ B \ T, cross c'.supportFinset (verts T) := by
            rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
        _ = ∑ c' ∈ B \ T, ∑ w ∈ verts T, #{u ∈ c'.supportFinset | (cube q).Adj w u} :=
            sum_congr rfl fun c' _ => cross_comm _ _
        _ = ∑ w ∈ verts T, ∑ c' ∈ B \ T, #{u ∈ c'.supportFinset | (cube q).Adj w u} := sum_comm
        _ ≤ ∑ _w ∈ verts T, q := by
            refine sum_le_sum fun w _ => ?_
            rw [← card_biUnion]
            · refine (card_le_card fun u hu => ?_).trans_eq (card_nbrs w)
              obtain ⟨c', _, h5⟩ := mem_biUnion.mp hu
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h5).2⟩
            · intro c1 h5 c2 h6 h7
              exact disjoint_filter_filter (hdis c1 (mem_sdiff.mp h5).1 c2 (mem_sdiff.mp h6).1 h7)
        _ ≤ t * L * q := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hW
    have h5 : b * cross c.supportFinset (verts T) ≤ 2 * (t * L * q) := by
      have : b ≤ 2 * (B \ T).card := by rw [card_sdiff_of_subset h1]; omega
      calc b * cross c.supportFinset (verts T) ≤
          2 * (B \ T).card * cross c.supportFinset (verts T) := Nat.mul_le_mul_right _ this
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h4
    have hd : Disjoint c.supportFinset (verts T) := by
      rw [verts, disjoint_biUnion_right]
      exact fun c' hc' => hdis c hcB c' (h1 hc') fun e => hcT (e ▸ hc')
    refine ⟨insert c T, insert_subset hcB h1, by rw [card_insert_of_notMem hcT, h2], ?_⟩
    have h6 : verts (insert c T) = c.supportFinset ∪ verts T := by rw [verts, biUnion_insert]; rfl
    rw [h6, e₂_union hd]
    have h7 := Nat.mul_le_mul_left b (e₂_le c.supportFinset (hL c hcB) hY hYL)
    have h8 : t * (4 * t * L * q) + 4 * (t * L * q) ≤ (t + 1) * (4 * (t + 1) * L * q) := by
      nlinarith [Nat.zero_le (t * L * q), Nat.zero_le (L * q)]
    nlinarith

/-- Fix the points of an invariant set. -/
def cut {V : Type*} [DecidableEq V] (σ : Perm V) (W : Finset V) (h : ∀ v, σ v ∈ W ↔ v ∈ W) :
    Perm V where
  toFun v := if v ∈ W then v else σ v
  invFun v := if v ∈ W then v else σ⁻¹ v
  left_inv v := by
    by_cases hv : v ∈ W
    · simp [hv]
    · have : σ v ∉ W := fun e => hv ((h v).mp e)
      simp only [hv, this, ite_false, inv_ap]
  right_inv v := by
    by_cases hv : v ∈ W
    · simp [hv]
    · have : σ⁻¹ v ∉ W := fun e => hv (by have := (h (σ⁻¹ v)).mpr e; rwa [ap_inv] at this)
      simp only [hv, this, ite_false, ap_inv]

theorem cut_apply {V : Type*} [DecidableEq V] {σ : Perm V} {W : Finset V}
    {h : ∀ v, σ v ∈ W ↔ v ∈ W} (v : V) : cut σ W h v = if v ∈ W then v else σ v := rfl

theorem verts_invariant {V : Type*} [Fintype V] [DecidableEq V] {σ : Perm V} {T : Finset (Perm V)}
    (hT : T ⊆ σ.cycleFactorsFinset) (v : V) : σ v ∈ verts T ↔ v ∈ verts T := by
  simp only [verts, mem_biUnion]
  exact exists_congr fun c => and_congr_right fun hc => mem_cycleFactorsFinset_supportFinset (hT hc) v

theorem containing_le {q : ℕ} (T : Finset (Perm (Fin q → Bool))) :
    (#{σ ∈ covers₂ (cube q) | T ⊆ σ.cycleFactorsFinset}) ≤
      (cov (graphCycles (cube q)) (verts T)ᶜ).card := by
  classical
  refine card_le_card_of_injOn (fun σ => if h : T ⊆ σ.cycleFactorsFinset then
    cut σ (verts T) (verts_invariant h) else 1) ?_ ?_
  · intro σ hσ
    obtain ⟨h1, h2⟩ := mem_filter.mp hσ
    have h1 := mem_covers₂.mp h1
    simp only [h2, dite_true]
    refine mem_cov_graph.mpr ⟨?_, fun v hv => ?_⟩
    · ext v
      rw [mem_supportFinset_iff, cut_apply, mem_compl]
      split_ifs with h
      · simp [h]
      · simpa [h] using (h1 v).1.ne'
    · rw [cut_apply, ite_eq_right (mem_compl.mp hv)]
      exact (h1 v).1
  · intro σ hσ σ' hσ' h
    have h2 := (mem_filter.mp hσ).2
    have h2' := (mem_filter.mp hσ').2
    simp only [h2, h2', dite_true] at h
    ext1 v
    by_cases hv : v ∈ verts T
    · obtain ⟨c, hc, h3⟩ := mem_biUnion.mp hv
      rw [← (mem_cycleFactorsFinset_iff.mp (h2 hc)).2 v h3,
        ← (mem_cycleFactorsFinset_iff.mp (h2' hc)).2 v h3]
    · have := congrArg (fun τ : Perm (Fin q → Bool) => τ v) h
      simpa only [cut_apply, hv, ite_false] using this

theorem factors_disjoint {V : Type*} [Fintype V] [DecidableEq V] {σ c c' : Perm V}
    (hc : c ∈ σ.cycleFactorsFinset) (hc' : c' ∈ σ.cycleFactorsFinset) (h : c ≠ c') :
    Disjoint c.supportFinset c'.supportFinset :=
  disjoint_iff_disjoint_supportFinset.mp (cycleFactorsFinset_pairwise_disjoint σ hc hc' h)

/-- **Intermediate cycles.** -/
theorem middle_rare {q L Y b t : ℕ} (hq : 256 ≤ q) (hY : 2 * L ^ 3 + L * Y ≤ Y ^ 2) (hYL : L ≤ Y)
    (hb0 : 0 < b) (ht0 : 0 < t) (ht : 2 * t ≤ b) :
    (#{σ ∈ covers₂ (cube q) | b ≤ (σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card} : ℝ) ≤
      Real.exp (2 ^ q * (Real.log q - 1) + 2 ^ q * (16 * Real.log q / q) +
        t * (Y + 4 * t * L * q / b) / q) * (2 ^ q * L * Real.exp (1 - q / 64) / t) ^ t := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht0
  set R := cycR q (q / 32) L with hR
  set A := Real.exp (2 ^ q * (Real.log q - 1) + 2 ^ q * (16 * Real.log q / q) +
        t * (Y + 4 * t * L * q / b) / q) with hA
  let good : Finset (Finset (Perm (Fin q → Bool))) :=
    (R.powersetCard t).filter fun T => b * e₂ (verts T) ≤ t * (b * Y + 4 * t * L * q)
  -- every cover contains a good set
  have h1 : (univ.filter fun σ => σ ∈ covers₂ (cube q) ∧ b ≤ (σ.cycleFactorsFinset ∩ R).card) ⊆
      good.biUnion fun T => (covers₂ (cube q)).filter fun σ => T ⊆ σ.cycleFactorsFinset := by
    intro σ hσ
    obtain ⟨h2, h3⟩ := (mem_filter.mp hσ).2
    obtain ⟨T, h4, h5, h6⟩ := select (σ.cycleFactorsFinset ∩ R)
      (fun c hc c' hc' h => factors_disjoint (mem_inter.mp hc).1 (mem_inter.mp hc').1 h)
      (fun c hc => (mem_cycR.mp (mem_inter.mp hc).2).2.2) hY hYL h3 t ht
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨h4.trans inter_subset_right, h5⟩, h6⟩, mem_filter.mpr ⟨h2, h4.trans inter_subset_left⟩⟩
  -- the number of covers that contain a good set
  have h2 : ∀ T ∈ good, ((#{σ ∈ covers₂ (cube q) | T ⊆ σ.cycleFactorsFinset} : ℕ) : ℝ) ≤
      A * ∏ c ∈ T, (1 / (q : ℝ)) ^ c.supportFinset.card := by
    intro T hT
    obtain ⟨h3, h4⟩ := mem_filter.mp hT
    rcases (univ.filter fun σ => σ ∈ covers₂ (cube q) ∧ T ⊆ σ.cycleFactorsFinset).eq_empty_or_nonempty
      with h0 | ⟨σ, hσ⟩
    · have : ((covers₂ (cube q)).filter fun σ => T ⊆ σ.cycleFactorsFinset) = ∅ := by
        rw [← h0]; ext σ; simp
      rw [this]; simp; positivity
    obtain ⟨_, h5⟩ := (mem_filter.mp hσ).2
    have h6 : (verts T).card = ∑ c ∈ T, c.supportFinset.card :=
      card_biUnion fun c hc c' hc' h => factors_disjoint (h5 hc) (h5 hc') h
    refine (Nat.cast_le.mpr (containing_le T)).trans ((completions_le (by omega) _).trans ?_)
    have h7 : ∏ c ∈ T, (1 / (q : ℝ)) ^ c.supportFinset.card =
        Real.exp (-((verts T).card * Real.log q)) := by
      rw [prod_pow_eq_pow_sum, ← h6, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity),
        one_div, inv_pow]
    rw [h7, hA, ← Real.exp_add, Real.exp_le_exp]
    have h8 : (e₂ (verts T) : ℝ) ≤ t * (Y + 4 * t * L * q / b) := by
      have h9 : ((b * e₂ (verts T) : ℕ) : ℝ) ≤ (t * (b * Y + 4 * t * L * q) : ℕ) := by exact_mod_cast h4
      push_cast at h9
      refine le_of_mul_le_mul_left (h9.trans_eq ?_) hb'
      field_simp
    have h10 : (e₂ (verts T) : ℝ) / q ≤ t * (Y + 4 * t * L * q / b) / q :=
      div_le_div_of_nonneg_right h8 hq'.le
    linarith
  have h3 : (#{σ ∈ covers₂ (cube q) | b ≤ (σ.cycleFactorsFinset ∩ R).card} : ℝ) ≤
      ∑ T ∈ good, ((#{σ ∈ covers₂ (cube q) | T ⊆ σ.cycleFactorsFinset} : ℕ) : ℝ) := by
    have : ((covers₂ (cube q)).filter fun σ => b ≤ (σ.cycleFactorsFinset ∩ R).card) =
        univ.filter fun σ => σ ∈ covers₂ (cube q) ∧ b ≤ (σ.cycleFactorsFinset ∩ R).card := by
      ext σ; simp
    rw [this]
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  refine h3.trans ((sum_le_sum h2).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- the sum over the sets of cycles
  have h4 : ∑ T ∈ good, ∏ c ∈ T, (1 / (q : ℝ)) ^ c.supportFinset.card ≤
      (∑ c ∈ R, (1 / (q : ℝ)) ^ c.supportFinset.card) ^ t / t.factorial :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => by positivity).trans
      (esymm_le R _ (fun c _ => by positivity) t)
  refine h4.trans ?_
  have h5 : ∑ c ∈ R, (1 / (q : ℝ)) ^ c.supportFinset.card ≤ 2 ^ q * L * Real.exp (-(q / 64)) := by
    refine (sum_cycR_le (fun l => (1 / (q : ℝ)) ^ l) fun l => by positivity).trans ?_
    have h6 : ∀ l ∈ Ioc (q / 32) L, (2 : ℝ) ^ q * ((evenWords q l).card * (1 / (q : ℝ)) ^ l) ≤
        2 ^ q * Real.exp (-(q / 64)) := by
      intro l hl
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := evenWords_long hq (l := l) (by have := (mem_Ioc.mp hl).1; omega)
      refine le_trans (le_of_eq ?_) this
      rw [one_div, inv_pow, div_eq_mul_inv]
    refine (sum_le_card_nsmul _ _ _ h6).trans ?_
    rw [nsmul_eq_mul]
    have h7 : ((Ioc (q / 32) L).card : ℝ) ≤ L := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
    calc _ ≤ (L : ℝ) * (2 ^ q * Real.exp (-(q / 64))) := by gcongr
      _ = _ := by ring
  have h6 : (0 : ℝ) < ((t : ℝ) / Real.exp 1) ^ t := by positivity
  calc _ ≤ (2 ^ q * L * Real.exp (-((q : ℝ) / 64))) ^ t / ((t : ℝ) / Real.exp 1) ^ t := by
        refine div_le_div₀ (by positivity) ?_ h6 (factorial_ge t)
        exact pow_le_pow_left₀ (sum_nonneg fun c _ => by positivity) h5 t
    _ = _ := by
        rw [← div_pow, sub_eq_add_neg, Real.exp_add]
        congr 1; field_simp

end CubeCount
