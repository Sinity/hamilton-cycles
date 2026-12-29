import CubeCount.Prune

/-! # The mean free energy does not depend on the digraph

`LZ σ` is the mean of `log Z` of the pruned graph over a random set. `compare`: for two regular digraphs
of the same degree it differs only by a small multiple of the size of the set and by the mean numbers of
coincidences. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

theorem abs_sub_le_log {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    |x - y| ≤ |Real.log x - Real.log y| := by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → y ≤ 1 → x ≤ y → y - x ≤ Real.log y - Real.log x := by
    intro x y hx hy hy1 h
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h1
    have h2 : y - x ≤ 1 - x / y := by
      rw [le_sub_iff_add_le, ← sub_nonneg]
      have : 1 - (y - x + x / y) = (1 - y) * (y - x) / y := by field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hy.le
    linarith
  rcases le_total x y with h | h
  · have h1 := key hx hy hy1 h
    have h2 := Real.log_le_log hx h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 := key hy hx hx1 h
    have h2 := Real.log_le_log hy h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem Ex_mem (ρ : ℝ) (v : V) : Ex ρ (fun M : Finset V => if v ∈ M then 1 else 0) = ρ := by
  have h := Ex_cyl ρ (P := {v}) (A := ∅) (by simp)
  rw [card_singleton, card_empty, pow_one, pow_zero, mul_one] at h
  rw [← h]
  congr 1; funext M
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  simp

theorem Ex_card (ρ : ℝ) : Ex ρ (fun M : Finset V => (M.card : ℝ)) = Fintype.card V * ρ := by
  have h : (fun M : Finset V => (M.card : ℝ)) = fun M => ∑ v : V, if v ∈ M then (1 : ℝ) else 0 := by
    funext M; simp
  rw [h, Ex_sum, sum_congr rfl fun v _ => Ex_mem ρ v]; simp

/-- The state before the first vertex. -/
abbrev st1 (v : V) : St V d := (.one, v, v, 0)

/-- The probability that the first vertex is matched, in the tree. -/
noncomputable def Gr (τ : ℝ) (a r : ℕ) (b : Bool) (s : T d (r + 2)) : ℝ := match s (.inl 0) with
  | none => 0
  | some s' => if #{c : Port d | (s' c).isSome} ≤ a then 1 - tv τ a (r + 1) b s' else 0

/-- The same in the graph. -/
noncomputable def Fr (σ : Perm (V × Fin (d + 1))) (t : ℝ) (a : ℕ) (b : Bool) (v : V)
    (M : Finset V) : ℝ := 1 - q (Bg σ (lowS σ a M)) t ∅ (v, b)

theorem Fr_isolated (σ : Perm (V × Fin (d + 1))) {t : ℝ} (ht : 0 < t) (a : ℕ) (b : Bool) (v : V)
    {M : Finset V} (h : v ∉ lowS σ a M) : Fr σ t a b v M = 0 := by
  rw [Fr, q_rec ht (notMem_empty _), sum_eq_zero, mul_zero, add_zero, inv_one, sub_self]
  intro u hu
  exact absurd (mem_filter.mp hu).2.1.2.1 h

theorem U_st1 (σ : Perm (V × Fin (d + 1))) (M : Finset V) (r : ℕ) (v : V) :
    U σ M (r + 1) (st1 v) (.inl 0) =
      if v ∈ M then some (U σ M r (.root, v, v, 0)) else none := by
  rw [U_succ]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  exact and_iff_right fun h => h rfl

theorem card_root (σ : Perm (V × Fin (d + 1))) (M : Finset V) (r : ℕ) (v : V) :
    #{c : Port d | (U σ M (r + 1) (.root, v, v, 0) c).isSome} = (Pt σ M v).card := by
  have := card_Pt σ M (X := (.root, v, v, 0)) (Or.inl rfl)
  rw [show vx ((.root, v, v, 0) : St V d) = v from rfl] at this
  rw [this]
  congr 1
  ext c
  rw [mem_filter, mem_filter, isSome_U]
  exact and_congr_right fun _ => and_iff_right fun h => h

theorem Fr_close (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a r : ℕ) {t κ : ℝ} (ht : 0 < t)
    (hκ : κ = t ^ 2 * (a + 1 : ℕ) / (1 + t ^ 2 * (a + 1 : ℕ))) (b : Bool) (v : V)
    (hinj : Set.InjOn (endv σ (st1 v)) (pos (r + 2) (U σ M (r + 2) (st1 v)))) :
    |Fr σ t a b v M - Gr (t ^ 2) a r b (U σ M (r + 2) (st1 v))| ≤
      κ ^ r * Real.log (1 + t ^ 2 * (a + 1)) * if v ∈ M then 1 else 0 := by
  rw [Gr, U_st1]
  by_cases hv : v ∈ M
  · rw [ite_eq_left hv, ite_eq_left hv, mul_one]
    simp only [card_root]
    by_cases hl : (Pt σ M v).card ≤ a
    · rw [ite_eq_left hl, Fr]
      have hvl : v ∈ lowS σ a M := mem_filter.mpr ⟨hv, hl⟩
      have ext : ∀ l ∈ pos (r + 1) (U σ M (r + 1) (.root, v, v, 0)),
          (.inl 0 : Port d) :: l ∈ pos (r + 2) (U σ M (r + 2) (st1 v)) := fun l hl =>
        mem_pos_cons.mpr ⟨_, by rw [U_st1, ite_eq_left hv], Or.inr hl⟩
      have hr : [(.inl 0 : Port d)] ∈ pos (r + 2) (U σ M (r + 2) (st1 v)) :=
        mem_pos_cons.mpr ⟨_, by rw [U_st1, ite_eq_left hv], Or.inl rfl⟩
      have h := tv_close σ M a ht hκ r (.root, v, v, 0) b ∅ {v} (Or.inl rfl) hvl
        (mem_singleton_self v) (fun x hx => absurd hx (notMem_empty x)) (notMem_empty _)
        (notMem_empty _) (fun l hl l' hl' e => (List.cons.inj (hinj (ext l hl) (ext l' hl') e)).2)
        (fun l hl h => by
          have := (List.cons.inj (hinj (ext l hl) hr (mem_singleton.mp h))).2
          subst this
          exact nil_notMem_pos _ _ hl)
        (fun i h => absurd h (by cases b <;> exact fun h => h))
        (fun i h => absurd h (by cases b <;> exact fun h => h))
        (by rw [card_root]; exact hl)
      have h2 := abs_sub_le_log (q_pos (Γ := Bg σ (lowS σ a M)) ht ∅ (v, b))
        (q_le_one ht ∅ (v, b)) (tv_mem (pow_pos ht 2) a (r + 1) b (U σ M (r + 1) (.root, v, v, 0))).1
        (tv_mem (pow_pos ht 2) a (r + 1) b (U σ M (r + 1) (.root, v, v, 0))).2
      have h3 := h2.trans h
      rw [abs_sub_comm] at h3
      convert h3 using 2
      ring
    · rw [ite_eq_right hl, sub_zero, Fr_isolated σ ht a b v fun h => hl (mem_filter.mp h).2, abs_zero]
      have : 0 ≤ Real.log (1 + t ^ 2 * ((a : ℝ) + 1)) := Real.log_nonneg (by
        have : 0 ≤ t ^ 2 * ((a : ℝ) + 1) := by positivity
        linarith)
      have : 0 ≤ κ := by rw [hκ]; positivity
      positivity
  · rw [ite_eq_right hv, ite_eq_right hv, mul_zero, sub_zero,
      Fr_isolated σ ht a b v fun h => hv (mem_filter.mp h).1, abs_zero]

theorem Fr_mem (σ : Perm (V × Fin (d + 1))) {t : ℝ} (ht : 0 < t) (a : ℕ) (b : Bool) (v : V)
    (M : Finset V) : 0 ≤ Fr σ t a b v M ∧ Fr σ t a b v M ≤ 1 := by
  have h1 := q_pos (Γ := Bg σ (lowS σ a M)) ht ∅ (v, b)
  have h2 := q_le_one (Γ := Bg σ (lowS σ a M)) ht ∅ (v, b)
  rw [Fr]; constructor <;> linarith

theorem Gr_mem {τ : ℝ} (hτ : 0 < τ) (a r : ℕ) (b : Bool) (s : T d (r + 2)) :
    0 ≤ Gr τ a r b s ∧ Gr τ a r b s ≤ 1 := by
  rw [Gr]
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · rename_i s' _
    have := tv_mem hτ a (r + 1) b s'
    split_ifs
    · constructor <;> linarith
    · exact ⟨le_rfl, zero_le_one⟩

/-- The mean of the matched vertices is nearly the same for all digraphs. -/
theorem Fr_mean (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a r : ℕ) {t κ : ℝ}
    (ht : 0 < t) (hκ : κ = t ^ 2 * (a + 1 : ℕ) / (1 + t ^ 2 * (a + 1 : ℕ))) (b : Bool) (v : V) :
    |Ex ρ (Fr σ t a b v) - ∑ s : T d (r + 2), w ρ (r + 2) .one s * Gr (t ^ 2) a r b s| ≤
      κ ^ r * Real.log (1 + t ^ 2 * (a + 1)) * ρ + 5 * Ex ρ (coin σ ρ (r + 2) (st1 v)) := by
  have hG := fun s => Gr_mem (d := d) (pow_pos ht 2) a r b s
  have a1 := local_mean σ (B := 1) h0 h1 (r + 2) (st1 v)
    (fun M => Gr (t ^ 2) a r b (U σ M (r + 2) (st1 v))) (Gr (t ^ 2) a r b)
    (fun M => by rw [abs_of_nonneg (hG _).1]; exact (hG _).2)
    (fun s => by rw [abs_of_nonneg (hG _).1]; exact (hG _).2) fun _ _ => rfl
  have a2 : |Ex ρ (Fr σ t a b v) - Ex ρ (fun M => Gr (t ^ 2) a r b (U σ M (r + 2) (st1 v)))| ≤
      κ ^ r * Real.log (1 + t ^ 2 * (a + 1)) * ρ + Ex ρ (coin σ ρ (r + 2) (st1 v)) := by
    rw [← Ex_sub, ← Ex_mem ρ v, ← Ex_mul, Ex_mem ρ v, ← Ex_add]
    refine (Ex_abs h0 h1 _).trans (Ex_mono h0 h1 fun M => ?_)
    have cn := coin_nonneg (σ := σ) h0 (r + 2) (st1 v) M
    have C00 : 0 ≤ Real.log (1 + t ^ 2 * ((a : ℝ) + 1)) := Real.log_nonneg (by
      have : 0 ≤ t ^ 2 * ((a : ℝ) + 1) := by positivity
      linarith)
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    by_cases hinj : Set.InjOn (endv σ (st1 v)) (pos (r + 2) (U σ M (r + 2) (st1 v)))
    · linarith [Fr_close σ M a r ht hκ b v hinj]
    · have : coin σ ρ (r + 2) (st1 v) M = 1 := ite_eq_right hinj
      rw [this]
      have f := Fr_mem σ ht a b v M
      have g := hG (U σ M (r + 2) (st1 v))
      have : 0 ≤ κ ^ r * Real.log (1 + t ^ 2 * (a + 1)) * if v ∈ M then 1 else 0 := by
        split_ifs <;> positivity
      rw [abs_le]; constructor <;> linarith
  have := abs_sub_le (Ex ρ (Fr σ t a b v)) (Ex ρ (fun M => Gr (t ^ 2) a r b (U σ M (r + 2) (st1 v))))
    (∑ s : T d (r + 2), w ρ (r + 2) .one s * Gr (t ^ 2) a r b s)
  linarith

/-- The mean of `log Z`. -/
noncomputable def LZ (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (a : ℕ) (t : ℝ) : ℝ :=
  Ex ρ fun M => Real.log (Z (Bg σ (lowS σ a M)) t ∅)

/-- The sum of the mean numbers of coincidences. -/
noncomputable def Co (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) : ℝ :=
  ∑ v : V, Ex ρ (coin σ ρ r (st1 v))

theorem LZ_deriv (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (a : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (LZ σ ρ a) (1 / t * ∑ v, ∑ b, Ex ρ (Fr σ t a b v)) t := by
  have h : HasDerivAt (fun t => ∑ M : Finset V, ρ ^ M.card * (1 - ρ) ^ (Fintype.card V - M.card) *
      Real.log (Z (Bg σ (lowS σ a M)) t ∅)) (∑ M : Finset V, ρ ^ M.card *
      (1 - ρ) ^ (Fintype.card V - M.card) *
      (1 / t * ∑ x, (1 - q (Bg σ (lowS σ a M)) t ∅ x))) t :=
    HasDerivAt.fun_sum fun M _ => (deriv_log_Z ht).const_mul _
  refine h.congr_deriv ?_
  have : ∀ v b, Ex ρ (Fr σ t a b v) = ∑ M : Finset V, ρ ^ M.card *
      (1 - ρ) ^ (Fintype.card V - M.card) * (1 - q (Bg σ (lowS σ a M)) t ∅ (v, b)) := fun _ _ => rfl
  simp only [this, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun M _ => by ring

/-- **Comparison of two digraphs.** -/
theorem compare_LZ (σ σ' : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a r : ℕ)
    {T₀ t₀ κ : ℝ} (ht : 0 < t₀) (htT : t₀ ≤ T₀)
    (hκ : κ = T₀ ^ 2 * (a + 1 : ℕ) / (1 + T₀ ^ 2 * (a + 1 : ℕ))) :
    LZ σ ρ a T₀ ≤ LZ σ' ρ a T₀ + 2 * (a + 1) * t₀ ^ 2 * (Fintype.card V * ρ) +
      T₀ / t₀ * (4 * κ ^ r * Real.log (1 + T₀ ^ 2 * (a + 1)) * (Fintype.card V * ρ) +
        10 * (Co σ ρ (r + 2) + Co σ' ρ (r + 2))) := by
  have hT : 0 < T₀ := ht.trans_le htT
  set B := 4 * κ ^ r * Real.log (1 + T₀ ^ 2 * (a + 1)) * (Fintype.card V * ρ) +
        10 * (Co σ ρ (r + 2) + Co σ' ρ (r + 2)) with hB
  have co0 : ∀ σ : Perm (V × Fin (d + 1)), 0 ≤ Co σ ρ (r + 2) := fun σ => sum_nonneg fun v _ =>
    Ex_nonneg h0 h1 fun M => coin_nonneg h0 _ _ _
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have B0 : 0 ≤ B := by
    have : 0 ≤ Real.log (1 + T₀ ^ 2 * ((a : ℝ) + 1)) := Real.log_nonneg (by
      have : 0 ≤ T₀ ^ 2 * ((a : ℝ) + 1) := by positivity
      linarith)
    have := co0 σ
    have := co0 σ'
    positivity
  -- the derivative of the difference
  have der : ∀ t ∈ Set.Icc t₀ T₀, HasDerivWithinAt (fun t => LZ σ ρ a t - LZ σ' ρ a t)
      (1 / t * ∑ v, ∑ b, Ex ρ (Fr σ t a b v) - 1 / t * ∑ v, ∑ b, Ex ρ (Fr σ' t a b v))
      (Set.Icc t₀ T₀) t := fun t h =>
    ((LZ_deriv σ ρ a (ht.trans_le h.1)).sub (LZ_deriv σ' ρ a (ht.trans_le h.1))).hasDerivWithinAt
  have bd : ∀ t ∈ Set.Icc t₀ T₀, ‖1 / t * ∑ v, ∑ b, Ex ρ (Fr σ t a b v) -
      1 / t * ∑ v, ∑ b, Ex ρ (Fr σ' t a b v)‖ ≤ B / t₀ := by
    intro t h
    have t0 : 0 < t := ht.trans_le h.1
    have tT : t ^ 2 ≤ T₀ ^ 2 := pow_le_pow_left₀ t0.le h.2 2
    set κ' := t ^ 2 * (a + 1 : ℕ) / (1 + t ^ 2 * (a + 1 : ℕ)) with hκ'
    have κ'0 : 0 ≤ κ' := by positivity
    have κκ : κ' ≤ κ := by
      rw [hκ', hκ, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ ((a + 1 : ℕ) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right tT this]
    have ll : Real.log (1 + t ^ 2 * ((a : ℝ) + 1)) ≤ Real.log (1 + T₀ ^ 2 * (a + 1)) := by
      refine Real.log_le_log (by positivity) ?_
      gcongr
    have l0 : 0 ≤ Real.log (1 + t ^ 2 * ((a : ℝ) + 1)) := Real.log_nonneg (by
      have : 0 ≤ t ^ 2 * ((a : ℝ) + 1) := by positivity
      linarith)
    have main : ∀ v b, |Ex ρ (Fr σ t a b v) - Ex ρ (Fr σ' t a b v)| ≤
        2 * (κ ^ r * Real.log (1 + T₀ ^ 2 * (a + 1)) * ρ) + 5 * (Ex ρ (coin σ ρ (r + 2) (st1 v)) +
          Ex ρ (coin σ' ρ (r + 2) (st1 v))) := by
      intro v b
      have a1 := Fr_mean σ h0 h1 a r t0 hκ' b v
      have a2 := Fr_mean σ' h0 h1 a r t0 hκ' b v
      have a3 : κ' ^ r * Real.log (1 + t ^ 2 * (a + 1)) * ρ ≤
          κ ^ r * Real.log (1 + T₀ ^ 2 * (a + 1)) * ρ := by gcongr
      rw [abs_sub_comm] at a2
      have := abs_sub_le (Ex ρ (Fr σ t a b v))
        (∑ s : T d (r + 2), w ρ (r + 2) .one s * Gr (t ^ 2) a r b s) (Ex ρ (Fr σ' t a b v))
      linarith
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / t),
      ← sum_sub_distrib]
    have h2 : |∑ v, ((∑ b, Ex ρ (Fr σ t a b v)) - ∑ b, Ex ρ (Fr σ' t a b v))| ≤ B := by
      calc _ ≤ ∑ v, |(∑ b, Ex ρ (Fr σ t a b v)) - ∑ b, Ex ρ (Fr σ' t a b v)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ v, ∑ b : Bool, |Ex ρ (Fr σ t a b v) - Ex ρ (Fr σ' t a b v)| :=
            sum_le_sum fun v _ => by rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : V, ∑ b : Bool, (2 * (κ ^ r * Real.log (1 + T₀ ^ 2 * (a + 1)) * ρ) +
              5 * (Ex ρ (coin σ ρ (r + 2) (st1 v)) + Ex ρ (coin σ' ρ (r + 2) (st1 v)))) :=
            sum_le_sum fun v _ => sum_le_sum fun b _ => main v b
        _ = B := by
            simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_add,
              sum_add_distrib, ← mul_sum]
            rw [hB, Co, Co]; ring
    calc 1 / t * _ ≤ 1 / t₀ * B := by
          refine mul_le_mul (one_div_le_one_div_of_le ht h.1) h2 (abs_nonneg _) (by positivity)
      _ = B / t₀ := by ring
  have mv := (convex_Icc t₀ T₀).norm_image_sub_le_of_norm_hasDerivWithin_le der bd
    (Set.left_mem_Icc.mpr htT) (Set.right_mem_Icc.mpr htT)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T₀ - t₀)] at mv
  have h3 := (abs_le.mp mv).2
  have h4 : LZ σ ρ a t₀ ≤ 2 * (a + 1) * t₀ ^ 2 * (Fintype.card V * ρ) := by
    rw [LZ, ← Ex_card, ← Ex_mul]
    exact Ex_mono h0 h1 fun M => log_Z_small σ M a ht
  have h5 : 0 ≤ LZ σ' ρ a t₀ := Ex_nonneg h0 h1 fun M => Real.log_nonneg (one_le_Z _ ht)
  have h6 : B / t₀ * (T₀ - t₀) ≤ T₀ / t₀ * B := by
    have h7 : 0 ≤ B / t₀ * t₀ := by positivity
    have h8 : B / t₀ * T₀ = T₀ / t₀ * B := by ring
    linarith
  linarith

end
end CubeCount
