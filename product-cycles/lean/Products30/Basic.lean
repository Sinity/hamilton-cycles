import Products30.Products

/-!
# Families of factors, and the thresholds as logarithms
-/

namespace ProductCycles
open Finset SimpleGraph

/-- The condition for `r` further factors, without logarithms. -/
theorem ceil_le_iff {m : ℕ} (hm : 3 ≤ m) {X : ℝ} (hX : 0 < X) {r : ℕ} :
    ⌈Real.log X / a m⌉₊ ≤ r ↔ X * (1 - 2 / m) ^ r ≤ 1 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < 2 / m := by positivity
  have h2 : (2 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; linarith
  have q0 : 0 < 1 - 2 / (m : ℝ) := by linarith
  have ha : 0 < a m := by unfold a; rw [neg_pos]; exact Real.log_neg q0 (by linarith)
  have e : (1 - 2 / (m : ℝ)) ^ r = Real.exp (-(r * a m)) := by
    rw [show -(r * a m) = r * Real.log (1 - 2 / m) by unfold a; ring, mul_comm, Real.exp_mul,
      Real.exp_log q0, Real.rpow_natCast]
  rw [Nat.ceil_le, div_le_iff₀ ha, e, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _),
    Real.log_le_iff_le_exp hX]

theorem isLeast_sInf {S : Set ℕ} {t : ℕ} (h : t ∈ S) : IsLeast S (sInf S) :=
  ⟨Nat.sInf_mem ⟨t, h⟩, fun _ hx => Nat.sInf_le hx⟩

theorem boxPi_mono {ι : Type*} {V : ι → Type*} {G H : ∀ i, SimpleGraph (V i)}
    (h : ∀ i, G i ≤ H i) : boxPi G ≤ boxPi H :=
  fun _ _ ⟨i, h1, h2⟩ => ⟨i, h i h1, h2⟩

theorem boxProd_mono {A B : Type*} {G G' : SimpleGraph A} {H H' : SimpleGraph B}
    (h : G ≤ G') (h' : H ≤ H') : G □ H ≤ G' □ H' := by
  intro x y hxy
  rw [boxProd_adj] at *
  exact hxy.imp (fun e => ⟨h e.1, e.2⟩) fun e => ⟨h' e.1, e.2⟩

/-- Put a chosen factor in front. -/
theorem exists_front {d : ℕ} {β : Type*} [Fintype β] (i₀ : Fin d) (h : 1 + Fintype.card β = d) :
    ∃ e : (Fin 1 ⊕ β) ≃ Fin d, e (.inl 0) = i₀ := by
  classical
  have e₀ : (Fin 1 ⊕ β) ≃ Fin d := Fintype.equivOfCardEq (by simp [h])
  exact ⟨e₀.trans (Equiv.swap (e₀ (.inl 0)) i₀), by simp⟩

/-- The family with first member `F` and `j` times `K`. -/
def famV (A B : Type) (j : ℕ) : Fin (j + 1) → Type := Fin.cons A fun _ => B

instance famFintype (A B : Type) [Fintype A] [Fintype B] (j : ℕ) : ∀ i, Fintype (famV A B j i) :=
  Fin.cases (inferInstanceAs (Fintype A)) fun _ => inferInstanceAs (Fintype B)

instance famDec (A B : Type) [DecidableEq A] [DecidableEq B] (j : ℕ) :
    ∀ i, DecidableEq (famV A B j i) :=
  Fin.cases (inferInstanceAs (DecidableEq A)) fun _ => inferInstanceAs (DecidableEq B)

def fam {A B : Type} (F : SimpleGraph A) (K : SimpleGraph B) (j : ℕ) :
    ∀ i, SimpleGraph (famV A B j i) :=
  Fin.cases F fun _ => K

/-- A number of factors that suffices, applied to one factor `F` and `j` copies of `K`. -/
theorem Forces.apply {P : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop} {m t j : ℕ}
    (iso : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {G : SimpleGraph X} {H : SimpleGraph Y}, (G ≃g H) → P G → P H)
    (h : Forces P m t) (hj : t ≤ j + 1) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {F : SimpleGraph A} {K : SimpleGraph B}
    (hF : F.Connected ∧ 2 ≤ Fintype.card A ∧ Fintype.card A ≤ m) (hA : Admissible F)
    (hK : K.Connected ∧ 2 ≤ Fintype.card B ∧ Fintype.card B ≤ m) :
    P (F □ boxPi (fun _ : Fin j => K)) := by
  have := h (j + 1) hj (famV A B j) (fam F K j) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hF
    · exact hK) ⟨0, hA⟩
  exact iso (boxPiSucc (fam F K j)) this

theorem HasCover.iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) (h : HasCover G) : HasCover H := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨(e.symm.toEquiv.trans π).trans e.toEquiv, fun v => ?_⟩
  have := e.map_adj_iff.2 (hπ (e.symm v))
  simpa using this

theorem HasCover.mono {X : Type} [Fintype X] [DecidableEq X] {G H : SimpleGraph X} (hGH : G ≤ H)
    (h : HasCover G) : HasCover H := h.imp fun _ h v => hGH (h v)

theorem HasCover.prod {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph X} (h : HasCover G) (H : SimpleGraph Y) : HasCover (G □ H) := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π.prodCongr (Equiv.refl Y), fun v => boxProd_adj.2 (Or.inl ⟨hπ v.1, rfl⟩)⟩

theorem HasTwoFactor.iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) (h : HasTwoFactor G) :
    HasTwoFactor H := by
  obtain ⟨K, hK, h2⟩ := h
  refine ⟨K.comap e.symm, fun x y hxy => ?_, fun v => ?_⟩
  · have := e.map_adj_iff.2 (hK hxy)
    simpa using this
  · rw [← h2 (e.symm v), ← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext w
    simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun h => ⟨e.symm w, h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩

theorem HasHamiltonCycle.twoFactor {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (h : HasHamiltonCycle G) : HasTwoFactor G := by
  obtain ⟨v, p, hp⟩ := h
  exact ⟨p.toSubgraph.spanningCoe, p.toSubgraph.spanningCoe_le, fun v =>
    hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)⟩

/-- An odd function on the vertices adds up to zero if there is a cover. -/
theorem HasCover.sum_eq_zero {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (h : HasCover G) (f : X → ℤ) (hf : ∀ x y, G.Adj x y → f x + f y = 0) : ∑ x, f x = 0 := by
  obtain ⟨π, hπ⟩ := h
  have h1 := Equiv.sum_comp π f
  have h2 : ∑ x, (f x + f (π x)) = 0 :=
    Finset.sum_eq_zero fun x _ => hf _ _ (hπ x)
  rw [sum_add_distrib, h1] at h2
  omega

theorem HasTwoFactor.sum_eq_zero {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (h : HasTwoFactor G) (f : X → ℤ) (hf : ∀ x y, G.Adj x y → f x + f y = 0) :
    ∑ x, f x = 0 := by
  classical
  obtain ⟨H, hH, h2⟩ := h
  have deg : ∀ x, ∑ y, (if H.Adj x y then (1 : ℤ) else 0) = 2 := fun x => by
    have := h2 x
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      ← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter] at this
    exact_mod_cast this
  have s1 : ∑ x, ∑ y, (if H.Adj x y then (1 : ℤ) else 0) * f x = 2 * ∑ x, f x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [← sum_mul, deg]
  have s2 : ∑ x, ∑ y, (if H.Adj x y then (1 : ℤ) else 0) * f y = 2 * ∑ x, f x := by
    rw [sum_comm, ← s1]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [H.adj_comm]
  have s3 : ∑ x, ∑ y, ((if H.Adj x y then (1 : ℤ) else 0) * f x +
      (if H.Adj x y then (1 : ℤ) else 0) * f y) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      split_ifs with h
      · rw [one_mul, one_mul]; exact hf _ _ (hH h)
      · simp
  simp only [sum_add_distrib] at s3
  rw [s1, s2] at s3
  omega

/-- A graph that is not admissible has a sign with nonzero sum. -/
theorem exists_sign {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : ¬ Admissible G) : ∃ f : V → ℤ, (∀ x y, G.Adj x y → f x + f y = 0) ∧ ∑ x, f x ≠ 0 := by
  unfold Admissible at h
  push Not at h
  obtain ⟨hb, h⟩ := h
  have c : G.Coloring Bool := Colorable.toColoring hb (by simp)
  have h1 := h {v | c v = true} {v | c v = false} ⟨by
    rw [Set.disjoint_left]
    intro v h1 h2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2; exact absurd h2 (by simp), fun {v w} hvw => by
    have := c.valid hvw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    revert this; cases c v <;> cases c w <;> simp⟩ (by ext v; cases h : c v <;> simp [h])
  refine ⟨fun v => if c v = true then 1 else -1, fun x y hxy => ?_, fun h0 => h1 ?_⟩
  · have := c.valid hxy
    cases hx : c x <;> cases hy : c y <;> simp_all
  · have e : ∀ v, (if c v = true then (1 : ℤ) else -1) =
        (if c v = true then 1 else 0) - if c v = false then 1 else 0 := fun v => by
      cases c v <;> simp
    simp only [e, sum_sub_distrib, sum_boole] at h0
    have := sub_eq_zero.1 h0
    exact_mod_cast this

/-- **The excluded products are exceptions.** -/
theorem excludedProducts : ExcludedProducts := by
  intro d V _ _ G _ hA
  choose f f1 f2 using fun i => exists_sign (hA i)
  have g1 : ∀ x y, (boxPi G).Adj x y → ∏ i, f i (x i) + ∏ i, f i (y i) = 0 := by
    rintro x y ⟨i, h1, h2⟩
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun i => f i (y i)) (mem_univ i),
      prod_congr rfl fun j hj => by rw [h2 j (ne_of_mem_erase hj)], ← add_mul, f1 i _ _ h1, zero_mul]
  have g2 : ∑ x : ∀ i, V i, ∏ i, f i (x i) ≠ 0 := by
    rw [← Fintype.prod_sum]
    exact prod_ne_zero_iff.2 fun i _ => f2 i
  exact ⟨fun h => g2 (h.sum_eq_zero _ g1), fun h => g2 (h.sum_eq_zero _ g1),
    fun h => g2 (h.twoFactor.sum_eq_zero _ g1)⟩

end ProductCycles
