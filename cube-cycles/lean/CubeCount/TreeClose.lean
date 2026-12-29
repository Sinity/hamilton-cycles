import CubeCount.Model

/-! # The unmatched probability is a local function -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The sum over the neighbours, if the children are different. -/
theorem nbr_sum (σ : Perm (V × Fin (d + 1))) (M' : Finset V) {X : St V d} (hX : Real' X)
    (hv : vx X ∈ M') (b : Bool) (S : Finset (V × Bool)) (I : Finset (Fin (d + 1)))
    (h1 : ∀ i ∈ I, vx (nx σ X (mk b i)) ∈ M' ∧ (vx (nx σ X (mk b i)), !b) ∉ S ∧
      vx (nx σ X (mk b i)) ≠ vx X)
    (h2 : ∀ i, vx (nx σ X (mk b i)) ∈ M' → (vx (nx σ X (mk b i)), !b) ∉ S → i ∈ I)
    (h3 : Set.InjOn (fun i => vx (nx σ X (mk b i))) I) (Q : V × Bool → ℝ) :
    ∑ u with (Bg σ M').Adj (vx X, b) u ∧ u ∉ S, Q u =
      (if (vx X, !b) ∈ S then 0 else Q (vx X, !b)) + ∑ i ∈ I, Q (vx (nx σ X (mk b i)), !b) := by
  have adj : ∀ u, (Bg σ M').Adj (vx X, b) u ↔ u.2 = (!b) ∧ u.1 ∈ M' ∧
      (vx X = u.1 ∨ ∃ i, vx (nx σ X (mk b i)) = u.1) := by
    intro u
    change (u.2 = (!b) ∧ vx X ∈ M' ∧ u.1 ∈ M' ∧ (vx X = u.1 ∨ ∃ i, (io σ (vx X, mk b i)).1 = u.1)) ↔ _
    have e : (∃ i, (io σ (vx X, mk b i)).1 = u.1) ↔ ∃ i, vx (nx σ X (mk b i)) = u.1 := by
      constructor
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := rp_surj_side X b j
        exact ⟨i, by rw [vx_nx σ hX, hi, hj]⟩
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := rp_side X b i
        exact ⟨j, by rw [← hj, ← vx_nx σ hX, hi]⟩
    rw [e]
    constructor
    · rintro ⟨a, _, b, c⟩; exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, hv, b, c⟩
  have hset : (univ.filter fun u => (Bg σ M').Adj (vx X, b) u ∧ u ∉ S) =
      (if (vx X, !b) ∈ S then ∅ else {(vx X, !b)}) ∪ I.image fun i => (vx (nx σ X (mk b i)), !b) := by
    ext ⟨w, b'⟩
    rw [mem_filter, adj, mem_union, mem_image]
    constructor
    · rintro ⟨_, ⟨rfl, hw, h⟩, hS⟩
      by_cases hvw : vx X = w
      · subst hvw
        left; rw [ite_eq_right hS]; exact mem_singleton_self _
      · obtain ⟨i, hi⟩ := h.resolve_left hvw
        simp only at hi hw
        exact Or.inr ⟨i, h2 i (hi ▸ hw) (hi ▸ hS), by rw [hi]⟩
    · rintro (h | ⟨i, hi, h⟩)
      · split_ifs at h with hS
        · simp at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton.mp h)
          exact ⟨mem_univ _, ⟨rfl, hv, Or.inl rfl⟩, hS⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨mem_univ _, ⟨rfl, (h1 i hi).1, Or.inr ⟨i, rfl⟩⟩, (h1 i hi).2.1⟩
  rw [hset, sum_union, sum_image]
  · congr 1
    split_ifs <;> simp
  · intro i hi i' hi' h
    exact h3 hi hi' (Prod.mk.inj h).1
  · rw [Finset.disjoint_right]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    split_ifs
    · simp
    · rw [mem_singleton]
      exact fun h => (h1 i hi).2.2 (Prod.mk.inj h).1

/-- The children that are present and of small degree. -/
def Ch (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) (X : St V d) (b : Bool) :
    Finset (Fin (d + 1)) :=
  univ.filter fun i => ¬dummy X.1 (mk b i) ∧ vx (nx σ X (mk b i)) ∈ lowS σ a M

theorem bs_eq (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a r : ℕ) {X : St V d} (hX : Real' X)
    (hv : vx X ∈ M) (b : Bool) (f : T d (r + 1) → ℝ) :
    bs a f b (U σ M (r + 2) X) = ∑ i ∈ Ch σ M a X b, f (U σ M (r + 1) (nx σ X (mk b i))) := by
  rw [bs, Ch, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [U_succ]
  by_cases h : ¬dummy X.1 (mk b i) ∧ vx (nx σ X (mk b i)) ∈ M
  · simp only [h, not_false_eq_true, and_self, ite_true, true_and]
    by_cases h2 : low' a (r + 1) (U σ M (r + 1) (nx σ X (mk b i)))
    · rw [ite_eq_left h2, ite_eq_left ((low_iff σ M a r hX hv b i h.2).mpr h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 ((low_iff σ M a r hX hv b i h.2).mp h3)]
  · simp only [h, ite_false]
    rw [ite_eq_right]
    exact fun h2 => h ⟨h2.1, (mem_filter.mp h2.2).1⟩

theorem card_Ch (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) {X : St V d} (hX : Real' X)
    (hv : vx X ∈ lowS σ a M) (b : Bool) : (Ch σ M a X b).card ≤ a := by
  refine le_trans ?_ (mem_filter.mp hv).2
  rw [card_Pt σ M hX]
  refine card_le_card_of_injOn (mk b) ?_ fun i _ j _ h => mk_injective b h
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hi).2.2).1⟩

/-- The children are different if there is no coincidence. -/
theorem Ch_injOn (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a r : ℕ) {X : St V d} (b : Bool)
    (hinj : Set.InjOn (endv σ X) (pos (r + 1) (U σ M (r + 1) X))) :
    Set.InjOn (fun i => vx (nx σ X (mk b i))) (Ch σ M a X b) ∧
      ∀ i ∈ Ch σ M a X b, [mk b i] ∈ pos (r + 1) (U σ M (r + 1) X) := by
  have h : ∀ i ∈ Ch σ M a X b, [mk b i] ∈ pos (r + 1) (U σ M (r + 1) X) := by
    intro i hi
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hi
    refine mem_pos_cons.mpr ⟨_, ite_eq_left ⟨h1, (mem_filter.mp h2).1⟩, Or.inl rfl⟩
  refine ⟨fun i hi j hj e => ?_, h⟩
  have := hinj (h i hi) (h j hj) e
  exact mk_injective b (List.cons.inj this).1

/-- Lower bound for the unmatched probability. -/
theorem q_ge (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) {t : ℝ} (ht : 0 < t)
    (S : Finset (V × Bool)) (x : V × Bool) :
    (1 + t ^ 2 * (a + 1))⁻¹ ≤ q (Bg σ (lowS σ a M)) t S x := by
  by_cases hx : x ∈ S
  · rw [q, insert_eq_of_mem hx, div_self (Z_pos ht S).ne']
    refine inv_le_one_of_one_le₀ ?_
    have : 0 ≤ t ^ 2 * ((a : ℝ) + 1) := by positivity
    linarith
  rw [q_rec ht hx]
  have h0 : 0 ≤ ∑ u with (Bg σ (lowS σ a M)).Adj x u ∧ u ∉ S,
      q (Bg σ (lowS σ a M)) t (insert x S) u := sum_nonneg fun u _ => (q_pos ht _ u).le
  refine inv_anti₀ (by positivity) ?_
  gcongr
  obtain ⟨v, b⟩ := x
  by_cases hv : v ∈ lowS σ a M
  · have h1 : #{u | (Bg σ (lowS σ a M)).Adj (v, b) u ∧ u ∉ S} ≤ a + 1 := by
      calc _ ≤ (insert (v, !b) ((Pt σ M v).image fun c => ((io σ (v, c)).1, !b))).card := by
            refine card_le_card fun u hu => ?_
            obtain ⟨_, ⟨h2, _, h3, h4⟩, _⟩ := mem_filter.mp hu
            rw [mem_insert, mem_image]
            rcases h4 with h4 | ⟨i, h4⟩
            · exact Or.inl (Prod.ext h4.symm h2)
            · refine Or.inr ⟨mk b i, mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext h4 h2.symm⟩
              rw [h4]; exact (mem_filter.mp h3).1
        _ ≤ (Pt σ M v).card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
        _ ≤ a + 1 := Nat.add_le_add_right (mem_filter.mp hv).2 1
    calc ∑ u with (Bg σ (lowS σ a M)).Adj (v, b) u ∧ u ∉ S,
          q (Bg σ (lowS σ a M)) t (insert (v, b) S) u
        ≤ ∑ u with (Bg σ (lowS σ a M)).Adj (v, b) u ∧ u ∉ S, (1 : ℝ) :=
          sum_le_sum fun u _ => q_le_one ht _ u
      _ = (#{u | (Bg σ (lowS σ a M)).Adj (v, b) u ∧ u ∉ S} : ℝ) := by simp
      _ ≤ a + 1 := by exact_mod_cast h1
  · rw [sum_eq_zero]
    · positivity
    · intro u hu
      exact absurd (mem_filter.mp hu).2.1.2.1 hv

/-- The same for the value in the tree. -/
theorem tv_ge {τ : ℝ} (hτ : 0 < τ) (a r : ℕ) (b : Bool) (s : T d (r + 1))
    (hs : #{c : Port d | (s c).isSome} ≤ a) : (1 + τ * (a + 1))⁻¹ ≤ tv τ a (r + 1) b s := by
  rw [tv]
  have h1 := bs_nonneg a (fun s => (tv_mem hτ a r (!b) s).1.le) b s
  have h2 := bs_nonneg a (fun s => (tv_mem hτ a r b s).1.le) (!b) s
  have h3 : 0 < (1 + τ * bs a (tv τ a r b) (!b) s)⁻¹ := by positivity
  refine inv_anti₀ (by positivity) ?_
  have h4 : (1 + τ * bs a (tv τ a r b) (!b) s)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have := mul_nonneg hτ.le h2
    linarith
  have h5 : bs a (tv τ a r (!b)) b s ≤ a := by
    have h6 : bs a (tv τ a r (!b)) b s ≤ ∑ i : Fin (d + 1), if (s (mk b i)).isSome then (1 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      cases hc : s (mk b i) with
      | none => simp
      | some s' =>
        simp only [Option.isSome_some, ite_true]
        split_ifs
        · exact (tv_mem hτ a r (!b) s').2
        · exact zero_le_one
    refine h6.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le.mpr (le_trans ?_ hs)
    exact card_le_card_of_injOn (mk b) (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      fun i _ j _ h => mk_injective b h
  have := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hτ.le
  linarith

/-- **The unmatched probability is a local function.** -/
theorem tv_close (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) {t κ : ℝ} (ht : 0 < t)
    (hκ : κ = t ^ 2 * (a + 1 : ℕ) / (1 + t ^ 2 * (a + 1 : ℕ))) : ∀ (r : ℕ) (X : St V d) (b : Bool)
    (S : Finset (V × Bool)) (Vis : Finset V), Real' X → vx X ∈ lowS σ a M → vx X ∈ Vis →
    (∀ x ∈ S, x.1 ∈ Vis) → (vx X, b) ∉ S → (vx X, !b) ∉ S →
    Set.InjOn (endv σ X) (pos (r + 1) (U σ M (r + 1) X)) →
    (∀ l ∈ pos (r + 1) (U σ M (r + 1) X), endv σ X l ∉ Vis) →
    (∀ i, dummy X.1 (mk b i) → (vx (nx σ X (mk b i)), !b) ∈ S) →
    (∀ i : Fin (d + 1), ¬dummy X.1 (mk (!b) i)) → #{c : Port d | (U σ M (r + 1) X c).isSome} ≤ a →
    |Real.log (q (Bg σ (lowS σ a M)) t S (vx X, b)) -
      Real.log (tv (t ^ 2) a (r + 1) b (U σ M (r + 1) X))| ≤
      κ ^ r * Real.log (1 + t ^ 2 * (a + 1))
  | 0, X, b, S, Vis, _, _, _, _, _, _, _, _, _, _, hc => by
    have h1 := q_ge σ M a ht S (vx X, b)
    have h2 := q_le_one (Γ := Bg σ (lowS σ a M)) ht S (vx X, b)
    have h3 := tv_ge (pow_pos ht 2) a 0 b (U σ M 1 X) hc
    have h4 := (tv_mem (pow_pos ht 2) a 1 b (U σ M 1 X)).2
    have h0 : 0 < (1 + t ^ 2 * ((a : ℝ) + 1))⁻¹ := by positivity
    have l1 := Real.log_le_log h0 h1
    have l2 := Real.log_le_log (h0.trans_le h1) h2
    have l3 := Real.log_le_log h0 h3
    have l4 := Real.log_le_log (h0.trans_le h3) h4
    rw [Real.log_inv] at l1 l3
    rw [Real.log_one] at l2 l4
    rw [pow_zero, one_mul, abs_le]
    constructor <;> linarith
  | r + 1, X, b, S, Vis, hX, hv, hVis, hS, hb, hb', hinj, havoid, hd, hd', hc => by
    have hT : 0 < t ^ 2 := pow_pos ht 2
    set M' := lowS σ a M with hM'
    have hvM : vx X ∈ M := (mem_filter.mp hv).1
    set C0 := Real.log (1 + t ^ 2 * ((a : ℝ) + 1)) with hC0
    have C00 : 0 ≤ C0 := Real.log_nonneg (by
      have : 0 ≤ t ^ 2 * ((a : ℝ) + 1) := by positivity
      linarith)
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    have κ1 : κ ≤ 1 := by
      rw [hκ, div_le_one (by positivity)]; linarith
    set ε := κ ^ r * C0 with hε
    have ε0 : 0 ≤ ε := by positivity
    -- the children, for both sides
    have child : ∀ (b₁ : Bool) (S₁ : Finset (V × Bool)), (∀ x ∈ S₁, x.1 ∈ Vis) → (vx X, b₁) ∈ S₁ →
        ∀ i ∈ Ch σ M a X b₁, |Real.log (q (Bg σ M') t S₁ (vx (nx σ X (mk b₁ i)), !b₁)) -
          Real.log (tv (t ^ 2) a (r + 1) (!b₁) (U σ M (r + 1) (nx σ X (mk b₁ i))))| ≤ ε := by
      intro b₁ S₁ hS₁ hvS i hi
      have hpos := (Ch_injOn σ M a (r + 1) b₁ hinj).2 i hi
      obtain ⟨_, g1, g2⟩ := mem_filter.mp hi
      have gM : vx (nx σ X (mk b₁ i)) ∈ M := (mem_filter.mp g2).1
      have hnot : vx (nx σ X (mk b₁ i)) ∉ Vis := havoid _ hpos
      have ext : ∀ l ∈ pos (r + 1) (U σ M (r + 1) (nx σ X (mk b₁ i))),
          mk b₁ i :: l ∈ pos (r + 2) (U σ M (r + 2) X) := fun l hl =>
        mem_pos_cons.mpr ⟨_, ite_eq_left ⟨g1, gM⟩, Or.inr hl⟩
      refine tv_close σ M a ht hκ r (nx σ X (mk b₁ i)) (!b₁) S₁
        (insert (vx (nx σ X (mk b₁ i))) Vis) (nx_real σ X _) g2 (mem_insert_self _ _)
        (fun x hx => mem_insert_of_mem (hS₁ x hx)) (fun h => hnot (hS₁ _ h))
        (fun h => hnot (hS₁ _ h)) ?_ ?_ ?_ ?_ ?_
      · intro l hl l' hl' e
        have := hinj (ext l hl) (ext l' hl') e
        exact (List.cons.inj this).2
      · intro l hl h
        rcases mem_insert.mp h with h | h
        · have := hinj (ext l hl) hpos h
          have := (List.cons.inj this).2
          subst this
          exact nil_notMem_pos _ _ hl
        · exact havoid _ (ext l hl) h
      · intro i' h
        obtain ⟨_, rfl⟩ := (dummy_back σ hX b₁ (!b₁) i i').mp h
        rw [back_vx σ hX, Bool.not_not]; exact hvS
      · intro i' h
        have := ((dummy_back σ hX b₁ (!!b₁) i i').mp h).1
        simp at this
      · have := card_Pt_child σ M r hX hvM b₁ i
        have h2 := (mem_filter.mp g2).2
        omega
    -- the other copy of the vertex
    set S₁ := insert (vx X, b) S with hS₁
    have S₁V : ∀ x ∈ S₁, x.1 ∈ Vis := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact hVis
      · exact hS x hx
    set S₂ := insert (vx X, !b) S₁ with hS₂
    have S₂V : ∀ x ∈ S₂, x.1 ∈ Vis := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact hVis
      · exact S₁V x hx
    have hbS₁ : (vx X, !b) ∉ S₁ := by
      rw [hS₁, mem_insert, not_or]
      exact ⟨fun h => by simp at h, hb'⟩
    have notV : ∀ (b₁ : Bool) (i), i ∈ Ch σ M a X b₁ → vx (nx σ X (mk b₁ i)) ∉ Vis :=
      fun b₁ i hi => havoid _ ((Ch_injOn σ M a (r + 1) b₁ hinj).2 i hi)
    have sum1 : ∑ u with (Bg σ M').Adj (vx X, b) u ∧ u ∉ S, q (Bg σ M') t S₁ u =
        q (Bg σ M') t S₁ (vx X, !b) +
          ∑ i ∈ Ch σ M a X b, q (Bg σ M') t S₁ (vx (nx σ X (mk b i)), !b) := by
      rw [nbr_sum σ M' hX hv b S (Ch σ M a X b) ?_ ?_ (Ch_injOn σ M a (r + 1) b hinj).1,
        ite_eq_right hb']
      · intro i hi
        refine ⟨(mem_filter.mp hi).2.2, fun h => notV b i hi (hS _ h), fun h => notV b i hi (h ▸ hVis)⟩
      · intro i h1 h2
        exact mem_filter.mpr ⟨mem_univ _, fun h => h2 (hd i h), h1⟩
    have sum2 : ∑ u with (Bg σ M').Adj (vx X, !b) u ∧ u ∉ S₁, q (Bg σ M') t S₂ u =
        ∑ i ∈ Ch σ M a X (!b), q (Bg σ M') t S₂ (vx (nx σ X (mk (!b) i)), !!b) := by
      rw [nbr_sum σ M' hX hv (!b) S₁ (Ch σ M a X (!b)) ?_ ?_ (Ch_injOn σ M a (r + 1) (!b) hinj).1,
        ite_eq_left (by rw [Bool.not_not]; exact mem_insert_self _ _), zero_add]
      · intro i hi
        refine ⟨(mem_filter.mp hi).2.2, fun h => notV (!b) i hi (S₁V _ h),
          fun h => notV (!b) i hi (h ▸ hVis)⟩
      · intro i h1 h2
        exact mem_filter.mpr ⟨mem_univ _, hd' i, h1⟩
    have cC : ∀ b₁, (Ch σ M a X b₁).card ≤ a := card_Ch σ M a hX hv
    -- the value of the other copy
    have F1 : |Real.log (q (Bg σ M') t S₁ (vx X, !b)) -
        Real.log (1 + t ^ 2 * bs a (tv (t ^ 2) a (r + 1) b) (!b) (U σ M (r + 2) X))⁻¹| ≤ ε := by
      rw [q_rec ht hbS₁, ← hS₂, sum2, bs_eq σ M a r hX hvM (!b)]
      refine (contract (Ch σ M a X (!b)) hT (m := a + 1) ((cC _).trans (Nat.le_succ a))
        (fun i _ => ⟨q_pos ht _ _, q_le_one ht _ _⟩) (fun i _ => tv_mem hT a _ _ _) (fun i hi => ?_)
        hκ ε0).trans (by nlinarith)
      have := child (!b) S₂ S₂V (mem_insert_self _ _) i hi
      rw [Bool.not_not] at this ⊢
      exact this
    rw [q_rec ht hb, ← hS₁, sum1, tv, bs_eq σ M a r hX hvM b]
    -- both sums over the children and the other copy
    let A : Option (Fin (d + 1)) → ℝ := fun o => match o with
      | none => q (Bg σ M') t S₁ (vx X, !b)
      | some i => q (Bg σ M') t S₁ (vx (nx σ X (mk b i)), !b)
    let B : Option (Fin (d + 1)) → ℝ := fun o => match o with
      | none => (1 + t ^ 2 * bs a (tv (t ^ 2) a (r + 1) b) (!b) (U σ M (r + 2) X))⁻¹
      | some i => tv (t ^ 2) a (r + 1) (!b) (U σ M (r + 1) (nx σ X (mk b i)))
    have eA : q (Bg σ M') t S₁ (vx X, !b) +
        ∑ i ∈ Ch σ M a X b, q (Bg σ M') t S₁ (vx (nx σ X (mk b i)), !b) =
        ∑ o ∈ insertNone (Ch σ M a X b), A o := by rw [sum_insertNone]
    have eB : (1 + t ^ 2 * bs a (tv (t ^ 2) a (r + 1) b) (!b) (U σ M (r + 2) X))⁻¹ +
        ∑ i ∈ Ch σ M a X b, tv (t ^ 2) a (r + 1) (!b) (U σ M (r + 1) (nx σ X (mk b i))) =
        ∑ o ∈ insertNone (Ch σ M a X b), B o := by rw [sum_insertNone]
    rw [eA, eB]
    have bn := bs_nonneg a (fun s => (tv_mem hT a (r + 1) b s).1.le) (!b) (U σ M (r + 2) X)
    have bn' := mul_nonneg hT.le bn
    have res := contract (insertNone (Ch σ M a X b)) (a := A) (b := B) hT (m := a + 1)
      (by rw [card_insertNone]; exact Nat.add_le_add_right (cC b) 1)
      (fun o _ => by
        cases o
        · exact ⟨q_pos ht _ _, q_le_one ht _ _⟩
        · exact ⟨q_pos ht _ _, q_le_one ht _ _⟩)
      (fun o _ => by
        cases o
        · exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
        · exact tv_mem hT a _ _ _)
      (fun o ho => by
        cases o with
        | none => exact F1
        | some i => exact child b S₁ S₁V (mem_insert_self _ _) i (some_mem_insertNone.mp ho))
      hκ ε0
    refine res.trans (le_of_eq ?_)
    rw [hε, pow_succ]; ring

end
end CubeCount
