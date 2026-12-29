import CubeCount.Trace
import CubeCount.Weighted
import CubeCount.Schrijver

/-! # Squares with two opposite edges in a random matching -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

theorem Z_anti {t : ℝ} (ht : 0 < t) (S : Finset V) : Z Γ t S ≤ Z Γ t ∅ := by
  refine sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) fun σ _ _ => (wt_pos ht σ).le
  obtain ⟨a, b, _⟩ := mem_mats.mp hσ
  exact mem_mats.mpr ⟨a, b, by simp⟩

/-- Two given edges are both in the matching with probability at most `t ^ 4`. -/
theorem two_edges {t : ℝ} (ht : 0 < t) {b c u u' : V} (hbc : b ≠ c) (hbu : Γ.Adj b u)
    (hcu : Γ.Adj c u') (hcu' : c ≠ u) :
    ∑ σ ∈ mats Γ ∅ with σ b = u ∧ σ c = u', wt t σ ≤ t ^ 4 * Z Γ t ∅ := by
  by_cases h : u' = u ∨ u' = b
  · rw [sum_eq_zero_iff_of_nonneg (fun σ _ => (wt_pos ht σ).le) |>.mpr]
    · exact mul_nonneg (by positivity) (Z_pos ht ∅).le
    · intro σ hσ
      exfalso
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hσ
      obtain ⟨a, _, _⟩ := mem_mats.mp h1
      rcases h with rfl | rfl
      · exact hbc (σ.injective (h2.trans h3.symm))
      · have := a c
        rw [h3, h2] at this
        exact hcu' this.symm
  push Not at h
  have h1 := swap_sum (Γ := Γ) (t := t) (S := ∅) (v := b) (u := u) (by simp) (by simp) hbu
    fun σ => if σ c = u' then 1 else 0
  have e1 : ∑ σ ∈ mats Γ ∅ with σ b = u ∧ σ c = u', wt t σ =
      ∑ σ ∈ mats Γ ∅ with σ b = u, wt t σ * if σ c = u' then 1 else 0 := by
    rw [← filter_filter, sum_filter (p := fun σ : Perm V => σ c = u')]
    exact sum_congr rfl fun σ _ => by split_ifs <;> simp
  have e2 : ∑ σ ∈ mats Γ (insert u (insert b ∅)), wt t σ *
      (if (σ * swap b u) c = u' then 1 else 0) =
      ∑ σ ∈ mats Γ (insert u (insert b ∅)) with σ c = u', wt t σ * 1 := by
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hbc.symm hcu']
    split_ifs <;> simp
  rw [e1, h1, e2, swap_sum (by simp [hbc.symm, hcu']) (by simp [h.1, h.2]) hcu fun _ => 1]
  have h2 := Z_anti (Γ := Γ) ht (insert u' (insert c (insert u (insert b ∅))))
  rw [Z] at h2
  simp only [mul_one]
  have : (0 : ℝ) ≤ t ^ 4 := by positivity
  calc t ^ 2 * (t ^ 2 * ∑ σ ∈ mats Γ (insert u' (insert c (insert u (insert b ∅)))), wt t σ) =
      t ^ 4 * ∑ σ ∈ mats Γ (insert u' (insert c (insert u (insert b ∅)))), wt t σ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 this

/-- The trace of the square counts opposite pairs. -/
theorem trace_alt_sq {σ : Perm V} : trace (alt Γ σ ^ 2) =
    ((#{p : V × V | σ p.1 ≠ p.1 ∧ σ p.2 ≠ p.2 ∧ p.1 ≠ p.2 ∧ Γ.Adj p.1 (σ p.2) ∧ Γ.Adj p.2 (σ p.1)} : ℕ) : ℝ) := by
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type, trace]
  refine sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, sq, Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [alt, Matrix.of_apply, Matrix.of_apply]
  by_cases h : σ b ≠ b ∧ σ c ≠ c ∧ b ≠ c ∧ Γ.Adj b (σ c) ∧ Γ.Adj c (σ b)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp [h1, h2, h3, h3.symm, h4, h5, h4.symm, h5.symm]
  · rw [ite_eq_right h, Nat.cast_zero]
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
    exact h ⟨h1.1, h1.2.1, h1.2.2.2, h2.2.2.1.symm, h1.2.2.1.symm⟩

/-- Squares for small activity. -/
theorem squares_small {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D)
    (hco : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2) {t : ℝ} (ht : 0 < t) :
    ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2) ≤
      2 * Fintype.card V * D ^ 2 * t ^ 4 * Z Γ t ∅ := by
  classical
  -- all quadruples `(b, c, u, u')`
  let Q : Finset ((V × V) × (V × V)) := univ.filter fun q => q.1.1 ≠ q.1.2 ∧ Γ.Adj q.1.1 q.2.1 ∧
    Γ.Adj q.1.2 q.2.1 ∧ Γ.Adj q.1.1 q.2.2 ∧ Γ.Adj q.1.2 q.2.2
  have h1 : ∀ σ ∈ mats Γ ∅, trace (alt Γ σ ^ 2) ≤
      ∑ q ∈ Q, if σ q.1.1 = q.2.1 ∧ σ q.1.2 = q.2.2 then (1 : ℝ) else 0 := by
    intro σ hσ
    obtain ⟨_, s2, _⟩ := mem_mats.mp hσ
    have e : (∑ q ∈ Q, if σ q.1.1 = q.2.1 ∧ σ q.1.2 = q.2.2 then (1 : ℝ) else 0) =
        ((#{q ∈ Q | σ q.1.1 = q.2.1 ∧ σ q.1.2 = q.2.2} : ℕ) : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      exact sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [e, trace_alt_sq, Nat.cast_le]
    refine card_le_card_of_injOn (fun p => (p, (σ p.1, σ p.2))) (fun p hp => ?_) fun p _ p' _ h =>
      (Prod.mk.inj h).1
    obtain ⟨a, b, c, d, f⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, s2 _ a, f, d, s2 _ b⟩, rfl, rfl⟩
  have h2 : (Q.card : ℝ) ≤ 2 * Fintype.card V * D ^ 2 := by
    have : Q.card ≤ 2 * Fintype.card V * D ^ 2 := by
      rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      calc _ ≤ ∑ b : V, ∑ c : V, ∑ u : V, (if Γ.Adj b u then (if Γ.Adj u c then 2 else 0) else 0) := by
            refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
            rw [Fintype.sum_prod_type]
            refine sum_le_sum fun u _ => ?_
            by_cases h : b ≠ c ∧ Γ.Adj b u ∧ Γ.Adj c u
            · obtain ⟨h3, h4, h5⟩ := h
              simp only [h3, h4, h5, h5.symm, ne_eq, not_false_eq_true, true_and, ite_true]
              rw [← card_filter]
              exact hco b c h3
            · have : ∀ u' : V, ¬(b ≠ c ∧ Γ.Adj b u ∧ Γ.Adj c u ∧ Γ.Adj b u' ∧ Γ.Adj c u') :=
                fun u' h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
              simp only [this, ite_false, sum_const_zero]
              exact Nat.zero_le _
        _ = 2 * Fintype.card V * D ^ 2 := by
            have e : ∀ b : V, ∑ c : V, ∑ u : V,
                (if Γ.Adj b u then (if Γ.Adj u c then 2 else 0) else 0) = 2 * D ^ 2 := by
              intro b
              rw [sum_comm]
              have : ∀ u : V, ∑ c : V, (if Γ.Adj b u then (if Γ.Adj u c then 2 else 0) else 0) =
                  if Γ.Adj b u then 2 * D else 0 := by
                intro u
                split_ifs
                · rw [← sum_filter, sum_const, hreg]; simp [mul_comm]
                · simp
              rw [sum_congr rfl fun u _ => this u, ← sum_filter, sum_const, hreg]
              simp; ring
            rw [sum_congr rfl fun b _ => e b, sum_const, card_univ]
            simp; ring
    exact_mod_cast this
  calc ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2)
      ≤ ∑ σ ∈ mats Γ ∅, wt t σ * ∑ q ∈ Q,
          (if σ q.1.1 = q.2.1 ∧ σ q.1.2 = q.2.2 then (1 : ℝ) else 0) :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (h1 σ hσ) (wt_pos ht σ).le
    _ = ∑ q ∈ Q, ∑ σ ∈ mats Γ ∅ with σ q.1.1 = q.2.1 ∧ σ q.1.2 = q.2.2, wt t σ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_filter]
        exact sum_congr rfl fun σ _ => by split_ifs <;> simp
    _ ≤ ∑ _q ∈ Q, t ^ 4 * Z Γ t ∅ := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨a, b, c, d, f⟩ := (mem_filter.mp hq).2
        exact two_edges ht a b f c.ne
    _ = Q.card * (t ^ 4 * Z Γ t ∅) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * Fintype.card V * D ^ 2 * (t ^ 4 * Z Γ t ∅) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (Z_pos ht ∅).le)
    _ = _ := by ring

/-! ### Large activity -/

/-- Ordered opposite pairs of matched edges at vertices with `par = false`. -/
def oppE (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (par : V → Bool) (σ : Perm V) : ℕ :=
  #{p : V × V | (par p.1 = false ∧ par p.2 = false) ∧ σ p.1 ≠ p.1 ∧ σ p.2 ≠ p.2 ∧ p.1 ≠ p.2 ∧
    Γ.Adj p.1 (σ p.2) ∧ Γ.Adj p.2 (σ p.1)}

theorem trace_alt_oppE {par : V → Bool} (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V}
    (hσ : σ ∈ mats Γ ∅) : trace (alt Γ σ ^ 2) = 2 * (oppE Γ par σ : ℝ) := by
  obtain ⟨s1, s2, _⟩ := mem_mats.mp hσ
  rw [trace_alt_sq, oppE]
  set P : V × V → Prop := fun p => σ p.1 ≠ p.1 ∧ σ p.2 ≠ p.2 ∧ p.1 ≠ p.2 ∧
    Γ.Adj p.1 (σ p.2) ∧ Γ.Adj p.2 (σ p.1) with hP
  have hpp : ∀ p, P p → par p.1 = par p.2 := fun p hp => by
    rw [← Bool.not_inj_iff, ← hpar _ _ (s2 _ hp.1), hpar _ _ hp.2.2.2.2]
  have h1 : (univ.filter fun p : V × V => (par p.1 = true ∧ par p.2 = true) ∧ P p).card =
      (univ.filter fun p : V × V => (par p.1 = false ∧ par p.2 = false) ∧ P p).card := by
    have key : ∀ (b b' : Bool), b' = !b → ∀ p ∈ univ.filter fun p : V × V =>
        (par p.1 = b ∧ par p.2 = b) ∧ P p, (σ p.1, σ p.2) ∈ univ.filter fun p : V × V =>
        (par p.1 = b' ∧ par p.2 = b') ∧ P p := by
      intro b b' hb p hp
      obtain ⟨⟨h2, h3⟩, h4, h5, h6, h7, h8⟩ := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only; rw [hpar _ _ (s2 _ h4), h2, hb]
      · simp only; rw [hpar _ _ (s2 _ h5), h3, hb]
      · simp only; rw [s1]; exact h4.symm
      · simp only; rw [s1]; exact h5.symm
      · exact fun e => h6 (σ.injective e)
      · simp only; rw [s1]; exact h8.symm
      · simp only; rw [s1]; exact h7.symm
    refine card_nbij' (fun p => (σ p.1, σ p.2)) (fun p => (σ p.1, σ p.2)) (key true false rfl)
      (key false true rfl) ?_ ?_ <;> intro p _ <;> simp [s1]
  have h2 : (univ.filter fun p : V × V => P p) =
      (univ.filter fun p : V × V => (par p.1 = true ∧ par p.2 = true) ∧ P p) ∪
      (univ.filter fun p : V × V => (par p.1 = false ∧ par p.2 = false) ∧ P p) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hp
      have h3 := hpp p hp
      cases h4 : par p.1
      · right; exact ⟨⟨rfl, by rw [← h3, h4]⟩, hp⟩
      · left; exact ⟨⟨rfl, by rw [← h3, h4]⟩, hp⟩
    · rintro (h | h) <;> exact h.2
  have h3 : Disjoint (univ.filter fun p : V × V => (par p.1 = true ∧ par p.2 = true) ∧ P p)
      (univ.filter fun p : V × V => (par p.1 = false ∧ par p.2 = false) ∧ P p) := by
    rw [disjoint_left]
    intro p hp hp'
    have a := (mem_filter.mp hp).2.1.1
    have b := (mem_filter.mp hp').2.1.1
    rw [a] at b
    exact absurd b (by simp)
  have h4 : (univ.filter fun p : V × V => P p).card =
      2 * (univ.filter fun p : V × V => (par p.1 = false ∧ par p.2 = false) ∧ P p).card := by
    rw [h2, card_union_of_disjoint h3, h1]; ring
  exact_mod_cast h4

/-- The sum of `exp (#opposite pairs / D)` over all matchings. -/
theorem sum_exp_opp {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u)
    (hco : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2) {t : ℝ} (ht : 0 < t) :
    ∑ σ ∈ mats Γ ∅, wt t σ * Real.exp (oppE Γ par σ / (2 * D)) ≤
      (1 + t * Real.exp (g D / 2)) ^ Fintype.card V := by
  classical
  have h1 : ∀ X : Finset V, ∑ σ ∈ mats Γ ∅ with σ.supportFinset = X,
      wt t σ * Real.exp (oppE Γ par σ / (2 * D)) ≤ (t * Real.exp (g D / 2)) ^ X.card := by
    intro X
    -- the two sides of `X`
    let A := {v : V // v ∈ X ∧ par v = false}
    let B := {v : V // v ∈ X ∧ par v = true}
    let adj : A → B → Prop := fun a b => Γ.Adj a b
    rcases ((mats Γ ∅).filter fun σ => σ.supportFinset = X).eq_empty_or_nonempty with h0 | ⟨σ₀, h0⟩
    · rw [h0, sum_empty]; positivity
    -- the bijection of a matching
    let K : Perm V → Prop := fun σ => (∀ v, σ (σ v) = v) ∧ ∀ v ∈ X, σ v ∈ X ∧ par (σ v) = !par v
    have hK : ∀ σ ∈ (mats Γ ∅).filter (fun σ => σ.supportFinset = X), K σ := by
      intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.mp hσ
      obtain ⟨s1, s2, _⟩ := mem_mats.mp h1
      refine ⟨s1, fun v hv => ?_⟩
      rw [← h2] at hv ⊢
      exact ⟨apply_mem_supportFinset.mpr hv, hpar _ _ (s2 v (mem_supportFinset_iff.mp hv))⟩
    let toE : (σ : Perm V) → K σ → (A ≃ B) := fun σ h =>
      ⟨fun a => ⟨σ a, (h.2 a a.2.1).1, by rw [(h.2 a a.2.1).2, a.2.2]; rfl⟩,
       fun b => ⟨σ b, (h.2 b b.2.1).1, by rw [(h.2 b b.2.1).2, b.2.2]; rfl⟩,
       fun a => Subtype.ext (h.1 a), fun b => Subtype.ext (h.1 b)⟩
    let J : Perm V → (A ≃ B) := fun σ => if h : K σ then toE σ h else toE σ₀ (hK σ₀ h0)
    have hJ : ∀ σ, K σ → ∀ a : A, ((J σ a : B) : V) = σ a := fun σ h a => by
      simp only [J, h, dite_true]; rfl
    have hJ' : ∀ σ, K σ → ∀ b : B, (((J σ).symm b : A) : V) = σ b := fun σ h b => by
      simp only [J, h, dite_true]; rfl
    have cX : X.card = 2 * Fintype.card A := by
      have h1 : Fintype.card A = Fintype.card B := Fintype.card_congr (J σ₀)
      have h2 : Fintype.card A = (X.filter fun v => par v = false).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      have h3 : Fintype.card B = (X.filter fun v => ¬par v = false).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      have h4 := card_filter_add_card_filter_not (s := X) fun v => par v = false
      omega
    have h2 := weighted_bregman (adj := adj) hD (fun a => (?_ : _ ≤ D)) fun a b hab => ?_
    · have h3 : ∑ σ ∈ mats Γ ∅ with σ.supportFinset = X, Real.exp (oppE Γ par σ / (2 * D)) ≤
          ∑ e : A ≃ B with ∀ a, adj a (e a), Real.exp (opp adj univ e / (2 * D)) := by
        refine sum_le_sum_of_injOn J ?_ ?_ ?_ fun _ _ _ => (Real.exp_pos _).le
        · intro σ hσ σ' hσ' h
          have a := hK σ hσ
          have a' := hK σ' hσ'
          ext v
          by_cases hv : v ∈ X
          · cases hp : par v
            · have := congrArg (fun e : A ≃ B => ((e ⟨v, hv, hp⟩ : B) : V)) h
              simpa only [hJ σ a, hJ σ' a'] using this
            · have := congrArg (fun e : A ≃ B => ((e.symm ⟨v, hv, hp⟩ : A) : V)) h
              simpa only [hJ' σ a, hJ' σ' a'] using this
          · have b := hv; have b' := hv
            rw [← (mem_filter.mp hσ).2, mem_supportFinset_iff, not_not] at b
            rw [← (mem_filter.mp hσ').2, mem_supportFinset_iff, not_not] at b'
            rw [b, b']
        · intro e he
          obtain ⟨σ, hσ, rfl⟩ := mem_image.mp he
          obtain ⟨h1, h2⟩ := mem_filter.mp hσ
          refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
          change Γ.Adj a (J σ a : B)
          rw [hJ σ (hK σ hσ)]
          exact (mem_mats.mp h1).2.1 a (mem_supportFinset_iff.mp (h2 ▸ a.2.1))
        · intro σ hσ
          have a := hK σ hσ
          have hs := (mem_filter.mp hσ).2
          refine le_of_eq ?_
          congr 3
          rw [oppE, opp]
          symm
          refine card_nbij (fun p => ((p.1 : V), (p.2 : V))) ?_ ?_ ?_
          · intro p hp
            obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hp).2
            change Γ.Adj _ _ at h2 h3
            rw [hJ σ a] at h2 h3
            exact mem_filter.mpr ⟨mem_univ _, ⟨p.1.2.2, p.2.2.2⟩,
              mem_supportFinset_iff.mp (hs ▸ p.1.2.1), mem_supportFinset_iff.mp (hs ▸ p.2.2.1),
              fun e => h1 (Subtype.ext e), h2, h3⟩
          · intro p _ p' _ h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
          · intro p hp
            obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ := (mem_filter.mp hp).2
            have m1 : p.1 ∈ X := hs ▸ mem_supportFinset_iff.mpr h3
            have m2 : p.2 ∈ X := hs ▸ mem_supportFinset_iff.mpr h4
            refine ⟨(⟨p.1, m1, h1⟩, ⟨p.2, m2, h2⟩), ?_, rfl⟩
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, fun e =>
              h5 (congrArg Subtype.val e), ?_, ?_⟩
            · change Γ.Adj _ _; rw [hJ σ a]; exact h6
            · change Γ.Adj _ _; rw [hJ σ a]; exact h7
      have h4 : ∑ a : A, g (#{b | adj a b}) ≤ Fintype.card A * g D := by
        refine (sum_le_sum fun a _ => g_mono (?_ : _ ≤ D)).trans_eq (by simp)
        rw [← hreg (a : V)]
        exact card_le_card_of_injOn (fun b => (b : V)) (fun b hb => by simpa [adj] using hb)
          Subtype.val_injective.injOn
      have h5 : ∀ σ ∈ (mats Γ ∅).filter (fun σ => σ.supportFinset = X),
          wt t σ * Real.exp (oppE Γ par σ / (2 * D)) =
            t ^ X.card * Real.exp (oppE Γ par σ / (2 * D)) := by
        intro σ hσ; rw [wt, (mem_filter.mp hσ).2]
      rw [sum_congr rfl h5, ← mul_sum, mul_pow]
      refine mul_le_mul_of_nonneg_left ((h3.trans h2).trans ?_) (by positivity)
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, cX]
      push_cast
      linarith
    · rw [← hreg (a : V)]
      exact card_le_card_of_injOn (fun b => (b : V)) (fun b hb => by simpa [adj] using hb)
        Subtype.val_injective.injOn
    · refine le_trans ?_ (hco a b fun e => hab (Subtype.ext e))
      exact card_le_card_of_injOn (fun b => (b : V)) (fun b hb => by simpa [adj] using hb)
        Subtype.val_injective.injOn
  have h2 : ∑ σ ∈ mats Γ ∅, wt t σ * Real.exp (oppE Γ par σ / (2 * D)) =
      ∑ X ∈ (univ : Finset V).powerset, ∑ σ ∈ mats Γ ∅ with σ.supportFinset = X,
        wt t σ * Real.exp (oppE Γ par σ / (2 * D)) :=
    (sum_fiberwise_of_maps_to (fun σ _ => by simp) _).symm
  rw [h2]
  refine (sum_le_sum fun X _ => h1 X).trans_eq ?_
  have h3 := Finset.sum_pow_mul_eq_add_pow (t * Real.exp (g D / 2)) 1 (univ : Finset V)
  simp only [one_pow, mul_one, card_univ] at h3
  rw [h3, add_comm]

/-! ### Perfect matchings -/

variable (Γ) in
/-- The perfect matchings of a bipartite graph, as bijections between the sides. -/
def pms (par : V → Bool) : Finset ({v : V // par v = false} ≃ {v : V // par v = true}) :=
  choices fun a => univ.filter fun b => Γ.Adj a b

theorem mem_pms {par : V → Bool} {e : {v : V // par v = false} ≃ {v : V // par v = true}} :
    e ∈ pms Γ par ↔ ∀ a : {v : V // par v = false}, Γ.Adj a (e a) := by
  rw [pms, mem_choices]
  exact forall_congr' fun a => by rw [mem_filter]; simp

/-- The other end of the edge at a vertex. -/
def other {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true}) (v : V) : V :=
  if h : par v = false then (e ⟨v, h⟩ : V) else e.symm ⟨v, by simpa using h⟩

omit [Fintype V] [DecidableEq V] in
theorem other_false {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true})
    {v : V} (h : par v = false) : other e v = e ⟨v, h⟩ := dite_eq_left h

omit [Fintype V] [DecidableEq V] in
theorem other_true {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true})
    {v : V} (h : par v = true) : other e v = e.symm ⟨v, h⟩ := dite_eq_right (by simp [h])

omit [Fintype V] [DecidableEq V] in
theorem other_other {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true}) :
    Function.Involutive (other e) := by
  intro v
  cases h : par v
  · rw [other_false e h, other_true e (e ⟨v, h⟩).2]; simp
  · rw [other_true e h, other_false e (e.symm ⟨v, h⟩).2]; simp

/-- The involution of a perfect matching. -/
def invol {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true}) : Perm V :=
  (other_other e).toPerm _

omit [Fintype V] [DecidableEq V] in
theorem invol_false {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true})
    {v : V} (h : par v = false) : invol e v = e ⟨v, h⟩ := other_false e h

omit [Fintype V] [DecidableEq V] in
theorem invol_true {par : V → Bool} (e : {v : V // par v = false} ≃ {v : V // par v = true})
    {v : V} (h : par v = true) : invol e v = e.symm ⟨v, h⟩ := other_true e h

theorem pms_le_Z {par : V → Bool} {t : ℝ} (ht : 0 < t) :
    ((pms Γ par).card : ℝ) * t ^ Fintype.card V ≤ Z Γ t ∅ := by
  classical
  have h1 : ∀ e ∈ pms Γ par, ∀ v, Γ.Adj v (invol e v) := by
    intro e he v
    rw [mem_pms] at he
    cases h : par v
    · rw [invol_false e h]; exact he ⟨v, h⟩
    · rw [invol_true e h]
      have := he (e.symm ⟨v, h⟩)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
  rw [← nsmul_eq_mul, ← sum_const, Z]
  refine sum_le_sum_of_injOn invol ?_ ?_ ?_ fun σ _ _ => (wt_pos ht σ).le
  · intro e _ e' _ h
    ext a
    have := congrArg (fun σ : Perm V => σ a) h
    simpa only [invol_false _ a.2] using this
  · intro σ hσ
    obtain ⟨e, he, rfl⟩ := mem_image.mp hσ
    exact mem_mats.mpr ⟨other_other e, fun v _ => h1 e he v, by simp⟩
  · intro e he
    have : (invol e).supportFinset = univ := by
      ext v; simpa using (h1 e he v).ne'
    rw [wt, this, card_univ]

theorem card_sides {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u) :
    (∀ a : {v : V // par v = false}, #{b : {v : V // par v = true} | Γ.Adj a b} = D) ∧
    (∀ b : {v : V // par v = true}, #{a : {v : V // par v = false} | Γ.Adj a b} = D) ∧
    Fintype.card {v : V // par v = false} = Fintype.card {v : V // par v = true} ∧
    Fintype.card V = 2 * Fintype.card {v : V // par v = false} := by
  have h1 : ∀ a : {v : V // par v = false}, #{b : {v : V // par v = true} | Γ.Adj a b} = D := by
    intro a
    rw [← hreg (a : V)]
    refine card_nbij (fun b => (b : V)) (fun b hb => by simpa using hb)
      Subtype.val_injective.injOn fun u hu => ?_
    have hu' := (mem_filter.mp hu).2
    exact ⟨⟨u, by rw [hpar _ _ hu', a.2]; rfl⟩, by simpa using hu', rfl⟩
  have h2 : ∀ b : {v : V // par v = true}, #{a : {v : V // par v = false} | Γ.Adj a b} = D := by
    intro b
    rw [← hreg (b : V)]
    refine card_nbij (fun a => (a : V)) (fun a ha => by simpa using ((mem_filter.mp ha).2).symm)
      Subtype.val_injective.injOn fun u hu => ?_
    have hu' := (mem_filter.mp hu).2
    exact ⟨⟨u, by rw [hpar _ _ hu', b.2]; rfl⟩, by simpa using hu'.symm, rfl⟩
  have h3 : Fintype.card {v : V // par v = false} = Fintype.card {v : V // par v = true} := by
    have a1 := sum_congr rfl fun a (_ : a ∈ (univ : Finset {v : V // par v = false})) => h1 a
    have a2 := sum_congr rfl fun b (_ : b ∈ (univ : Finset {v : V // par v = true})) => h2 b
    simp only [card_filter, sum_const, card_univ, smul_eq_mul] at a1 a2
    rw [sum_comm] at a1
    exact Nat.eq_of_mul_eq_mul_right hD (a1.symm.trans a2)
  refine ⟨h1, h2, h3, ?_⟩
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset V)) fun v => par v = false
  have h5 : Fintype.card {v : V // par v = false} = #{v : V | par v = false} := Fintype.card_subtype _
  have h6 : Fintype.card {v : V // par v = true} = #{v : V | ¬par v = false} := by
    rw [Fintype.card_subtype]; congr 1; ext v; simp
  rw [card_univ] at h4
  omega

theorem Z_ge {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {t : ℝ} (ht : 0 < t) :
    (√(D / Real.exp 1) * t) ^ Fintype.card V ≤ Z Γ t ∅ := by
  obtain ⟨h1, h2, h3, h4⟩ := card_sides hD hreg hpar
  have h5 := exp_le_choices hD h3
    (fun a => univ.filter fun b : {v : V // par v = true} => Γ.Adj a b) h1 (by simpa using h2)
  refine le_trans ?_ (pms_le_Z (par := par) ht)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) h5) (by positivity)
  rw [h4, pow_mul, Real.sq_sqrt (by positivity)]

/-- Jensen's inequality for weighted sums. -/
theorem jensen {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) {P E : ℝ}
    (hP : ∑ i ∈ s, p i = P) (hP0 : 0 < P) (hE : ∑ i ∈ s, p i * Real.exp (a i) ≤ E) :
    ∑ i ∈ s, p i * a i ≤ P * Real.log (E / P) := by
  have hE0 : 0 < E := by
    refine lt_of_lt_of_le ?_ hE
    obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero (hP ▸ hP0.ne')
    exact sum_pos' (fun i hi => mul_nonneg (hp i hi) (Real.exp_pos _).le)
      ⟨i, hi, mul_pos (lt_of_le_of_ne (hp i hi) h.symm) (Real.exp_pos _)⟩
  set c := Real.log (E / P) with hc
  have h1 : ∀ i ∈ s, p i * a i ≤ p i * (c - 1) + Real.exp (-c) * (p i * Real.exp (a i)) := by
    intro i hi
    have h2 := Real.add_one_le_exp (a i - c)
    rw [Real.exp_sub] at h2
    have h3 : Real.exp (a i) / Real.exp c = Real.exp (-c) * Real.exp (a i) := by
      rw [Real.exp_neg]; field_simp
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_left (show a i ≤ c - 1 + Real.exp (-c) * Real.exp (a i) by
      linarith) (hp i hi)
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_mul, hP, ← mul_sum]
  have h4 : Real.exp (-c) = P / E := by
    rw [hc, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h5 : Real.exp (-c) * ∑ i ∈ s, p i * Real.exp (a i) ≤ P := by
    rw [h4]
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_
    field_simp
  linarith

/-- Squares for large activity. -/
theorem squares_large {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u)
    (hco : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2) {t : ℝ} (ht : 0 < t) :
    ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2) ≤ 4 * D * Fintype.card V *
      ((1 / √(D / Real.exp 1)) / t + (Real.exp (g D / 2) / √(D / Real.exp 1) - 1)) * Z Γ t ∅ := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have he := Real.exp_pos 1
  set w := √(D / Real.exp 1) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hZ := Z_pos (Γ := Γ) ht ∅
  have h1 := jensen (mats Γ ∅) (wt t) (fun σ => (oppE Γ par σ : ℝ) / (2 * D))
    (fun σ _ => (wt_pos ht σ).le) rfl hZ (sum_exp_opp hD hreg hpar hco ht)
  have h2 := Z_ge hD hreg hpar ht
  rw [← hw] at h2
  have h3 : Real.log ((1 + t * Real.exp (g D / 2)) ^ Fintype.card V / Z Γ t ∅) ≤
      Fintype.card V * ((1 / w) / t + (Real.exp (g D / 2) / w - 1)) := by
    have a1 : (1 + t * Real.exp (g D / 2)) ^ Fintype.card V / Z Γ t ∅ ≤
        ((1 + t * Real.exp (g D / 2)) / (w * t)) ^ Fintype.card V := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    refine (Real.log_le_log (by positivity) a1).trans ?_
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_)
      (by positivity)
    field_simp
    ring
  have h4 : ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2) =
      4 * D * ∑ σ ∈ mats Γ ∅, wt t σ * ((oppE Γ par σ : ℝ) / (2 * D)) := by
    rw [mul_sum]
    refine sum_congr rfl fun σ hσ => ?_
    rw [trace_alt_oppE hpar hσ]
    field_simp
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hZ.le))
    (show (0 : ℝ) ≤ 4 * D by positivity)
  refine h5.trans_eq ?_
  rw [Z]; ring

end
end CubeCount
