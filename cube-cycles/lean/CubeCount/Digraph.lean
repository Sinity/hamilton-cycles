import CubeCount.Trace
import CubeCount.Merge

/-! # Permutations along the arcs of a digraph

`theta_sum`: the sum of `ρ ^ #support` over all permutations that move points only along arcs is at
most `exp (∑ ρ ^ #c)` over the directed cycles `c`. `card_dcyc_le`: the number of directed cycles of
length `s` is at most `trace (A ^ s) / s`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop) [∀ v w, Decidable (A v w)]

/-- The adjacency matrix of a digraph. -/
def adjD : Matrix V V ℝ := Matrix.of fun v w => if A v w then 1 else 0

open Classical in
/-- The directed cycles. -/
noncomputable def dcyc : Finset (Perm V) := univ.filter fun c => c.IsCycle ∧ ∀ v ∈ c.supportFinset, A v (c v)

/-- The permutations moving only points of `I`, and these along arcs. -/
def Theta (I : Finset V) : Finset (Perm V) := univ.filter fun θ => ∀ v, θ v ≠ v → v ∈ I ∧ A v (θ v)

variable {A}

theorem mem_dcyc {c : Perm V} : c ∈ dcyc A ↔ c.IsCycle ∧ ∀ v ∈ c.supportFinset, A v (c v) := by
  simp [dcyc]

theorem mem_Theta {I : Finset V} {θ : Perm V} : θ ∈ Theta A I ↔ ∀ v, θ v ≠ v → v ∈ I ∧ A v (θ v) := by
  simp [Theta]

omit [Fintype V] [DecidableEq V] in
theorem adjD_nonneg (v w : V) : 0 ≤ adjD A v w := by
  rw [adjD, Matrix.of_apply]; split_ifs <;> simp

theorem adjD_pow_nonneg (n : ℕ) (v w : V) : 0 ≤ (adjD A ^ n) v w := by
  induction n generalizing w with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih k) (adjD_nonneg k w)

/-- Entries of powers count walks. -/
theorem card_walks_le (s : ℕ) : ∀ (v w : V) (𝒲 : Finset (ℕ → V)), (∀ f ∈ 𝒲, f 0 = v ∧ f s = w) →
    (∀ f ∈ 𝒲, ∀ i < s, A (f i) (f (i + 1))) →
    (∀ f ∈ 𝒲, ∀ f' ∈ 𝒲, (∀ i ≤ s, f i = f' i) → f = f') → (𝒲.card : ℝ) ≤ (adjD A ^ s) v w := by
  classical
  induction s with
  | zero =>
    intro v w 𝒲 h1 _ h3
    have h4 : 𝒲.card ≤ 1 := card_le_one.mpr fun f hf f' hf' => h3 f hf f' hf' fun i hi => by
      rw [Nat.le_zero.mp hi, (h1 f hf).1, (h1 f' hf').1]
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · exact_mod_cast h4
    · have : 𝒲 = ∅ := eq_empty_of_forall_notMem fun f hf => h ((h1 f hf).1.symm.trans (h1 f hf).2)
      simp [this]
  | succ s ih =>
    intro v w 𝒲 h1 h2 h3
    rw [pow_succ', Matrix.mul_apply, card_eq_sum_card_fiberwise (f := fun f => f 1) (t := univ)
      fun f _ => mem_coe.mpr (mem_univ _), Nat.cast_sum]
    refine sum_le_sum fun u _ => ?_
    rw [adjD, Matrix.of_apply]
    split_ifs with hA
    · rw [one_mul]
      have inj : Set.InjOn (fun (f : ℕ → V) i => f (i + 1)) ({f ∈ 𝒲 | f 1 = u} : Finset (ℕ → V)) := by
        intro f hf f' hf' h
        have hf := (mem_filter.mp hf).1
        have hf' := (mem_filter.mp hf').1
        refine h3 f hf f' hf' fun i _ => ?_
        cases i with
        | zero => rw [(h1 f hf).1, (h1 f' hf').1]
        | succ i => exact congrFun h i
      rw [← card_image_of_injOn inj]
      refine ih u w _ ?_ ?_ ?_
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
        obtain ⟨hf, hu⟩ := mem_filter.mp hf
        exact ⟨hu, (h1 f hf).2⟩
      · intro g hg i hi
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
        exact h2 f (mem_filter.mp hf).1 (i + 1) (by omega)
      · intro g hg g' hg' h
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
        obtain ⟨f', hf', rfl⟩ := mem_image.mp hg'
        have hf := (mem_filter.mp hf).1
        have hf' := (mem_filter.mp hf').1
        rw [h3 f hf f' hf' fun i hi => ?_]
        cases i with
        | zero => rw [(h1 f hf).1, (h1 f' hf').1]
        | succ i => exact h i (by omega)
    · rw [zero_mul]
      have : ({f ∈ 𝒲 | f 1 = u} : Finset (ℕ → V)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun f hf hu => hA ?_
        have := h2 f hf 0 (by omega)
        rwa [(h1 f hf).1, hu] at this
      simp [this]

theorem card_dcyc_le (s : ℕ) :
    (s * #{c ∈ dcyc A | c.supportFinset.card = s} : ℝ) ≤ trace (adjD A ^ s) := by
  classical
  have h1 : (s * #{c ∈ dcyc A | c.supportFinset.card = s} : ℝ) =
      ∑ v : V, (#{c ∈ dcyc A | c.supportFinset.card = s ∧ v ∈ c.supportFinset} : ℝ) := by
    have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (dcyc A).filter fun c => c.supportFinset.card = s) (t := (univ : Finset V))
      fun c v => v ∈ c.supportFinset
    have h3 : ∑ c ∈ (dcyc A).filter fun c => c.supportFinset.card = s,
        (bipartiteAbove (fun (c : Perm V) v => v ∈ c.supportFinset) univ c).card =
        s * #{c ∈ dcyc A | c.supportFinset.card = s} := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun c hc => ?_
      rw [← (mem_filter.mp hc).2]
      congr 1; ext v; simp [bipartiteAbove]
    rw [h3] at h2
    have h4 : ∀ v : V, bipartiteBelow (fun (c : Perm V) v => v ∈ c.supportFinset)
        ((dcyc A).filter fun c => c.supportFinset.card = s) v =
        {c ∈ dcyc A | c.supportFinset.card = s ∧ v ∈ c.supportFinset} := fun v => by
      rw [bipartiteBelow, filter_filter]
    simp only [h4] at h2
    exact_mod_cast h2
  rw [h1, trace]
  refine sum_le_sum fun v _ => ?_
  rw [Matrix.diag_apply]
  set C := {c ∈ dcyc A | c.supportFinset.card = s ∧ v ∈ c.supportFinset} with hC
  have prop : ∀ c ∈ C, c.IsCycle ∧ (∀ v ∈ c.supportFinset, A v (c v)) ∧ c.supportFinset.card = s ∧
      v ∈ c.supportFinset := by
    intro c hc
    obtain ⟨h2, h3, h4⟩ := mem_filter.mp hc
    exact ⟨(mem_dcyc.mp h2).1, (mem_dcyc.mp h2).2, h3, h4⟩
  have det : ∀ c ∈ C, ∀ c' ∈ C, (∀ i ≤ s, (c ^ i) v = (c' ^ i) v) → c = c' := by
    intro c hc c' hc' h
    obtain ⟨a1, a2, a3, a4⟩ := prop c hc
    obtain ⟨b1, b2, b3, b4⟩ := prop c' hc'
    have ho : orderOf c = s := a1.orderOf.trans a3
    have ho' : orderOf c' = s := b1.orderOf.trans b3
    have s0 : 0 < s := ho ▸ orderOf_pos c
    have all : ∀ i, (c ^ i) v = (c' ^ i) v := fun i => by
      rw [← pow_mod_orderOf c, ← pow_mod_orderOf c', ho, ho']
      exact h _ (Nat.mod_lt _ s0).le
    have on : ∀ x, c.SameCycle v x → c x = c' x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := hx.exists_pow_eq'
      have := all (i + 1)
      rwa [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← all i] at this
    have same : ∀ x, c.SameCycle v x ↔ c'.SameCycle v x := fun x =>
      ⟨fun hx => by
        obtain ⟨i, _, rfl⟩ := hx.exists_pow_eq'
        rw [all]; exact ⟨i, by rw [zpow_natCast]⟩, fun hx => by
        obtain ⟨i, _, rfl⟩ := hx.exists_pow_eq'
        rw [← all]; exact ⟨i, by rw [zpow_natCast]⟩⟩
    have mv := mem_supportFinset_iff.mp a4
    have mv' := mem_supportFinset_iff.mp b4
    ext x
    by_cases hx : c.SameCycle v x
    · exact on x hx
    · have e1 : c x = x := by
        by_contra e; exact hx (a1.sameCycle mv e)
      have e2 : c' x = x := by
        by_contra e; exact hx ((same x).mpr (b1.sameCycle mv' e))
      rw [e1, e2]
  have inj : Set.InjOn (fun (c : Perm V) (i : ℕ) => (c ^ i) v) C := fun c hc c' hc' h =>
    det c hc c' hc' fun i _ => congrFun h i
  rw [← card_image_of_injOn inj]
  refine card_walks_le s v v _ ?_ ?_ ?_
  · intro f hf
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
    obtain ⟨a1, a2, a3, a4⟩ := prop c hc
    refine ⟨rfl, ?_⟩
    have : c ^ s = 1 := by rw [← a3, ← a1.orderOf, pow_orderOf_eq_one]
    simp only [this, Perm.one_apply]
  · intro f hf i _
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
    obtain ⟨a1, a2, a3, a4⟩ := prop c hc
    have := a2 _ (pow_apply_mem_supportFinset (n := i).mpr a4)
    simp only [pow_succ', Perm.mul_apply]
    exact this
  · intro f hf f' hf' h
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hf'
    rw [det c hc c' hc' h]

theorem factors_dcyc {I : Finset V} {θ : Perm V} (h : θ ∈ Theta A I) : θ.cycleFactorsFinset ⊆ dcyc A := by
  intro c hc
  obtain ⟨h1, h2⟩ := mem_cycleFactorsFinset_iff.mp hc
  refine mem_dcyc.mpr ⟨h1, fun v hv => ?_⟩
  have h3 := h2 v hv
  rw [h3]
  refine (mem_Theta.mp h v ?_).2
  rw [← h3]; exact mem_supportFinset_iff.mp hv

theorem theta_sum {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ θ ∈ Theta A univ, ρ ^ θ.supportFinset.card ≤ Real.exp (∑ c ∈ dcyc A, ρ ^ c.supportFinset.card) := by
  classical
  calc ∑ θ ∈ Theta A univ, ρ ^ θ.supportFinset.card
      = ∑ θ ∈ Theta A univ, ∏ c ∈ θ.cycleFactorsFinset, ρ ^ c.supportFinset.card := by
        refine sum_congr rfl fun θ _ => ?_
        rw [prod_pow_eq_pow_sum]
        congr 1
        rw [← sum_cycleType, cycleType_def]; rfl
    _ = ∑ t ∈ (Theta A univ).image cycleFactorsFinset, ∏ c ∈ t, ρ ^ c.supportFinset.card :=
        (sum_image (f := fun t : Finset (Perm V) => ∏ c ∈ t, ρ ^ c.supportFinset.card)
          fun θ _ θ' _ h => cycleFactorsFinset_injective h).symm
    _ ≤ ∑ t ∈ (dcyc A).powerset, ∏ c ∈ t, ρ ^ c.supportFinset.card := by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ =>
          prod_nonneg fun c _ => by positivity
        obtain ⟨θ, hθ, rfl⟩ := mem_image.mp ht
        exact mem_powerset.mpr (factors_dcyc hθ)
    _ = ∏ c ∈ dcyc A, (ρ ^ c.supportFinset.card + 1) := by
        rw [prod_add]; simp
    _ ≤ ∏ c ∈ dcyc A, Real.exp (ρ ^ c.supportFinset.card) :=
        Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ => Real.add_one_le_exp _
    _ = _ := (Real.exp_sum _ _).symm

end CubeCount
