import CubeCount.Supply
import CubeCount.Typical
import CubeCount.Prune
import CubeCount.Moments

/-! # The digraph of a cover

`arc₁` is the relation of `Supply`, but with arcs between edges that have a common vertex. All its in- and
out-degrees are `2 D - 1`, so it is given by a permutation of stubs (`cover_stubs`), which has few short
closed walks. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {par : V → Bool}

/-- The arcs between different edges of a cover. -/
def arc₁ (Γ : SimpleGraph V) (par : V → Bool) (σ : Perm V) (v w : V) : Prop :=
  Γ.Adj (le par σ v) (re par σ w) ∧ w ≠ v

instance (σ : Perm V) (v w : V) : Decidable (arc₁ Γ par σ v w) := by unfold arc₁; infer_instance

omit [Fintype V] in
theorem ne_inv {σ : Perm V} (hg : Good σ) (x : V) : x ≠ σ⁻¹ x := fun e => hg.ne x (by
  have := congrArg σ e
  rwa [ap_inv] at this)

theorem fiber_re {σ : Perm V} (hg : Good σ) (hp' : ∀ v, par (σ v) = !par v) {x : V}
    (hp : par x = true) : #{v | re par σ v = x} = 2 := by
  have : (univ.filter fun v => re par σ v = x) = {x, σ⁻¹ x} := by
    ext v
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, hv⟩
      rw [re] at hv
      split_ifs at hv
      · exact Or.inl hv
      · exact Or.inr (by rw [← hv, inv_ap])
    · rintro (rfl | rfl)
      · exact ⟨mem_univ _, by rw [re, ite_eq_left hp]⟩
      · refine ⟨mem_univ _, ?_⟩
        have : par (σ⁻¹ x) = false := by
          have := hp' (σ⁻¹ x)
          rw [ap_inv, hp] at this
          simpa using this.symm
        rw [re, ite_eq_right (by rw [this]; simp), ap_inv]
  rw [this, card_pair (ne_inv hg x)]

theorem fiber_le' {σ : Perm V} (hg : Good σ) (hp' : ∀ v, par (σ v) = !par v) {x : V}
    (hp : par x = false) : #{v | le par σ v = x} = 2 := by
  have : (univ.filter fun v => le par σ v = x) = {x, σ⁻¹ x} := by
    ext v
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, hv⟩
      rw [le] at hv
      split_ifs at hv
      · exact Or.inr (by rw [← hv, inv_ap])
      · exact Or.inl hv
    · rintro (rfl | rfl)
      · exact ⟨mem_univ _, by rw [le, ite_eq_right (by simp [hp])]⟩
      · refine ⟨mem_univ _, ?_⟩
        have : par (σ⁻¹ x) = true := by
          have := hp' (σ⁻¹ x)
          rw [ap_inv, hp] at this
          simpa using this.symm
        rw [le, ite_eq_left this, ap_inv]
  rw [this, card_pair (ne_inv hg x)]

theorem card_preim_eq {f : V → V} (P : V → Prop) [DecidablePred P]
    (hf : ∀ x, P x → #{v | f v = x} = 2) : #{v | P (f v)} = 2 * #{x | P x} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := {x | P x}) fun v hv =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [← hf x (mem_filter.mp hx).2]
  congr 1
  ext v
  rw [mem_filter, mem_filter, mem_filter]
  constructor
  · exact fun a => ⟨mem_univ _, a.2⟩
  · exact fun a => ⟨⟨mem_univ _, by rw [a.2]; exact (mem_filter.mp hx).2⟩, a.2⟩

section
variable (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
  (hg : Good σ) {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D)

include hpar h hg hreg

/-- Out-degrees. -/
theorem out_arc₁ (v : V) : #{w | arc₁ Γ par σ v w} = 2 * D - 1 := by
  have hp' : ∀ v, par (σ v) = !par v := fun v => hpar _ _ (h v)
  have h1 := card_preim_eq (f := re par σ) (fun x => Γ.Adj (le par σ v) x) fun x hx =>
    fiber_re hg hp' (by rw [hpar _ _ hx, par_le hpar h]; rfl)
  rw [hreg] at h1
  have h2 : (univ.filter fun w => arc₁ Γ par σ v w) =
      (univ.filter fun w => Γ.Adj (le par σ v) (re par σ w)).erase v := by
    ext w
    rw [mem_filter, mem_erase, mem_filter, arc₁]
    tauto
  have h3 : v ∈ univ.filter fun w => Γ.Adj (le par σ v) (re par σ w) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [le, re]
    split_ifs
    · exact (h v).symm
    · exact h v
  rw [h2, card_erase_of_mem h3, h1]

/-- In-degrees. -/
theorem in_arc₁ (w : V) : #{v | arc₁ Γ par σ v w} = 2 * D - 1 := by
  have hp' : ∀ v, par (σ v) = !par v := fun v => hpar _ _ (h v)
  have h1 := card_preim_eq (f := le par σ) (fun x => Γ.Adj (re par σ w) x) fun x hx =>
    fiber_le' hg hp' (by rw [hpar _ _ hx, par_re hpar h]; rfl)
  rw [hreg] at h1
  have h2 : (univ.filter fun v => arc₁ Γ par σ v w) =
      (univ.filter fun v => Γ.Adj (re par σ w) (le par σ v)).erase w := by
    ext v
    rw [mem_filter, mem_erase, mem_filter, arc₁]
    constructor
    · exact fun a => ⟨fun e => a.2.2 e.symm, mem_univ _, a.2.1.symm⟩
    · exact fun a => ⟨mem_univ _, a.2.2.symm, fun e => a.1 e.symm⟩
  have h3 : w ∈ univ.filter fun v => Γ.Adj (re par σ w) (le par σ v) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [le, re]
    split_ifs
    · exact h w
    · exact (h w).symm
  rw [h2, card_erase_of_mem h3, h1]

end

section
variable (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
  {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} ≤ D)
  (hco : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2)

include hpar h hreg

theorem arc₁_row (v : V) : ∑ w, adjD (arc₁ Γ par σ) v w ≤ 2 * D := by
  have h1 : ∑ w, adjD (arc₁ Γ par σ) v w = (#{w | arc₁ Γ par σ v w} : ℝ) := by simp [adjD]
  rw [h1]
  have h2 := card_preim (f := re par σ) (fun x => (fiber_le x).2) fun x => Γ.Adj (le par σ v) x
  have h3 : #{w | arc₁ Γ par σ v w} ≤ #{w | Γ.Adj (le par σ v) (re par σ w)} :=
    card_le_card (monotone_filter_right _ fun w _ hw => hw.1)
  exact_mod_cast h3.trans (h2.trans (Nat.mul_le_mul_left _ (hreg _)))

theorem arc₁_col (w : V) : ∑ v, adjD (arc₁ Γ par σ) v w ≤ 2 * D := by
  have h1 : ∑ v, adjD (arc₁ Γ par σ) v w = (#{v | arc₁ Γ par σ v w} : ℝ) := by simp [adjD]
  rw [h1]
  have h2 := card_preim (f := le par σ) (fun x => (fiber_le x).1) fun x => Γ.Adj (re par σ w) x
  have h3 : #{v | arc₁ Γ par σ v w} ≤ #{v | Γ.Adj (re par σ w) (le par σ v)} :=
    card_le_card (monotone_filter_right _ fun v _ hv => hv.1.symm)
  exact_mod_cast h3.trans (h2.trans (Nat.mul_le_mul_left _ (hreg _)))

include hco

theorem gram_arc₁ (w w' : V) : ((adjD (arc₁ Γ par σ))ᵀ * adjD (arc₁ Γ par σ)) w w' ≤
    if re par σ w = re par σ w' then (2 * D : ℝ) else 4 := by
  have h1 : ((adjD (arc₁ Γ par σ))ᵀ * adjD (arc₁ Γ par σ)) w w' =
      (#{v | arc₁ Γ par σ v w ∧ arc₁ Γ par σ v w'} : ℝ) := by
    rw [Matrix.mul_apply, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [transpose_apply, adjD, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [h1]
  have h2 : #{v | arc₁ Γ par σ v w ∧ arc₁ Γ par σ v w'} ≤
      #{v | Γ.Adj (re par σ w) (le par σ v) ∧ Γ.Adj (re par σ w') (le par σ v)} :=
    card_le_card (monotone_filter_right _ fun v _ hv => ⟨hv.1.1.symm, hv.2.1.symm⟩)
  have h3 := card_preim (f := le par σ) (fun x => (fiber_le x).1)
    fun x => Γ.Adj (re par σ w) x ∧ Γ.Adj (re par σ w') x
  split_ifs with h4
  · have h5 : #{x | Γ.Adj (re par σ w) x ∧ Γ.Adj (re par σ w') x} ≤ D :=
      (card_le_card (monotone_filter_right _ fun v _ hv => hv.1)).trans (hreg (re par σ w))
    exact_mod_cast h2.trans (h3.trans (Nat.mul_le_mul_left _ h5))
  · exact_mod_cast h2.trans (h3.trans (Nat.mul_le_mul_left _ (hco _ _ h4)))

theorem hs_arc₁ : hs ((adjD (arc₁ Γ par σ))ᵀ * adjD (arc₁ Γ par σ)) ≤ Fintype.card V * (24 * D ^ 2) := by
  set M := adjD (arc₁ Γ par σ) with hM
  have nn : ∀ w w', 0 ≤ (Mᵀ * M) w w' := fun w w' => by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun v _ => mul_nonneg (adjD_nonneg v w) (adjD_nonneg v w')
  have row : ∀ w, ∑ w', (Mᵀ * M) w w' ≤ (2 * D) * (2 * D) := by
    intro w
    simp only [Matrix.mul_apply, transpose_apply]
    rw [sum_comm]
    calc ∑ v, ∑ w', M v w * M v w' = ∑ v, M v w * ∑ w', M v w' := by simp only [mul_sum]
      _ ≤ ∑ v, M v w * (2 * D) := sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (arc₁_row hpar h hreg v) (adjD_nonneg v w)
      _ = (∑ v, M v w) * (2 * D) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (arc₁_col hpar h hreg w) (by positivity)
  rw [hs, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun w _ => ?_
  have key : ∀ w', (Mᵀ * M) w w' ^ 2 ≤
      (if re par σ w' = re par σ w then ((2 : ℝ) * D) ^ 2 else 0) + 4 * (Mᵀ * M) w w' := by
    intro w'
    have h1 := gram_arc₁ hpar h hreg hco w w'
    have h2 := nn w w'
    by_cases h3 : re par σ w = re par σ w'
    · rw [ite_eq_left h3] at h1
      rw [ite_eq_left h3.symm]
      have := pow_le_pow_left₀ h2 h1 2
      linarith
    · rw [ite_eq_right h3] at h1
      rw [ite_eq_right fun e => h3 e.symm, zero_add, sq]
      exact mul_le_mul_of_nonneg_right h1 h2
  refine (sum_le_sum fun w' _ => key w').trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : (#{w' | re par σ w' = re par σ w} : ℝ) ≤ 2 := by
    exact_mod_cast (fiber_le _).2
  have h2 := row w
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((2 : ℝ) * D))
  nlinarith

end

/-! ## Traces of the symmetric matrix -/

theorem hs_add_le (X Y : Matrix V V ℝ) : hs (X + Y) ≤ 2 * hs X + 2 * hs Y := by
  simp only [hs, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (X a b - Y a b)]

/-- Closed walks in the digraph of a cover. -/
theorem sym_traces {A : Matrix V V ℝ} (h0 : ∀ a b, 0 ≤ A a b) {D : ℝ} (hD : 0 < D) {D' : ℝ}
    (hD' : 0 ≤ D') (h1 : hs A ≤ Fintype.card V * (2 * D))
    (h2 : hs (Aᵀ * A) ≤ Fintype.card V * (24 * D ^ 2))
    (hrow : ∀ v, ∑ u, (A + Aᵀ) v u ≤ D') :
    trace ((A + Aᵀ) ^ 3) ≤ 56 * Fintype.card V * (D * √D) ∧
      ∀ m, trace ((A + Aᵀ) ^ (m + 4)) ≤ D' ^ m * (384 * Fintype.card V * D ^ 2) := by
  set n := (Fintype.card V : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set X := A + Aᵀ with hX
  have X0 : ∀ a b, 0 ≤ X a b := fun a b => add_nonneg (h0 a b) (h0 b a)
  have Xs : Xᵀ = X := by rw [hX, transpose_add, transpose_transpose, add_comm]
  have a1 : hs X ≤ n * (8 * D) := by
    have := hs_add_le A Aᵀ
    rw [hs_transpose] at this
    linarith
  have a2 : hs (X ^ 2) ≤ 384 * n * D ^ 2 := by
    have e : X ^ 2 = (A * A + Aᵀ * Aᵀ) + (A * Aᵀ + Aᵀ * A) := by
      rw [sq, hX, add_mul, mul_add, mul_add]; abel
    have b1 : hs (A * A) ≤ n * (24 * D ^ 2) := (hs_sq_le A).trans h2
    have b2 : hs (Aᵀ * Aᵀ) = hs (A * A) := by rw [← transpose_mul, hs_transpose]
    have b3 : hs (A * Aᵀ) = hs (Aᵀ * A) := hs_gram A
    rw [e]
    have c1 := hs_add_le (A * A + Aᵀ * Aᵀ) (A * Aᵀ + Aᵀ * A)
    have c2 := hs_add_le (A * A) (Aᵀ * Aᵀ)
    have c3 := hs_add_le (A * Aᵀ) (Aᵀ * A)
    rw [b2] at c2
    rw [b3] at c3
    linarith
  constructor
  · have h3 := trace_mul_sq X (X ^ 2)
    rw [← pow_succ'] at h3
    refine abs_le_of_sq_le_sq' (h3.trans ?_) (by positivity) |>.2
    have s2 : √D ^ 2 = D := Real.sq_sqrt hD.le
    calc hs X * hs (X ^ 2) ≤ n * (8 * D) * (384 * n * D ^ 2) :=
          mul_le_mul a1 a2 (hs_nonneg _) (by positivity)
      _ = 3072 * (n ^ 2 * D ^ 3) := by ring
      _ ≤ 3136 * (n ^ 2 * D ^ 3) := by
          have : 0 ≤ n ^ 2 * D ^ 3 := by positivity
          linarith
      _ = 3136 * n ^ 2 * D ^ 2 * √D ^ 2 := by rw [s2]; ring
      _ = _ := by ring
  · intro m
    have hcol : ∀ v, ∑ u, X u v ≤ D' := fun v => by
      refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (hrow v)
      rw [← Xs, transpose_apply, Xs]
    have h3 := trace_pow_le (M := X) X0 hD' hrow hcol 2 m
    rw [show 2 + (2 + m) = m + 4 by ring] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left a2 (pow_nonneg hD' m))

/-- **The digraph of a cover as a permutation of stubs.** -/
theorem cover_stubs (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V}
    (h : ∀ v, Γ.Adj v (σ v)) (hg : Good σ) {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D)
    (hco : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2) :
    ∃ s : Perm (V × Fin (2 * D - 2 + 1)), (∀ v u, arc₁ Γ par σ v u → ∃ i, (s (v, i)).1 = u) ∧
      trace (Hm s) = 0 ∧
      (dbl s : ℝ) ≤ 2 * #{x : V × V | arc Γ par σ x.1 x.2 ∧ arc Γ par σ x.2 x.1} +
        4 * Fintype.card V ∧
      trace (Hm s ^ 3) ≤ 56 * Fintype.card V * (D * √D) ∧
      ∀ m : ℕ, trace (Hm s ^ (m + 4)) ≤
        (2 * (((2 * D - 2 : ℕ) : ℝ) + 1)) ^ m * (384 * (Fintype.card V : ℝ) * (D : ℝ) ^ 2) := by
  classical
  have hDe : 2 * D - 2 + 1 = 2 * D - 1 := by omega
  obtain ⟨s, s1, s2⟩ := exists_stubs (d := 2 * D - 2) (arc₁ Γ par σ)
    (fun v => by rw [out_arc₁ hpar h hg hreg v, hDe]) (fun w => by rw [in_arc₁ hpar h hg hreg w, hDe])
  set A := adjD (arc₁ Γ par σ) with hA
  have sH : Hm s = A + Aᵀ := by ext v u; rw [s1]; rfl
  have A0 : ∀ a b, 0 ≤ A a b := adjD_nonneg
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hs1 : hs A ≤ Fintype.card V * (2 * D) := by
    have : ∀ v w, A v w ^ 2 = A v w := fun v w => by
      rw [hA, adjD, Matrix.of_apply]; split_ifs <;> simp
    rw [hs, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    simp only [this]
    exact arc₁_row hpar h (fun v => (hreg v).le) v
  have T := sym_traces A0 D0 (D' := 2 * (((2 * D - 2 : ℕ) : ℝ) + 1)) (by positivity) hs1
    (hs_arc₁ hpar h (fun v => (hreg v).le) hco) (fun v => by rw [← sH]; exact (Hm_row s v).le)
  refine ⟨s, s2, ?_, ?_, by rw [sH]; exact T.1, by rw [sH]; exact T.2⟩
  · rw [trace]
    refine sum_eq_zero fun v _ => ?_
    rw [Matrix.diag_apply, s1]
    have : A v v = 0 := by
      rw [hA, adjD, Matrix.of_apply, ite_eq_right]; exact fun h => h.2 rfl
    rw [this, add_zero]
  · -- parallel edges
    have e1 : ∀ v, #{p : Port (2 * D - 2) × Port (2 * D - 2) | p.1 ≠ p.2 ∧
        (io s (v, p.1)).1 = (io s (v, p.2)).1} ≤
        2 * #{u | arc₁ Γ par σ v u ∧ arc₁ Γ par σ u v} := by
      intro v
      rw [card_eq_sum_card_fiberwise (f := fun p => (io s (v, p.1)).1) (t := univ)
        fun _ _ => mem_univ _, card_filter _ univ, mul_sum]
      refine sum_le_sum fun u _ => ?_
      set P := (univ : Finset (Port (2 * D - 2))).filter fun c => (io s (v, c)).1 = u with hP
      have cP : (P.card : ℝ) = A v u + A u v := (s1 v u)
      have sub : ((univ.filter fun p : Port (2 * D - 2) × Port (2 * D - 2) => p.1 ≠ p.2 ∧
          (io s (v, p.1)).1 = (io s (v, p.2)).1).filter fun p => (io s (v, p.1)).1 = u) ⊆
          P.offDiag := by
        intro p hp
        obtain ⟨h3, h4⟩ := mem_filter.mp hp
        obtain ⟨_, h5, h6⟩ := mem_filter.mp h3
        rw [mem_offDiag]
        exact ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, mem_filter.mpr ⟨mem_univ _, h6 ▸ h4⟩, h5⟩
      refine (card_le_card sub).trans ?_
      rw [offDiag_card]
      simp only [hA, adjD, Matrix.of_apply] at cP
      by_cases h3 : arc₁ Γ par σ v u <;> by_cases h4 : arc₁ Γ par σ u v
      · rw [ite_eq_left h3, ite_eq_left h4] at cP
        have : P.card = 2 := by exact_mod_cast (by linarith : (P.card : ℝ) = 2)
        rw [this, ite_eq_left ⟨h3, h4⟩]; norm_num
      · rw [ite_eq_left h3, ite_eq_right h4] at cP
        have : P.card = 1 := by exact_mod_cast (by linarith : (P.card : ℝ) = 1)
        rw [this]; simp
      · rw [ite_eq_right h3, ite_eq_left h4] at cP
        have : P.card = 1 := by exact_mod_cast (by linarith : (P.card : ℝ) = 1)
        rw [this]; simp
      · rw [ite_eq_right h3, ite_eq_right h4] at cP
        have : P.card = 0 := by exact_mod_cast (by linarith : (P.card : ℝ) = 0)
        rw [this]; simp
    have e2 : ∀ v, #{u | arc₁ Γ par σ v u ∧ arc₁ Γ par σ u v} ≤
        #{u | arc Γ par σ v u ∧ arc Γ par σ u v} + 2 := by
      intro v
      have : (univ.filter fun u => arc₁ Γ par σ v u ∧ arc₁ Γ par σ u v) ⊆
          (univ.filter fun u => arc Γ par σ v u ∧ arc Γ par σ u v) ∪ {σ v, σ⁻¹ v} := by
        intro u hu
        obtain ⟨_, ⟨h3, h4⟩, h5, h6⟩ := mem_filter.mp hu
        rw [mem_union]
        by_cases h7 : u ∈ conf σ v
        · right
          simp only [conf, mem_insert, mem_singleton] at h7 ⊢
          exact h7.resolve_left h4
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ⟨h3, h7⟩, h5, fun h8 => h7 (conf_symm σ u v h8)⟩)
      exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
    have e3 : #{x : V × V | arc Γ par σ x.1 x.2 ∧ arc Γ par σ x.2 x.1} =
        ∑ v, #{u | arc Γ par σ v u ∧ arc Γ par σ u v} := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type]
    have e4 : dbl s ≤ 2 * #{x : V × V | arc Γ par σ x.1 x.2 ∧ arc Γ par σ x.2 x.1} +
        4 * Fintype.card V := by
      calc dbl s ≤ ∑ v, 2 * (#{u | arc Γ par σ v u ∧ arc Γ par σ u v} + 2) :=
            sum_le_sum fun v _ => (e1 v).trans (Nat.mul_le_mul_left 2 (e2 v))
        _ = _ := by
            rw [e3, ← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul]; ring
    exact_mod_cast e4

/-- Permutations along arcs are perfect matchings of the bipartite graph. -/
theorem Theta_le_Z {d : ℕ} (A : V → V → Prop) [∀ v w, Decidable (A v w)] (s : Perm (V × Fin (d + 1)))
    (hs : ∀ v u, A v u → ∃ i, (s (v, i)).1 = u) (M : Finset V) {t : ℝ} (ht : 0 < t) :
    ((Theta A M).card : ℝ) * t ^ (2 * M.card) ≤ Z (Bg s M) t ∅ := by
  have pres : ∀ θ ∈ Theta A M, ∀ v, θ v ∈ M ↔ v ∈ M := by
    intro θ hθ v
    have h1 := mem_Theta.mp hθ
    by_cases hv : θ v = v
    · rw [hv]
    · refine iff_of_true ?_ (h1 v hv).1
      exact (h1 (θ v) fun e => hv (θ.injective e)).1
  -- the involution
  let f : Perm V → V × Bool → V × Bool := fun θ x => if x.1 ∈ M then
    (if x.2 then (θ⁻¹ x.1, false) else (θ x.1, true)) else x
  have ff : ∀ θ ∈ Theta A M, ∀ x, f θ (f θ x) = x := by
    rintro θ hθ ⟨v, b⟩
    have p1 := pres θ hθ v
    have p2 := pres θ hθ (θ⁻¹ v)
    rw [ap_inv] at p2
    by_cases hv : v ∈ M
    · cases b
      · simp [f, hv, p1.mpr hv]
      · simp only [f, hv, ite_true, p2.mp hv, Bool.false_eq_true, ite_false, ap_inv]
    · simp [f, hv]
  let τ : (θ : Perm V) → θ ∈ Theta A M → Perm (V × Bool) := fun θ hθ =>
    ⟨f θ, f θ, ff θ hθ, ff θ hθ⟩
  have τm : ∀ θ (hθ : θ ∈ Theta A M), τ θ hθ ∈ mats (Bg s M) ∅ := by
    intro θ hθ
    have h1 := mem_Theta.mp hθ
    refine mem_mats.mpr ⟨ff θ hθ, ?_, fun v hv => absurd hv (notMem_empty v)⟩
    rintro ⟨v, b⟩ hx
    change f θ (v, b) ≠ (v, b) at hx
    change (Bg s M).Adj (v, b) (f θ (v, b))
    have hv : v ∈ M := by
      by_contra hv
      exact hx (by simp [f, hv])
    have adj : ∀ v ∈ M, (Bg s M).Adj (v, false) (θ v, true) := by
      intro v hv
      refine ⟨rfl, hv, (pres θ hθ v).mpr hv, ?_⟩
      by_cases h2 : θ v = v
      · exact Or.inl h2.symm
      · exact Or.inr (hs v (θ v) (h1 v h2).2)
    cases b
    · simpa [f, hv] using adj v hv
    · have h3 := (pres θ hθ (θ⁻¹ v)).mp (by rwa [ap_inv])
      have h4 := adj (θ⁻¹ v) h3
      rw [ap_inv] at h4
      simpa [f, hv] using h4.symm
  have τw : ∀ θ (hθ : θ ∈ Theta A M), wt t (τ θ hθ) = t ^ (2 * M.card) := by
    intro θ hθ
    rw [wt]
    congr 1
    have : (τ θ hθ).supportFinset = M ×ˢ (univ : Finset Bool) := by
      ext ⟨v, b⟩
      rw [mem_supportFinset_iff, mem_product]
      change f θ (v, b) ≠ (v, b) ↔ _
      by_cases hv : v ∈ M <;> cases b <;> simp [f, hv]
    rw [this, card_product]; simp [mul_comm]
  have inj : Set.InjOn (fun θ => if hθ : θ ∈ Theta A M then τ θ hθ else 1) (Theta A M) := by
    intro θ hθ θ' hθ' e
    have hθ := mem_coe.mp hθ
    have hθ' := mem_coe.mp hθ'
    simp only [hθ, hθ', dite_true] at e
    ext v
    by_cases hv : v ∈ M
    · have h2 : f θ (v, false) = f θ' (v, false) := DFunLike.congr_fun e (v, false)
      simpa [f, hv] using h2
    · have h2 : θ v = v := by by_contra hne; exact hv (mem_Theta.mp hθ v hne).1
      have h3 : θ' v = v := by by_contra hne; exact hv (mem_Theta.mp hθ' v hne).1
      rw [h2, h3]
  rw [Z, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _θ ∈ Theta A M, t ^ (2 * M.card) =
        ∑ τ' ∈ (Theta A M).image fun θ => if hθ : θ ∈ Theta A M then τ θ hθ else 1, wt t τ' := by
        rw [sum_image inj]
        refine sum_congr rfl fun θ hθ => ?_
        rw [dite_eq_left hθ, τw θ hθ]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun τ' h => ?_) fun τ' _ _ => (wt_pos ht τ').le
        obtain ⟨θ, hθ, rfl⟩ := mem_image.mp h
        simp only [hθ, dite_true]; exact τm θ hθ

end
end CubeCount
