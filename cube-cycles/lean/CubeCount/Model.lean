import CubeCount.Closed
import CubeCount.Cavity

/-! # The bipartite graph of a digraph on a set, and its unmatched vertices in the unfolding

`Bg σ M` has two vertices `(v, false)`, `(v, true)` for every `v`, and for `v`, `w` in `M` an edge from
`(v, false)` to `(w, true)` if `v = w` or there is an arc from `v` to `w`. `tv` is the recursion for the
probability of being unmatched, computed in a subtree. `tv_close`: without coincidences it is close to
the true value. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The ports of one side: arcs out of the vertex, or into it. -/
def mk (b : Bool) (i : Fin (d + 1)) : Port d := match b with
  | false => .inl i
  | true => .inr i

theorem mk_injective (b : Bool) : Function.Injective (mk (d := d) b) := by
  intro i j h; cases b <;> simpa [mk] using h

omit [DecidableEq V] in
theorem io_side (σ : Perm (V × Fin (d + 1))) (v : V) (b : Bool) (i : Fin (d + 1)) :
    ∃ j, io σ (v, mk b i) = ((io σ (v, mk b i)).1, mk (!b) j) := by
  cases b
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The bipartite graph. -/
def Bg (σ : Perm (V × Fin (d + 1))) (M : Finset V) : SimpleGraph (V × Bool) where
  Adj x y := y.2 = !x.2 ∧ x.1 ∈ M ∧ y.1 ∈ M ∧ (x.1 = y.1 ∨ ∃ i, (io σ (x.1, mk x.2 i)).1 = y.1)
  symm := ⟨by
    rintro ⟨v, b⟩ ⟨w, b'⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    subst h1
    refine ⟨by simp, h3, h2, ?_⟩
    rcases h4 with rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨j, hj⟩ := io_side σ v b i
      exact Or.inr ⟨j, by rw [← hj, io_io]⟩⟩
  loopless := ⟨by rintro ⟨v, b⟩ ⟨h, _⟩; simp at h⟩

instance (σ : Perm (V × Fin (d + 1))) (M : Finset V) : DecidableRel (Bg σ M).Adj := fun x y =>
  inferInstanceAs (Decidable (y.2 = !x.2 ∧ x.1 ∈ M ∧ y.1 ∈ M ∧
    (x.1 = y.1 ∨ ∃ i, (io σ (x.1, mk x.2 i)).1 = y.1)))

/-- The ports with the other end in `M`. -/
def Pt (σ : Perm (V × Fin (d + 1))) (M : Finset V) (v : V) : Finset (Port d) :=
  univ.filter fun c => (io σ (v, c)).1 ∈ M

/-- The vertices of small degree. -/
def lowS (σ : Perm (V × Fin (d + 1))) (a : ℕ) (M : Finset V) : Finset V :=
  M.filter fun v => (Pt σ M v).card ≤ a

/-! ## Values in the tree -/

/-- Small degree, seen from the parent. -/
def low' (a : ℕ) : ∀ r : ℕ, T d r → Prop
  | 0, _ => True
  | r + 1, s => #{c : Port d | (s c).isSome} + 1 ≤ a

instance (a : ℕ) : ∀ (r : ℕ) (s : T d r), Decidable (low' a r s)
  | 0, _ => inferInstanceAs (Decidable True)
  | r + 1, s => inferInstanceAs (Decidable (#{c : Port d | (s c).isSome} + 1 ≤ a))

/-- Sum over the children of one side. -/
noncomputable def bs {r : ℕ} (a : ℕ) (f : T d r → ℝ) (b : Bool) (s : T d (r + 1)) : ℝ :=
  ∑ i : Fin (d + 1), match s (mk b i) with
    | none => 0
    | some s' => if low' a r s' then f s' else 0

/-- The probability that the copy `b` of the first vertex is unmatched. -/
noncomputable def tv (τ : ℝ) (a : ℕ) : ∀ r : ℕ, Bool → T d r → ℝ
  | 0, _, _ => 1
  | r + 1, b, s => (1 + τ * ((1 + τ * bs a (tv τ a r b) (!b) s)⁻¹ + bs a (tv τ a r (!b)) b s))⁻¹

theorem bs_nonneg {r : ℕ} (a : ℕ) {f : T d r → ℝ} (hf : ∀ s, 0 ≤ f s) (b : Bool) (s : T d (r + 1)) :
    0 ≤ bs a f b s := sum_nonneg fun i _ => by
  split
  · exact le_rfl
  · split_ifs
    · exact hf _
    · exact le_rfl

theorem tv_mem {τ : ℝ} (hτ : 0 < τ) (a : ℕ) : ∀ (r : ℕ) (b : Bool) (s : T d r),
    0 < tv τ a r b s ∧ tv τ a r b s ≤ 1
  | 0, _, _ => ⟨one_pos, le_rfl⟩
  | r + 1, b, s => by
    have h1 := bs_nonneg a (fun s => (tv_mem hτ a r (!b) s).1.le) b s
    have h2 := bs_nonneg a (fun s => (tv_mem hτ a r b s).1.le) (!b) s
    have h3 : 0 < (1 + τ * bs a (tv τ a r b) (!b) s)⁻¹ := by positivity
    rw [tv]
    refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
    have : 0 ≤ τ * ((1 + τ * bs a (tv τ a r b) (!b) s)⁻¹ + bs a (tv τ a r (!b)) b s) := by positivity
    linarith

/-! ## Steps -/

omit [DecidableEq V] in
theorem vx_nx (σ : Perm (V × Fin (d + 1))) {X : St V d} (hX : Real' X) (c : Port d) :
    vx (nx σ X c) = (io σ (vx X, rp X c)).1 := by rw [nx_rp σ hX, vx_nx_root]

theorem rp_side (X : St V d) (b : Bool) (i : Fin (d + 1)) : ∃ j, rp X (mk b i) = mk b j := by
  obtain ⟨k, v, v', j⟩ := X
  cases b <;> cases k <;> exact ⟨_, rfl⟩

theorem rp_surj_side (X : St V d) (b : Bool) (j : Fin (d + 1)) : ∃ i, rp X (mk b i) = mk b j := by
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp (rp_injective X)) (mk b j)
  obtain ⟨k, v, v', l⟩ := X
  cases c with
  | inl i =>
    cases b
    · exact ⟨i, hc⟩
    · cases k <;> simp [rp, mk] at hc
  | inr i =>
    cases b
    · cases k <;> simp [rp, mk] at hc
    · exact ⟨i, hc⟩

omit [DecidableEq V] in
/-- The unused port leads back. -/
theorem dummy_back (σ : Perm (V × Fin (d + 1))) {X : St V d} (hX : Real' X) (b b' : Bool)
    (i i' : Fin (d + 1)) : dummy (nx σ X (mk b i)).1 (mk b' i') ↔ b' = (!b) ∧ i' = Fin.last d := by
  obtain ⟨k, v, v', j⟩ := X
  rcases hX with h | h | h <;> simp only at h <;> subst h <;> cases b <;> cases b' <;>
    simp [nx, mk, dummy]

omit [DecidableEq V] in
theorem back_vx (σ : Perm (V × Fin (d + 1))) {X : St V d} (hX : Real' X) (b : Bool)
    (i : Fin (d + 1)) : vx (nx σ (nx σ X (mk b i)) (mk (!b) (Fin.last d))) = vx X := by
  have e : ∀ s : V × Fin (d + 1), (σ⁻¹ ((σ s).1, (σ s).2)).1 = s.1 := fun s => by
    rw [Prod.mk.eta, inv_ap]
  have e' : ∀ s : V × Fin (d + 1), (σ ((σ⁻¹ s).1, (σ⁻¹ s).2)).1 = s.1 := fun s => by
    rw [Prod.mk.eta, ap_inv]
  obtain ⟨k, v, v', j⟩ := X
  rcases hX with h | h | h <;> simp only at h <;> subst h <;> cases b <;>
    simp only [nx, mk, vx, Bool.not_false, Bool.not_true, swap_apply_left, e, e']

/-- The children of a vertex. -/
theorem U_succ (σ : Perm (V × Fin (d + 1))) (M : Finset V) (r : ℕ) (X : St V d) (c : Port d) :
    U σ M (r + 1) X c =
      if ¬dummy X.1 c ∧ vx (nx σ X c) ∈ M then some (U σ M r (nx σ X c)) else none := rfl

theorem isSome_U (σ : Perm (V × Fin (d + 1))) (M : Finset V) (r : ℕ) (X : St V d) (c : Port d) :
    (U σ M (r + 1) X c).isSome ↔ ¬dummy X.1 c ∧ vx (nx σ X c) ∈ M := by
  rw [U_succ]; split_ifs with h <;> simp [h]

theorem card_Pt (σ : Perm (V × Fin (d + 1))) (M : Finset V) {X : St V d} (hX : Real' X) :
    (Pt σ M (vx X)).card = #{c : Port d | vx (nx σ X c) ∈ M} := by
  symm
  refine card_bij (fun c _ => rp X c) ?_ (fun c _ c' _ h => rp_injective X h) ?_
  · intro c hc
    have := (mem_filter.mp hc).2
    rw [vx_nx σ hX] at this
    exact mem_filter.mpr ⟨mem_univ _, this⟩
  · intro c hc
    obtain ⟨c', rfl⟩ := (Finite.injective_iff_surjective.mp (rp_injective X)) c
    exact ⟨c', mem_filter.mpr ⟨mem_univ _, by rw [vx_nx σ hX]; exact (mem_filter.mp hc).2⟩, rfl⟩

theorem card_Pt_child (σ : Perm (V × Fin (d + 1))) (M : Finset V) (r : ℕ) {X : St V d}
    (hX : Real' X) (hv : vx X ∈ M) (b : Bool) (i : Fin (d + 1)) :
    (Pt σ M (vx (nx σ X (mk b i)))).card =
      #{c : Port d | (U σ M (r + 1) (nx σ X (mk b i)) c).isSome} + 1 := by
  rw [card_Pt σ M (nx_real σ X _)]
  have h1 : (univ.filter fun c : Port d => vx (nx σ (nx σ X (mk b i)) c) ∈ M) =
      insert (mk (!b) (Fin.last d))
        (univ.filter fun c : Port d => (U σ M (r + 1) (nx σ X (mk b i)) c).isSome = true) := by
    ext c
    rw [mem_insert, mem_filter, mem_filter, isSome_U]
    obtain ⟨b', i', rfl⟩ : ∃ b' i', c = mk b' i' := by
      cases c with
      | inl i' => exact ⟨false, i', rfl⟩
      | inr i' => exact ⟨true, i', rfl⟩
    rw [dummy_back σ hX]
    constructor
    · rintro ⟨_, h⟩
      by_cases h2 : b' = (!b) ∧ i' = Fin.last d
      · left; rw [h2.1, h2.2]
      · exact Or.inr ⟨mem_univ _, h2, h⟩
    · rintro (h | ⟨_, _, h⟩)
      · rw [h, back_vx σ hX]; exact ⟨mem_univ _, hv⟩
      · exact ⟨mem_univ _, h⟩
  rw [h1, card_insert_of_notMem]
  rw [mem_filter, isSome_U, dummy_back σ hX]
  simp

theorem low_iff (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a r : ℕ) {X : St V d}
    (hX : Real' X) (hv : vx X ∈ M) (b : Bool) (i : Fin (d + 1)) (h : vx (nx σ X (mk b i)) ∈ M) :
    vx (nx σ X (mk b i)) ∈ lowS σ a M ↔ low' a (r + 1) (U σ M (r + 1) (nx σ X (mk b i))) := by
  rw [lowS, mem_filter, card_Pt_child σ M r hX hv, low']
  exact and_iff_right h

end
end CubeCount
