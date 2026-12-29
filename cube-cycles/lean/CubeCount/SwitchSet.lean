import CubeCount.Switch

/-! # Switching along a matching

`E₀` is the edge set of a cyclic permutation of the prism `V × Bool` and `M` a set of disjoint edges
of `V`, both copies of which are in `E₀`, such that `E₀` has no rungs at its vertices. `sw E₀ M`
replaces the two copies of every edge in `M` by the two rungs at its ends. `sw_exists`: this is again
a 2-factor. `sw_restore`: if it has at most `m + 1` cycles, undoing at most `m` of the switches gives
one cycle. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The copy of an edge in a layer. -/
def lay (b : Bool) (e : Sym2 V) : Sym2 (V × Bool) := e.map fun v => (v, b)

/-- The edge between the two copies of a vertex. -/
def rung (v : V) : Sym2 (V × Bool) := s((v, false), (v, true))

/-- The vertices of a set of edges. -/
def verts' (M : Finset (Sym2 V)) : Finset V := univ.filter fun v => ∃ e ∈ M, v ∈ e

/-- Switch along the edges in `M`. -/
def sw (E : Finset (Sym2 (V × Bool))) (M : Finset (Sym2 V)) : Finset (Sym2 (V × Bool)) :=
  (E \ (M.image (lay false) ∪ M.image (lay true))) ∪ (verts' M).image rung

omit [Fintype V] [DecidableEq V] in
theorem lay_mk (b : Bool) (u v : V) : lay b s(u, v) = s((u, b), (v, b)) := rfl

omit [Fintype V] [DecidableEq V] in
theorem lay_injective (b : Bool) : Function.Injective (lay (V := V) b) :=
  Sym2.map.injective fun _ _ h => (Prod.mk.inj h).1

omit [Fintype V] [DecidableEq V] in
theorem rung_injective : Function.Injective (rung (V := V)) := by
  intro u v h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (Prod.mk.inj h1).1
  · exact absurd (Prod.mk.inj h1).2 (by simp)

omit [Fintype V] [DecidableEq V] in
theorem lay_ne_rung (b : Bool) (e : Sym2 V) (v : V) : lay b e ≠ rung v := by
  induction e using Sym2.ind with
  | _ x y =>
  intro h
  rw [lay_mk, rung, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) (by simp)

omit [Fintype V] [DecidableEq V] in
theorem lay_ne_lay (e f : Sym2 V) : lay false e ≠ lay true f := by
  induction e using Sym2.ind with
  | _ x y =>
  induction f using Sym2.ind with
  | _ u v =>
  intro h
  rw [lay_mk, lay_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (Prod.mk.inj h1).2 (by simp)

theorem mem_verts' {M : Finset (Sym2 V)} {v : V} : v ∈ verts' M ↔ ∃ e ∈ M, v ∈ e := by
  simp [verts']

theorem rung_mem_sw {E : Finset (Sym2 (V × Bool))} {M : Finset (Sym2 V)} {v : V} :
    rung v ∈ sw E M ↔ rung v ∈ E ∨ v ∈ verts' M := by
  simp only [sw, mem_union, mem_sdiff, mem_image, rung_injective.eq_iff, exists_eq_right]
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h
  · rintro (h | h)
    · refine Or.inl ⟨h, ?_⟩
      rintro (⟨e, _, h1⟩ | ⟨e, _, h1⟩) <;> exact lay_ne_rung _ _ _ h1
    · exact Or.inr h

theorem lay_mem_sw {E : Finset (Sym2 (V × Bool))} {M : Finset (Sym2 V)} {b : Bool} {e : Sym2 V} :
    lay b e ∈ sw E M ↔ lay b e ∈ E ∧ e ∉ M := by
  simp only [sw, mem_union, mem_sdiff, mem_image, not_or]
  constructor
  · rintro (h | ⟨v, _, h⟩)
    · refine ⟨h.1, fun he => ?_⟩
      cases b
      · exact h.2.1 ⟨e, he, rfl⟩
      · exact h.2.2 ⟨e, he, rfl⟩
    · exact absurd h.symm (lay_ne_rung _ _ _)
  · rintro ⟨h1, h2⟩
    refine Or.inl ⟨h1, ?_, ?_⟩
    · rintro ⟨f, hf, h⟩
      cases b
      · exact h2 (lay_injective _ h ▸ hf)
      · exact lay_ne_lay _ _ h
    · rintro ⟨f, hf, h⟩
      cases b
      · exact lay_ne_lay _ _ h.symm
      · exact h2 (lay_injective _ h ▸ hf)

theorem mem_sw_of_mem {E : Finset (Sym2 (V × Bool))} {M : Finset (Sym2 V)} {z : Sym2 (V × Bool)}
    (h : z ∈ E) : z ∈ sw E M ∨ ∃ e ∈ M, ∃ b, z = lay b e := by
  by_cases h1 : z ∈ M.image (lay false) ∪ M.image (lay true)
  · refine Or.inr ?_
    rcases mem_union.mp h1 with h1 | h1 <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h1
    · exact ⟨e, he, _, rfl⟩
    · exact ⟨e, he, _, rfl⟩
  · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨h, h1⟩))

theorem sw_empty (E : Finset (Sym2 (V × Bool))) : sw E ∅ = E := by simp [sw, verts']

/-- `M` can be used for switches. -/
structure Usable (E : Finset (Sym2 (V × Bool))) (M : Finset (Sym2 V)) : Prop where
  loop : ∀ e ∈ M, ¬e.IsDiag
  disj : ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f
  lays : ∀ e ∈ M, ∀ b, lay b e ∈ E
  rungs : ∀ e ∈ M, ∀ v ∈ e, rung v ∉ E
  cross : ∀ e ∈ M, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → s((u, false), (v, true)) ∉ E

theorem Usable.mono {E : Finset (Sym2 (V × Bool))} {M N : Finset (Sym2 V)} (h : Usable E M)
    (hN : N ⊆ M) : Usable E N :=
  ⟨fun e he => h.loop e (hN he), fun e he f hf => h.disj e (hN he) f (hN hf),
    fun e he => h.lays e (hN he), fun e he => h.rungs e (hN he), fun e he => h.cross e (hN he)⟩

theorem cross_mem_sw {E : Finset (Sym2 (V × Bool))} {M : Finset (Sym2 V)} {u v : V} (huv : u ≠ v)
    (h : s((u, false), (v, true)) ∈ sw E M) : s((u, false), (v, true)) ∈ E := by
  rcases mem_union.mp h with h | h
  · exact (mem_sdiff.mp h).1
  · obtain ⟨x, _, hx⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) huv
    · exact absurd (Prod.mk.inj h1).2 (by simp)

/-- One more switch. -/
theorem sw_insert {E : Finset (Sym2 (V × Bool))} {M : Finset (Sym2 V)} {x y : V} :
    sw E (insert s(x, y) M) =
      (sw E M \ {lay false s(x, y), lay true s(x, y)}) ∪ {rung x, rung y} := by
  have hv : verts' (insert s(x, y) M) = {x, y} ∪ verts' M := by
    ext v
    simp only [mem_verts', mem_insert, mem_union, mem_singleton, exists_eq_or_imp, Sym2.mem_iff]
  have h1 : ∀ v ∈ verts' M, ∀ b, rung v ≠ lay b s(x, y) := fun v _ b => (lay_ne_rung _ _ _).symm
  ext z
  simp only [sw, hv, image_insert, image_union, image_singleton, mem_union, mem_sdiff, mem_insert,
    mem_singleton]
  have h2 : z ∈ (verts' M).image rung → ¬(z = lay false s(x, y) ∨ z = lay true s(x, y)) := by
    intro hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    exact not_or.mpr ⟨h1 v hv _, h1 v hv _⟩
  tauto

theorem sw_erase {E : Finset (Sym2 (V × Bool))} {M : Finset (Sym2 V)} {x y : V}
    (h : Usable E M) (he : s(x, y) ∈ M) :
    sw E (M.erase s(x, y)) =
      (sw E M \ {rung x, rung y}) ∪ {lay false s(x, y), lay true s(x, y)} := by
  have h0 := sw_insert (E := E) (M := M.erase s(x, y)) (x := x) (y := y)
  rw [insert_erase he] at h0
  have r1 : ∀ v ∈ s(x, y), rung v ∉ sw E (M.erase s(x, y)) := by
    intro v hv h1
    rcases rung_mem_sw.mp h1 with h1 | h1
    · exact h.rungs _ he v hv h1
    · obtain ⟨f, hf, h2⟩ := mem_verts'.mp h1
      exact (mem_erase.mp hf).1 (h.disj _ (mem_erase.mp hf).2 _ he v h2 hv)
  have r2 : ∀ b, lay b s(x, y) ∈ sw E (M.erase s(x, y)) := fun b =>
    lay_mem_sw.mpr ⟨h.lays _ he b, notMem_erase _ _⟩
  have r3 := fun v => lay_ne_rung false s(x, y) v
  have r4 := fun v => lay_ne_rung true s(x, y) v
  have rx := r1 x (Sym2.mem_mk_left x y)
  have ry := r1 y (Sym2.mem_mk_right x y)
  rw [h0]
  ext z
  simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases h1 : z = lay false s(x, y) ∨ z = lay true s(x, y)
    · exact Or.inr h1
    · refine Or.inl ⟨Or.inl ⟨hz, h1⟩, ?_⟩
      rintro (rfl | rfl)
      · exact rx hz
      · exact ry hz
  · rintro (⟨h1 | h1, h2⟩ | rfl | rfl)
    · exact h1.1
    · exact absurd h1 h2
    · exact r2 false
    · exact r2 true

theorem sw_sw {E : Finset (Sym2 (V × Bool))} {M U : Finset (Sym2 V)} (hU : U ⊆ M) :
    sw (sw E (M \ U)) U = sw E M := by
  have hv : verts' M = verts' (M \ U) ∪ verts' U := by
    ext v
    simp only [mem_verts', mem_union, mem_sdiff]
    constructor
    · rintro ⟨e, he, hv⟩
      by_cases h : e ∈ U
      · exact Or.inr ⟨e, h, hv⟩
      · exact Or.inl ⟨e, ⟨he, h⟩, hv⟩
    · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
      · exact ⟨e, he.1, hv⟩
      · exact ⟨e, hU he, hv⟩
  ext z
  induction z using Sym2.ind with
  | _ w w' =>
  rw [sw, sw, sw, hv, image_union]
  have hM : ∀ b, M.image (lay b) = (M \ U).image (lay b) ∪ U.image (lay b) := fun b => by
    rw [← image_union, sdiff_union_of_subset hU]
  rw [hM, hM]
  have hr : ∀ N : Finset (Sym2 V), ∀ z ∈ (verts' N).image rung,
      z ∉ U.image (lay false) ∧ z ∉ U.image (lay true) := by
    intro N z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    constructor <;> intro h <;> obtain ⟨e, _, h1⟩ := mem_image.mp h <;>
      exact lay_ne_rung _ _ _ h1
  have := hr (M \ U) s(w, w')
  simp only [mem_union, mem_sdiff]
  tauto

/-- **Switching along a matching gives a 2-factor.** -/
theorem sw_exists {τ₀ : Perm (V × Bool)} (h₀ : Good τ₀) {M : Finset (Sym2 V)}
    (h : Usable (edges τ₀) M) : ∃ τ : Perm (V × Bool), Good τ ∧ edges τ = sw (edges τ₀) M := by
  induction M using Finset.induction_on with
  | empty => exact ⟨τ₀, h₀, (sw_empty _).symm⟩
  | insert e M he ih =>
    obtain ⟨τ, g, hτ⟩ := ih (h.mono (subset_insert _ _))
    induction e using Sym2.ind with
    | _ x y =>
    have hm := mem_insert_self s(x, y) M
    have hxy : x ≠ y := fun e => h.loop _ hm (Sym2.mk_isDiag_iff.mpr e)
    have nr : ∀ v ∈ s(x, y), rung v ∉ edges τ := by
      intro v hv h1
      rw [hτ] at h1
      rcases rung_mem_sw.mp h1 with h1 | h1
      · exact h.rungs _ hm v hv h1
      · obtain ⟨f, hf, h2⟩ := mem_verts'.mp h1
        exact he (h.disj _ (mem_insert_of_mem hf) _ hm v h2 hv ▸ hf)
    have hl : ∀ b, lay b s(x, y) ∈ edges τ := fun b => by
      rw [hτ]; exact lay_mem_sw.mpr ⟨h.lays _ hm b, he⟩
    have hc : ∀ u ∈ s(x, y), ∀ v ∈ s(x, y), u ≠ v → s((u, false), (v, true)) ∉ edges τ := by
      intro u hu v hv huv h1
      rw [hτ] at h1
      exact h.cross _ hm u hu v hv huv (cross_mem_sw huv h1)
    have mx := Sym2.mem_mk_left x y
    have my := Sym2.mem_mk_right x y
    obtain ⟨ρ, r1, r2⟩ := switch g (a := (x, false)) (b := (y, false)) (c := (x, true))
      (d := (y, true)) (hl false) (hl true) (by simp) (by simp) (by simp) (by simp)
      (nr x mx) (nr y my) (hc x mx y my hxy) (hc y my x mx hxy.symm)
    refine ⟨ρ, r1, ?_⟩
    rw [r2, sw_insert, hτ]
    rfl

/-- **Restoring connectivity.** -/
theorem sw_restore {τ₀ : Perm (V × Bool)} (h1 : ∀ w w', τ₀.SameCycle w w') :
    ∀ (m : ℕ) {M : Finset (Sym2 V)} {τ : Perm (V × Bool)} {X : Finset (V × Bool)},
      Usable (edges τ₀) M → Good τ → edges τ = sw (edges τ₀) M → X.card ≤ m + 1 →
      (∀ w, ∃ x ∈ X, τ.SameCycle w x) → ∃ U ⊆ M, U.card ≤ m ∧ ∃ ρ : Perm (V × Bool), Good ρ ∧
        edges ρ = sw (edges τ₀) (M \ U) ∧ ∀ w w', ρ.SameCycle w w' := by
  intro m
  induction m with
  | zero =>
    intro M τ X hM g hτ hX hm
    refine ⟨∅, empty_subset _, le_rfl, τ, g, by rw [hτ, sdiff_empty], fun w w' => ?_⟩
    obtain ⟨x, hx, h2⟩ := hm w
    obtain ⟨x', hx', h3⟩ := hm w'
    rw [card_le_one.mp hX x hx x' hx'] at h2
    exact h2.trans h3.symm
  | succ m ih =>
    intro M τ X hM g hτ hX hm
    by_cases all : ∀ x y, s(x, y) ∈ M → τ.SameCycle (x, false) (y, false)
    · -- then everything is in one cycle
      refine ⟨∅, empty_subset _, Nat.zero_le _, τ, g, by rw [hτ, sdiff_empty], fun w w' => ?_⟩
      refine sameCycle_of_step (fun w => ?_) (h1 w w')
      rcases mem_sw_of_mem (M := M) (mem_edges.mpr (Or.inl rfl) : s(w, τ₀ w) ∈ edges τ₀) with
        h2 | ⟨e, he, b, h2⟩
      · rw [← hτ] at h2; exact sameCycle_of_edge h2
      · induction e using Sym2.ind with
        | _ x y =>
        have r : ∀ v ∈ s(x, y), ∀ b, τ.SameCycle (v, false) (v, b) := by
          intro v hv b
          cases b
          · exact SameCycle.refl _ _
          · refine sameCycle_of_edge ?_
            rw [hτ]
            exact rung_mem_sw.mpr (Or.inr (mem_verts'.mpr ⟨_, he, hv⟩))
        have r' : τ.SameCycle (x, b) (y, b) :=
          (r x (Sym2.mem_mk_left x y) b).symm.trans ((all x y he).trans
            (r y (Sym2.mem_mk_right x y) b))
        rw [lay_mk, Sym2.eq_iff] at h2
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h4, h3]; exact r'
        · rw [h4, h3]; exact r'.symm
    · push Not at all
      obtain ⟨x, y, he, hn⟩ := all
      have r : ∀ v ∈ s(x, y), rung v ∈ edges τ := by
        intro v hv
        rw [hτ]
        exact rung_mem_sw.mpr (Or.inr (mem_verts'.mpr ⟨_, he, hv⟩))
      obtain ⟨ρ, g', e', s1, s2⟩ := switch_merge g (r x (Sym2.mem_mk_left x y))
        (r y (Sym2.mem_mk_right x y)) hn
      have e'' : edges ρ = sw (edges τ₀) (M.erase s(x, y)) := by
        rw [e', sw_erase hM he, hτ]; rfl
      obtain ⟨x₁, hx₁, a1⟩ := hm (x, false)
      obtain ⟨y₁, hy₁, a2⟩ := hm (y, false)
      have hne : x₁ ≠ y₁ := fun e => hn (a1.trans (e ▸ a2.symm))
      obtain ⟨U, hU, cU, ρ', g₂, e₂, s₂⟩ := ih (hM.mono (erase_subset _ _)) g' e''
        (X := X.erase y₁) (by rw [card_erase_of_mem hy₁]; omega) fun w => by
          obtain ⟨z, hz, h3⟩ := hm w
          by_cases h4 : z = y₁
          · refine ⟨x₁, mem_erase.mpr ⟨hne, hx₁⟩, ?_⟩
            rw [h4] at h3
            exact (s1 _ _ (h3.trans a2.symm)).trans (s2.symm.trans (s1 _ _ a1))
          · exact ⟨z, mem_erase.mpr ⟨h4, hz⟩, s1 _ _ h3⟩
      have hU' : s(x, y) ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
      refine ⟨insert s(x, y) U, insert_subset he (hU.trans (erase_subset _ _)), ?_, ρ', g₂, ?_, s₂⟩
      · rw [card_insert_of_notMem hU']; omega
      · rw [e₂]
        congr 1
        ext z
        simp only [mem_sdiff, mem_erase, mem_insert, not_or]
        tauto

end
end CubeCount
