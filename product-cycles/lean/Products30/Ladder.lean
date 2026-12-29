import Products30.Bp

/-!
# Ladders over an edge

`σ` is a permutation of `Z`, and `u v`, `u w` are edges of a graph `R`. On `Z × R` we join, for every
cycle `O` of `σ`, all points over `O` to one cycle that runs along the edge from `(z, u)` to `(z, v)`
for every `z ∈ O` except possibly one chosen point.
-/

namespace ProductCycles
open Finset Equiv Equiv.Perm SimpleGraph

/-- Positions on the cycles of a permutation, counted from chosen base points. -/
theorem exists_index {Z : Type*} [Finite Z] (σ : Perm Z) (base : Z → Z)
    (h1 : ∀ z, σ.SameCycle z (base z)) (h2 : ∀ z z', σ.SameCycle z z' → base z = base z') :
    ∃ idx : Z → ℕ, (∀ z, idx (σ z) = idx z + 1 ∨ idx (σ z) = 0) ∧ ∀ z, idx z = 0 → z = base z := by
  classical
  have ex : ∀ z, ∃ k : ℕ, (σ ^ k) (base z) = z := fun z => by
    obtain ⟨k, _, h⟩ := (h1 z).symm.exists_pow_eq'
    exact ⟨k, h⟩
  refine ⟨fun z => Nat.find (ex z), fun z => ?_, fun z hz => ?_⟩ <;> beta_reduce at *
  · have hb : base (σ z) = base z := (h2 _ _ (sameCycle_apply_self σ z)).symm
    by_cases h0 : Nat.find (ex (σ z)) = 0
    · exact Or.inr h0
    · left
      have s1 := Nat.find_spec (ex z)
      have s2 := Nat.find_spec (ex (σ z))
      refine le_antisymm (Nat.find_min' _ ?_) ?_
      · rw [hb, pow_succ', mul_apply, s1]
      · have : (σ ^ (Nat.find (ex (σ z)) - 1)) (base z) = z := by
          apply σ.injective
          rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ← hb, s2]
        have := Nat.find_min' (ex z) this
        omega
  · have s1 := Nat.find_spec (ex z)
    rw [hz] at s1
    exact s1.symm

section
variable {Z R : Type*} [DecidableEq R] (σ : Perm Z) (M : Z → Prop) [DecidablePred M] (u v w : R)

/-- Over `v` the cycles run forward, over `u` backward and over `w` forward. At `z ∈ M` they change
from `v` to `u` and, in front of `σ z`, back from `u` to `v`. In front of `z ∈ M` the copies over
`u` and `w` are spliced. -/
def ladderFun (x : Z × R) : Z × R :=
  if x.2 = v then if M x.1 then (x.1, u) else (σ x.1, v)
  else if x.2 = u then
    if M x.1 then (x.1, w) else if M (σ.symm x.1) then (x.1, v) else (σ.symm x.1, u)
  else if x.2 = w then if M (σ x.1) then (x.1, u) else (σ x.1, w)
  else (σ x.1, x.2)

def ladderInv (x : Z × R) : Z × R :=
  if x.2 = v then if M (σ.symm x.1) then (x.1, u) else (σ.symm x.1, v)
  else if x.2 = u then
    if M x.1 then (x.1, v) else if M (σ x.1) then (x.1, w) else (σ x.1, u)
  else if x.2 = w then if M x.1 then (x.1, u) else (σ.symm x.1, w)
  else (σ.symm x.1, x.2)

variable {σ M u v w}

theorem ladder_left (hM : ∀ z, M z → ¬ M (σ z)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (x : Z × R) : ladderInv σ M u v w (ladderFun σ M u v w x) = x := by
  obtain ⟨z, r⟩ := x
  have hM' : M z → ¬ M (σ.symm z) := fun h h' => hM _ h' (by rwa [apply_symm_apply])
  by_cases h1 : r = v
  · subst h1
    by_cases h : M z <;> simp [ladderFun, ladderInv, h, huv, symm_apply_apply]
  by_cases h2 : r = u
  · subst h2
    by_cases h : M z
    · simp [ladderFun, ladderInv, h, huv, huw.symm, hvw.symm]
    · by_cases h' : M (σ.symm z) <;> simp [ladderFun, ladderInv, h, h', huv, apply_symm_apply]
  by_cases h3 : r = w
  · subst h3
    by_cases h : M (σ z)
    · have : ¬ M z := fun h' => hM z h' h
      simp [ladderFun, ladderInv, h, this, huv, huw.symm, hvw.symm]
    · simp [ladderFun, ladderInv, h, huw.symm, hvw.symm, symm_apply_apply]
  · simp [ladderFun, ladderInv, h1, h2, h3, symm_apply_apply]

theorem ladder_right (hM : ∀ z, M z → ¬ M (σ z)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (x : Z × R) : ladderFun σ M u v w (ladderInv σ M u v w x) = x := by
  obtain ⟨z, r⟩ := x
  have hM' : M (σ.symm z) → ¬ M z := fun h h' => hM _ h (by rwa [apply_symm_apply])
  by_cases h1 : r = v
  · subst h1
    by_cases h : M (σ.symm z)
    · simp [ladderFun, ladderInv, h, hM' h, huv]
    · simp [ladderFun, ladderInv, h, apply_symm_apply]
  by_cases h2 : r = u
  · subst h2
    by_cases h : M z
    · simp [ladderFun, ladderInv, h, huv]
    · by_cases h' : M (σ z)
      · simp [ladderFun, ladderInv, h, h', huv, huw.symm, hvw.symm]
      · simp [ladderFun, ladderInv, h, h', huv, symm_apply_apply]
  by_cases h3 : r = w
  · subst h3
    by_cases h : M z
    · simp [ladderFun, ladderInv, h, huv, huw.symm, hvw.symm]
    · simp [ladderFun, ladderInv, h, huw.symm, hvw.symm, apply_symm_apply]
  · simp [ladderFun, ladderInv, h1, h2, h3, apply_symm_apply]

/-- The ladder permutation. -/
def ladder (hM : ∀ z, M z → ¬ M (σ z)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : Perm (Z × R) :=
  ⟨ladderFun σ M u v w, ladderInv σ M u v w, ladder_left hM huv huw hvw, ladder_right hM huv huw hvw⟩

variable (hM : ∀ z, M z → ¬ M (σ z)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
include hM huv huw hvw

theorem ladder_v (z : Z) : ladder hM huv huw hvw (z, v) = if M z then (z, u) else (σ z, v) := by
  simp [ladder, ladderFun]

theorem ladder_u (z : Z) : ladder hM huv huw hvw (z, u) =
    if M z then (z, w) else if M (σ.symm z) then (z, v) else (σ.symm z, u) := by
  simp [ladder, ladderFun, huv]

theorem ladder_w (z : Z) : ladder hM huv huw hvw (z, w) =
    if M (σ z) then (z, u) else (σ z, w) := by
  simp [ladder, ladderFun, huw.symm, hvw.symm]

theorem ladder_other (z : Z) {r : R} (h1 : r ≠ u) (h2 : r ≠ v) (h3 : r ≠ w) :
    ladder hM huv huw hvw (z, r) = (σ z, r) := by
  simp [ladder, ladderFun, h1, h2, h3]

theorem ladder_adj {Γ : SimpleGraph Z} {G : SimpleGraph R} (hσ : ∀ z, Γ.Adj z (σ z))
    (h1 : G.Adj u v) (h2 : G.Adj u w) (x : Z × R) :
    (Γ □ G).Adj x (ladder hM huv huw hvw x) := by
  obtain ⟨z, r⟩ := x
  have hσ' : Γ.Adj z (σ.symm z) := by have := hσ (σ.symm z); rw [apply_symm_apply] at this; exact this.symm
  by_cases e1 : r = v
  · subst e1; rw [ladder_v]; split_ifs
    · exact boxProd_adj_right.2 h1.symm
    · exact boxProd_adj_left.2 (hσ z)
  by_cases e2 : r = u
  · subst e2; rw [ladder_u]; split_ifs
    · exact boxProd_adj_right.2 h2
    · exact boxProd_adj_right.2 h1
    · exact boxProd_adj_left.2 hσ'
  by_cases e3 : r = w
  · subst e3; rw [ladder_w]; split_ifs
    · exact boxProd_adj_right.2 h2.symm
    · exact boxProd_adj_left.2 (hσ z)
  · rw [ladder_other _ _ _ _ _ e2 e1 e3]; exact boxProd_adj_left.2 (hσ z)

/-- The rungs. -/
theorem ladder_rung {z : Z} (h : M z ∨ M (σ.symm z)) :
    Link (ladder hM huv huw hvw) (z, u) (z, v) := by
  rcases h with h | h
  · right; rw [ladder_v, ite_eq_left h]
  · left
    have : ¬ M z := fun h' => hM _ h (by rwa [apply_symm_apply])
    rw [ladder_u, ite_eq_right this, ite_eq_left h]

theorem ladder_const {Q : Type*} {f : Z → Q} (hf : ∀ z, f (σ z) = f z) (x : Z × R) :
    f (ladder hM huv huw hvw x).1 = f x.1 := by
  obtain ⟨z, r⟩ := x
  have hf' : f (σ.symm z) = f z := by rw [← hf (σ.symm z), apply_symm_apply]
  by_cases e1 : r = v
  · subst e1; rw [ladder_v]; split_ifs <;> simp [hf]
  by_cases e2 : r = u
  · subst e2; rw [ladder_u]; split_ifs <;> simp [hf']
  by_cases e3 : r = w
  · subst e3; rw [ladder_w]; split_ifs <;> simp [hf]
  · rw [ladder_other _ _ _ _ _ e2 e1 e3]; simp [hf]

/-- Over `{u, v, w}` every cycle of `σ` gives a single cycle, if no three consecutive points avoid
`M`. -/
theorem ladder_connected [Finite Z] [Finite R]
    (h3 : ∀ z, M z ∨ M (σ z) ∨ M (σ (σ z))) {z z' : Z} (hz : σ.SameCycle z z') :
    (∀ r r', r = u ∨ r = v ∨ r = w → r' = u ∨ r' = v ∨ r' = w →
      (ladder hM huv huw hvw).SameCycle (z, r) (z', r')) ∧
    ∀ r, r ≠ u → r ≠ v → r ≠ w → (ladder hM huv huw hvw).SameCycle (z, r) (z', r) := by
  set ρ := ladder hM huv huw hvw with hρ
  have st : ∀ x y, ρ x = y → ρ.SameCycle x y := fun x y h => h ▸ sameCycle_apply_self ρ x
  -- the two ends of a rung
  have uv1 : ∀ z, M z → ρ.SameCycle (z, u) (z, v) := fun z h =>
    (ladder_rung hM huv huw hvw (Or.inl h)).sameCycle
  have uv2 : ∀ z, M z → ρ.SameCycle (σ z, u) (σ z, v) := fun z h =>
    (ladder_rung hM huv huw hvw (Or.inr (by rwa [symm_apply_apply]))).sameCycle
  have v1 : ∀ z, ¬ M z → ρ.SameCycle (z, v) (σ z, v) := fun z h =>
    st _ _ (by rw [hρ, ladder_v, ite_eq_right h])
  have u1 : ∀ z, ¬ M z → ¬ M (σ z) → ρ.SameCycle (σ z, u) (z, u) := fun z h h' =>
    st _ _ (by rw [hρ, ladder_u, ite_eq_right h', symm_apply_apply, ite_eq_right h])
  have uv : ∀ z, ρ.SameCycle (z, u) (z, v) := by
    intro z
    obtain ⟨y, rfl⟩ := σ.surjective z
    obtain ⟨x, rfl⟩ := σ.surjective y
    by_cases h2 : M (σ (σ x))
    · exact uv1 _ h2
    by_cases h1 : M (σ x)
    · exact uv2 _ h1
    have h0 : M x := by rcases h3 x with h | h | h <;> tauto
    exact (u1 _ h1 h2).trans ((uv2 _ h0).trans (v1 _ h1))
  have uw : ∀ z, M z → ρ.SameCycle (z, u) (z, w) := fun z h =>
    st _ _ (by rw [hρ, ladder_u, ite_eq_left h])
  have wu : ∀ z, M (σ z) → ρ.SameCycle (z, w) (z, u) := fun z h =>
    st _ _ (by rw [hρ, ladder_w, ite_eq_left h])
  have w1 : ∀ z, ¬ M (σ z) → ρ.SameCycle (z, w) (σ z, w) := fun z h =>
    st _ _ (by rw [hρ, ladder_w, ite_eq_right h])
  have u2 : ∀ z, ¬ M z → ρ.SameCycle (z, u) (σ z, u) := fun z h =>
    (uv z).trans ((v1 z h).trans (uv _).symm)
  have ww : ∀ z, ρ.SameCycle (z, w) (σ z, w) := by
    intro z
    by_cases h : M (σ z)
    · have hz : ¬ M z := fun h' => hM z h' h
      exact (wu z h).trans ((u2 z hz).trans (uw _ h))
    · exact w1 z h
  have all : ∀ z, ρ.SameCycle (z, u) (z, w) := by
    intro z
    by_cases h0 : M z
    · exact uw z h0
    by_cases h1 : M (σ z)
    · exact (wu z h1).symm
    have h2 : M (σ (σ z)) := by rcases h3 z with h | h | h <;> tauto
    exact (u2 z h0).trans ((u2 _ h1).trans ((uw _ h2).trans ((ww z).trans (ww _)).symm))
  have www : ρ.SameCycle (z, w) (z', w) :=
    sameCycle_induction (fun y => ρ.SameCycle (z, w) (y, w)) (fun y hy => hy.trans (ww y)) hz
      (SameCycle.refl _ _)
  have tow : ∀ z r, r = u ∨ r = v ∨ r = w → ρ.SameCycle (z, r) (z, w) := by
    rintro z r (rfl | rfl | rfl)
    · exact all z
    · exact (uv z).symm.trans (all z)
    · exact SameCycle.refl _ _
  refine ⟨fun r r' hr hr' => (tow z r hr).trans (www.trans (tow z' r' hr').symm),
    fun r h1 h2 h3 => ?_⟩
  refine sameCycle_induction (fun y => ρ.SameCycle (z, r) (y, r)) (fun y hy => hy.trans ?_) hz
    (SameCycle.refl _ _)
  exact st _ _ (ladder_other _ _ _ _ _ h1 h2 h3)
end

end ProductCycles
