import Mathlib

/-!
# Permutations as families of cycles

`splice_all` joins cycles: two links `x y` and `x' y'` of different cycles are replaced by
`x x'` and `y y'`. Links are not oriented.
-/

namespace ProductCycles
open Finset Equiv Equiv.Perm SimpleGraph

theorem inv_ap {W : Type*} (σ : Perm W) (x : W) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem ap_inv {W : Type*} (σ : Perm W) (x : W) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

theorem sameCycle_apply_self {W : Type*} (σ : Perm W) (x : W) : σ.SameCycle x (σ x) :=
  (sameCycle_apply_right.mpr (SameCycle.refl σ x))

theorem sameCycle_of_step {W : Type*} [Finite W] {σ τ : Perm W}
    (h : ∀ x, τ.SameCycle x (σ x)) {x y : W} (hxy : σ.SameCycle x y) : τ.SameCycle x y := by
  obtain ⟨k, _, rfl⟩ := hxy.exists_pow_eq'
  clear hxy
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact (ih (by omega)).trans (h _)

/-- A property that is kept by every step is kept along a cycle. -/
theorem sameCycle_induction {W : Type*} [Finite W] {σ : Perm W} (P : W → Prop)
    (h : ∀ x, P x → P (σ x)) {x y : W} (hxy : σ.SameCycle x y) (hx : P x) : P y := by
  obtain ⟨k, _, rfl⟩ := hxy.exists_pow_eq'
  clear hxy
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact h _ (ih (by omega))

theorem sameCycle_const {W Z : Type*} [Finite W] {σ : Perm W} {f : W → Z}
    (h : ∀ x, f (σ x) = f x) {x y : W} (hxy : σ.SameCycle x y) : f y = f x :=
  sameCycle_induction (fun z => f z = f x) (fun z hz => (h z).trans hz) hxy rfl

section
variable {W : Type*} [Finite W] [DecidableEq W]

theorem merge_two {σ : Perm W} {a c : W} (h : ¬σ.SameCycle a c) :
    (∀ x y, σ.SameCycle x y → (σ * swap a c).SameCycle x y) ∧ (σ * swap a c).SameCycle a c := by
  set τ := σ * swap a c with hτ
  have ta : τ a = σ c := by simp [hτ]
  have tc : τ c = σ a := by simp [hτ]
  have tx : ∀ x, x ≠ a → x ≠ c → τ x = σ x := fun x h1 h2 => by
    simp [hτ, swap_apply_of_ne_of_ne h1 h2]
  have ex : ∃ m, 0 < m ∧ (σ ^ m) c = c :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, one_apply]⟩
  classical
  obtain ⟨hm0, hm⟩ := Nat.find_spec ex
  have hmin := fun k => Nat.find_min ex (m := k)
  set m := Nat.find ex
  have key : ∀ k, k < m → (τ ^ (k + 1)) a = (σ ^ (k + 1)) c := by
    intro k
    induction k with
    | zero => intro _; simpa using ta
    | succ k ih =>
      intro hk
      rw [pow_succ', mul_apply, ih (by omega), pow_succ' σ (k + 1), mul_apply]
      refine tx _ (fun h1 => h ?_) fun h1 => hmin (k + 1) hk ⟨by omega, h1⟩
      refine SameCycle.symm ⟨(k + 1 : ℕ), ?_⟩
      rw [zpow_natCast, h1]
  have hac : τ.SameCycle a c := by
    refine ⟨(m : ℕ), ?_⟩
    have := key (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm0, hm] at this
    rw [zpow_natCast, this]
  refine ⟨fun x y hxy => sameCycle_of_step (fun x => ?_) hxy, hac⟩
  by_cases h1 : x = a
  · rw [h1, ← tc]
    exact hac.trans (sameCycle_apply_self _ _)
  · by_cases h2 : x = c
    · rw [h2, ← ta]
      exact hac.symm.trans (sameCycle_apply_self _ _)
    · rw [← tx x h1 h2]
      exact sameCycle_apply_self _ _
end

/-- Reverse some cycles of a permutation. -/
def rev {W : Type*} (ρ : Perm W) (B : W → Prop) [DecidablePred B] (hB : ∀ w, B (ρ w) ↔ B w) :
    Perm W where
  toFun w := if B w then ρ⁻¹ w else ρ w
  invFun w := if B w then ρ w else ρ⁻¹ w
  left_inv w := by
    have h : B (ρ⁻¹ w) ↔ B w := by rw [← hB, ap_inv]
    by_cases hw : B w <;> simp only [hw, h, hB, ite_true, ite_false, ap_inv, inv_ap]
  right_inv w := by
    have h : B (ρ⁻¹ w) ↔ B w := by rw [← hB, ap_inv]
    by_cases hw : B w <;> simp only [hw, h, hB, ite_true, ite_false, ap_inv, inv_ap]

theorem rev_apply {W : Type*} (ρ : Perm W) (B : W → Prop) [DecidablePred B]
    (hB : ∀ w, B (ρ w) ↔ B w) (w : W) : rev ρ B hB w = if B w then ρ⁻¹ w else ρ w := rfl

theorem rev_sameCycle {W : Type*} [Finite W] {ρ : Perm W} {B : W → Prop} [DecidablePred B]
    {hB : ∀ w, B (ρ w) ↔ B w} {x y : W} (h : ρ.SameCycle x y) : (rev ρ B hB).SameCycle x y := by
  refine sameCycle_of_step (fun x => ?_) h
  by_cases hx : B x
  · have := sameCycle_apply_self (rev ρ B hB) (ρ x)
    rw [rev_apply, ite_eq_left ((hB x).mpr hx), inv_ap] at this
    exact this.symm
  · have := sameCycle_apply_self (rev ρ B hB) x
    rwa [rev_apply, ite_eq_right hx] at this

/-- `a` and `b` are consecutive on a cycle of `σ`, in one of the two directions. -/
def Link {W : Type*} (σ : Perm W) (a b : W) : Prop := σ a = b ∨ σ b = a

theorem Link.symm {W : Type*} {σ : Perm W} {a b : W} (h : Link σ a b) : Link σ b a := Or.symm h

theorem Link.sameCycle {W : Type*} {σ : Perm W} {a b : W} (h : Link σ a b) :
    σ.SameCycle a b := by
  rcases h with rfl | rfl
  · exact sameCycle_apply_self _ _
  · exact (sameCycle_apply_self _ _).symm

theorem link_rev {W : Type*} {ρ : Perm W} {B : W → Prop} [DecidablePred B]
    {hB : ∀ w, B (ρ w) ↔ B w} {a b : W} (h : Link ρ a b) : Link (rev ρ B hB) a b := by
  have key : ∀ a, Link (rev ρ B hB) a (ρ a) := fun a => by
    by_cases ha : B a
    · right; rw [rev_apply, ite_eq_left ((hB a).2 ha), inv_ap]
    · left; rw [rev_apply, ite_eq_right ha]
  rcases h with rfl | rfl
  · exact key a
  · exact (key b).symm

section
variable {W Z : Type*} [Finite W] [DecidableEq W]

/-- The splice for links of opposite direction. -/
theorem splice_oriented {A : W → W → Prop} (hA : ∀ a b, A a b → A b a) {σ : Perm W}
    (hσ : ∀ v, A v (σ v)) {x x' y' : W} (h : ¬ σ.SameCycle x x') (h2 : σ y' = x')
    (a1 : A x x') (a2 : A (σ x) y') (f : W → Z) (hf : ∀ v, f (σ v) = f v) (hx : f x = f x') :
    ∃ τ : Perm W, (∀ v, A v (τ v)) ∧ (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      τ.SameCycle x x' ∧
      (∀ a b, Link σ a b → s(a, b) ≠ s(x, σ x) → s(a, b) ≠ s(x', y') → Link τ a b) ∧
      (∀ v, ¬ σ.SameCycle x v → ¬ σ.SameCycle x' v → τ v = σ v) ∧ ∀ v, f (τ v) = f v := by
  have hy : σ.SameCycle x' y' := by rw [← h2]; exact (sameCycle_apply_self _ _).symm
  have hxy : ¬ σ.SameCycle x y' := fun e => h (e.trans hy.symm)
  obtain ⟨m1, m2⟩ := merge_two hxy
  have ne : x ≠ y' := fun e => hxy (e ▸ SameCycle.refl _ _)
  have tx : (σ * swap x y') x = x' := by simp [h2]
  have ty : (σ * swap x y') y' = σ x := by simp
  have tv : ∀ v, v ≠ x → v ≠ y' → (σ * swap x y') v = σ v := fun v h1 h2 => by
    simp [swap_apply_of_ne_of_ne h1 h2]
  refine ⟨σ * swap x y', fun v => ?_, m1, m2.trans (m1 _ _ hy.symm), ?_, fun v h1 h2 => ?_,
    fun v => ?_⟩
  · by_cases h1 : v = x
    · rw [h1, tx]; exact a1
    · by_cases h3 : v = y'
      · rw [h3, ty]; exact hA _ _ a2
      · rw [tv v h1 h3]; exact hσ v
  · have key : ∀ a, s(a, σ a) ≠ s(x, σ x) → s(a, σ a) ≠ s(x', y') → Link (σ * swap x y') a (σ a) := by
      intro a e1 e2
      left
      refine tv a (fun e => e1 (by rw [e])) fun e => e2 ?_
      rw [e, h2, Sym2.eq_swap]
    rintro a b (rfl | rfl) e1 e2
    · exact key a e1 e2
    · exact (key b (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])).symm
  · exact tv v (fun e => h1 (e ▸ SameCycle.refl _ _)) fun e => h2 (e ▸ hy)
  · by_cases h1 : v = x
    · rw [h1, tx, hx]
    · by_cases h3 : v = y'
      · rw [h3, ty, hf, hx, ← h2, hf]
      · rw [tv v h1 h3, hf]

/-- The splice for links without direction. -/
theorem splice_one {A : W → W → Prop} (hA : ∀ a b, A a b → A b a) {σ : Perm W}
    (hσ : ∀ v, A v (σ v)) {x y x' y' : W} (h : ¬ σ.SameCycle x x') (h1 : Link σ x y)
    (h2 : Link σ x' y') (a1 : A x x') (a2 : A y y') (f : W → Z) (hf : ∀ v, f (σ v) = f v)
    (hx : f x = f x') :
    ∃ τ : Perm W, (∀ v, A v (τ v)) ∧ (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      τ.SameCycle x x' ∧
      (∀ a b, Link σ a b → s(a, b) ≠ s(x, y) → s(a, b) ≠ s(x', y') → Link τ a b) ∧
      (∀ v, ¬ σ.SameCycle x v → ¬ σ.SameCycle x' v → τ v = σ v) ∧ ∀ v, f (τ v) = f v := by
  classical
  -- reverse the cycle of `x'` if needed
  let B : W → Prop := fun v => σ.SameCycle x' v
  have hB : ∀ w, B (σ w) ↔ B w := fun w => sameCycle_apply_right
  obtain ⟨ρ, r1, r2, r3, r4, r5, r6, r7⟩ : ∃ ρ : Perm W, (∀ v, A v (ρ v)) ∧
      (∀ a b, σ.SameCycle a b ↔ ρ.SameCycle a b) ∧ (∀ a b, Link σ a b → Link ρ a b) ∧
      (∀ v, ¬ σ.SameCycle x' v → ρ v = σ v) ∧ (∀ v, f (ρ v) = f v) ∧
      ((ρ x = y ∧ ρ y' = x') ∨ (ρ y = x ∧ ρ x' = y')) ∧ True := by
    by_cases ho : (σ x = y ∧ σ y' = x') ∨ (σ y = x ∧ σ x' = y')
    · exact ⟨σ, hσ, fun _ _ => Iff.rfl, fun _ _ => id, fun _ _ => rfl, hf, ho, trivial⟩
    · have hfi : ∀ v, f (σ⁻¹ v) = f v := fun v => by rw [← hf (σ⁻¹ v), ap_inv]
      have nx : ¬ B x := fun e => h (SameCycle.symm e)
      have ny : ¬ B y := fun e => h (h1.sameCycle.trans (SameCycle.symm e))
      have bx : B x' := SameCycle.refl _ _
      have hy : B y' := h2.sameCycle
      refine ⟨rev σ B hB, fun v => ?_, fun a b => ⟨rev_sameCycle, fun e => ?_⟩,
        fun a b => link_rev, fun v hv => ?_, fun v => ?_, ?_, trivial⟩
      · rw [rev_apply]
        split_ifs
        · have := hσ (σ⁻¹ v); rw [ap_inv] at this; exact hA _ _ this
        · exact hσ v
      · refine sameCycle_of_step (fun v => ?_) e
        rw [rev_apply]
        split_ifs
        · have := sameCycle_apply_self σ (σ⁻¹ v); rw [ap_inv] at this; exact this.symm
        · exact sameCycle_apply_self σ v
      · rw [rev_apply, ite_eq_right hv]
      · rw [rev_apply]
        split_ifs
        · exact hfi v
        · exact hf v
      · rw [rev_apply, rev_apply, rev_apply, rev_apply, ite_eq_right nx, ite_eq_left hy, ite_eq_right ny, ite_eq_left bx]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl ⟨h1, by rw [← h2, inv_ap]⟩
        · exact absurd (Or.inl ⟨h1, h2⟩) ho
        · exact absurd (Or.inr ⟨h1, h2⟩) ho
        · exact Or.inr ⟨h1, by rw [← h2, inv_ap]⟩
  have hρ : ¬ ρ.SameCycle x x' := fun e => h ((r2 _ _).2 e)
  rcases r6 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := splice_oriented hA r1 hρ e2 a1 (by rwa [e1]) f r5 hx
    refine ⟨τ, t1, fun a b hab => t2 a b ((r2 _ _).1 hab), t3, fun a b hab n1 n2 => ?_,
      fun v n1 n2 => ?_, t6⟩
    · exact t4 a b (r3 _ _ hab) (by rwa [e1]) n2
    · rw [t5 v (fun e => n1 ((r2 _ _).2 e)) fun e => n2 ((r2 _ _).2 e), r4 v n2]
  · have cy : ρ.SameCycle y x := by rw [← e1]; exact sameCycle_apply_self _ _
    have cy' : ρ.SameCycle x' y' := by rw [← e2]; exact sameCycle_apply_self _ _
    have hy1 : f y = f x := by rw [← e1, r5]
    have hy2 : f y' = f x' := by rw [← e2, r5]
    obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := splice_oriented hA r1
      (fun e => hρ (cy.symm.trans (e.trans cy'.symm))) e2 a2 (by rwa [e1]) f r5
      (by rw [hy1, hy2, hx])
    refine ⟨τ, t1, fun a b hab => t2 a b ((r2 _ _).1 hab),
      (t2 _ _ cy).symm.trans (t3.trans (t2 _ _ cy').symm), fun a b hab n1 n2 => ?_,
      fun v n1 n2 => ?_, t6⟩
    · refine t4 a b (r3 _ _ hab) (by rwa [e1, Sym2.eq_swap (a := y)]) (by rwa [Sym2.eq_swap (a := y')])
    · rw [t5 v (fun e => n1 ((r2 _ _).2 (cy.symm.trans e)))
        fun e => n2 ((r2 _ _).2 (cy'.trans e)), r4 v n2]

/-- **Joining cycles.** The function `p` is constant on the cycles of `σ`. For every class `i ∈ S`
a splice joins it to a class of smaller rank. Different splices use different links. Then all
splices can be made one after another. Links that no splice uses stay. -/
theorem splice_all {Y : Type*} [DecidableEq Y] {A : W → W → Prop} (hA : ∀ a b, A a b → A b a)
    {σ : Perm W} (hσ : ∀ v, A v (σ v)) (p : W → Y) (hp : ∀ v, p (σ v) = p v) (rank : Y → ℕ)
    (x y x' y' : Y → W) (f : W → Z) (hf : ∀ v, f (σ v) = f v) (S : Finset Y)
    (hx' : ∀ i ∈ S, p (x' i) = i) (h1 : ∀ i ∈ S, Link σ (x i) (y i))
    (h2 : ∀ i ∈ S, Link σ (x' i) (y' i)) (a1 : ∀ i ∈ S, A (x i) (x' i))
    (a2 : ∀ i ∈ S, A (y i) (y' i)) (hr : ∀ i ∈ S, rank (p (x i)) < rank i)
    (n1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s(x i, y i) ≠ s(x j, y j))
    (n2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s(x i, y i) ≠ s(x' j, y' j))
    (hfx : ∀ i ∈ S, f (x i) = f (x' i)) :
    ∃ τ : Perm W, (∀ v, A v (τ v)) ∧ (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      (∀ i ∈ S, τ.SameCycle (x i) (x' i)) ∧
      (∀ a b, Link σ a b → (∀ i ∈ S, s(a, b) ≠ s(x i, y i) ∧ s(a, b) ≠ s(x' i, y' i)) →
        Link τ a b) ∧ ∀ v, f (τ v) = f v := by
  suffices H : ∀ U ⊆ S, ∃ τ : Perm W, (∀ v, A v (τ v)) ∧
      (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧ (∀ i ∈ U, τ.SameCycle (x i) (x' i)) ∧
      (∀ a b, Link σ a b → (∀ i ∈ U, s(a, b) ≠ s(x i, y i) ∧ s(a, b) ≠ s(x' i, y' i)) →
        Link τ a b) ∧ (∀ v, f (τ v) = f v) ∧
      ∀ v, p v ∉ U → (∀ i ∈ U, p (x i) ≠ p v) → τ v = σ v by
    obtain ⟨τ, t1, t2, t3, t4, t5, -⟩ := H S (Finset.Subset.refl S)
    exact ⟨τ, t1, t2, t3, t4, t5⟩
  intro U
  induction U using Finset.induction_on_max_value rank with
  | empty => exact fun _ => ⟨σ, hσ, fun _ _ => id, by simp, fun _ _ h _ => h, hf, fun _ _ _ => rfl⟩
  | insert i U hi hmax ih =>
    intro hU
    have iS : i ∈ S := hU (mem_insert_self _ _)
    have US : U ⊆ S := (subset_insert _ _).trans hU
    obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := ih US
    -- the class `i` has not been touched
    have fresh : ∀ v, p v = i → τ v = σ v := fun v hv => by
      refine t6 v (hv ▸ hi) fun j hj e => ?_
      have := hr j (US hj)
      rw [e, hv] at this
      exact absurd (hmax j hj) (by omega)
    have stay : ∀ c, (∀ v, p v = c → τ v = σ v) → ∀ v w, τ.SameCycle v w → p v = c → p w = c := by
      intro c hc v w hvw hv
      exact sameCycle_induction (fun z => p z = c) (fun z hz => by rw [hc z hz, hp, hz]) hvw hv
    have hne : p (x i) ≠ i := fun e => by have := hr i iS; rw [e] at this; omega
    have hnot : ¬ τ.SameCycle (x i) (x' i) := fun e =>
      hne (stay i fresh _ _ e.symm (hx' i iS))
    have l1 : Link τ (x i) (y i) := t4 _ _ (h1 i iS) fun j hj =>
      ⟨n1 i iS j (US hj) fun e => hi (e ▸ hj), n2 i iS j (US hj) fun e => hi (e ▸ hj)⟩
    have py : p (y' i) = i := (sameCycle_const hp (h2 i iS).sameCycle).trans (hx' i iS)
    have l2 : Link τ (x' i) (y' i) := by
      rcases h2 i iS with e | e
      · left; rw [fresh _ (hx' i iS), e]
      · right; rw [fresh _ py, e]
    obtain ⟨κ, k1, k2, k3, k4, k5, k6⟩ :=
      splice_one hA t1 hnot l1 l2 (a1 i iS) (a2 i iS) f t5 (hfx i iS)
    refine ⟨κ, k1, fun a b hab => k2 _ _ (t2 _ _ hab), fun j hj => ?_, fun a b hab hj => ?_, k6,
      fun v hv hj => ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · exact k3
      · exact k2 _ _ (t3 j hj)
    · have := hj i (mem_insert_self _ _)
      exact k4 a b (t4 a b hab fun j hj' => hj j (mem_insert_of_mem hj')) this.1 this.2
    · have hv1 : p v ≠ i := fun e => hv (e ▸ mem_insert_self _ _)
      have hv2 : p v ∉ U := fun e => hv (mem_insert_of_mem e)
      have hv3 : ∀ j ∈ U, p (x j) ≠ p v := fun j hj' => hj j (mem_insert_of_mem hj')
      have cl : ∀ w, p w = p v → τ w = σ w := fun w hw => t6 w (hw ▸ hv2) fun j hj => hw ▸ hv3 j hj
      rw [k5 v (fun e => hj i (mem_insert_self _ _) (stay _ cl _ _ e.symm rfl))
        fun e => hv1 (stay _ fresh _ _ e (hx' i iS)), t6 v hv2 hv3]
end

theorem exists_walk {V : Type*} {Γ : SimpleGraph V} : ∀ (n : ℕ) (f : ℕ → V),
    (∀ k, Γ.Adj (f k) (f (k + 1))) →
    ∃ p : Γ.Walk (f 0) (f n), p.length = n ∧ ∀ i ≤ n, p.getVert i = f i
  | 0, f, _ => ⟨Walk.nil, rfl, fun i hi => by rw [Nat.le_zero.mp hi]; rfl⟩
  | n + 1, f, hf => by
    obtain ⟨q, h1, h2⟩ := exists_walk n (fun k => f (k + 1)) fun k => hf (k + 1)
    refine ⟨Walk.cons (hf 0) q, by rw [Walk.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [Walk.getVert_cons_succ]; exact h2 i (by omega)

/-- A permutation along edges with a single cycle gives a Hamilton cycle in the sense of Mathlib. -/
theorem hamilton_of_perm {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) {τ : Perm V} (h1 : ∀ v, Γ.Adj v (τ v))
    (h2 : ∀ v w, τ.SameCycle v w) : ∃ (v : V) (p : Γ.Walk v v), p.IsHamiltonianCycle := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set N := Fintype.card V with hN
  have hmove : ∀ w, τ w ≠ w := fun w e => (h1 w).ne e.symm
  have hcyc : τ.IsCycle := ⟨v, hmove v, fun w _ => h2 v w⟩
  have hsupp : τ.supportFinset = univ := by ext w; simp [hmove w]
  have hord : orderOf τ = N := by rw [hcyc.orderOf, hsupp, card_univ]
  obtain ⟨p, p1, p2⟩ := exists_walk (Γ := Γ) N (fun k => (τ ^ k) v) fun k => by
    rw [pow_succ', Perm.mul_apply]; exact h1 _
  have e0 : (τ ^ 0) v = v := rfl
  have eN : (τ ^ N) v = v := by rw [← hord, pow_orderOf_eq_one]; rfl
  let q : Γ.Walk v v := p.copy e0 eN
  have q1 : q.length = N := by simp [q, p1]
  have q2 : ∀ i ≤ N, q.getVert i = (τ ^ i) v := fun i hi => by simp [q, p2 i hi]
  have hq : ¬q.Nil := fun h => by have := h.length_eq_zero; omega
  have q3 : ∀ w, ∃ k, k < N ∧ (τ ^ k) v = w := fun w => by
    obtain ⟨k, hk, h⟩ := (h2 v w).exists_pow_eq'
    exact ⟨k, hord ▸ hk, h⟩
  refine ⟨v, q, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, Nat.card_eq_fintype_card]
  refine ⟨?_, h3⟩
  rw [Walk.isHamiltonian_iff_support_get_bijective]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun w => ?_, ?_⟩
  · obtain ⟨k, hk, hw⟩ := q3 w
    have : w ∈ q.tail.support := by
      rcases k.eq_zero_or_pos with rfl | hk0
      · have := q.tail.end_mem_support
        rw [← hw]; exact this
      · have := q.tail.getVert_mem_support (k - 1)
        rw [Walk.getVert_tail, Nat.sub_add_cancel hk0, q2 k hk.le, hw] at this
        exact this
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp this
    exact ⟨i, hi⟩
  · have := q.length_tail_add_one hq
    rw [Fintype.card_fin, Walk.length_support, this, q1]

end ProductCycles
