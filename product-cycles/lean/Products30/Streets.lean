import Products30.Perms

/-!
# One-way streets on a torus

Labels are pairs `(t, u)` of elements of `ZMod n`. The allowed arcs raise `u` by one, or `t` by one,
or lead from `(0, u)` to `(3, u)`. `long_cycles` is the lemma on the girth, for permutations, and
`cut` is the inequality that replaces the routing: the demand of a set of rows is at most the demand
of the columns that it reaches.
-/

namespace ProductCycles
open Finset Equiv Equiv.Perm

/-- Labels. -/
abbrev Lab (n : ℕ) := ZMod n × ZMod n

/-- The allowed arcs. -/
def Arc {n : ℕ} (x y : Lab n) : Prop :=
  (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (x.1 = 0 ∧ y.1 = 3 ∧ y.2 = x.2)

theorem val_succ {n : ℕ} (hn : 1 < n) (t : ZMod n) :
    (t + 1).val = if t.val + 1 = n then 0 else t.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  have ht := ZMod.val_lt t
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_three {n : ℕ} (hn : 3 < n) : (3 : ZMod n).val = 3 := by
  have : ((3 : ℕ) : ZMod n).val = 3 := ZMod.val_cast_of_lt hn
  exact_mod_cast this

/-- Sums over a union of cycles do not change along the permutation. -/
theorem sum_cycle {X : Type*} {π : Perm X} {O : Finset X} (hO : ∀ v, π v ∈ O ↔ v ∈ O) (g : X → ℤ) :
    ∑ v ∈ O, (g (π v) - g v) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  exact sum_equiv π (fun v => (hO v).symm) fun v _ => rfl

/-- **Girth.** If every step of `π` follows an allowed arc, or keeps the label and moves in a linear
order whose direction depends on the label only, then every cycle of `π` has at least `n - 2`
points. -/
theorem long_cycles {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (hn : 4 ≤ n) (π : Perm X)
    (lab : X → Lab n) (rk : X → ℤ) (up : Lab n → Prop)
    (h : ∀ v, Arc (lab v) (lab (π v)) ∨ lab (π v) = lab v ∧
      ((up (lab v) ∧ rk v < rk (π v)) ∨ (¬ up (lab v) ∧ rk (π v) < rk v))) (x : X) :
    n - 2 ≤ #{y | π.SameCycle x y} := by
  classical
  have hne : NeZero n := ⟨by omega⟩
  set O : Finset X := {y | π.SameCycle x y} with hOdef
  have hO : ∀ v, π v ∈ O ↔ v ∈ O := fun v => by simp [O, sameCycle_apply_right]
  have hx : x ∈ O := mem_filter.2 ⟨mem_univ _, SameCycle.refl _ _⟩
  have card_le : ∀ c : X → ℤ, (∀ v, c v ≤ 1) → ∑ v ∈ O, c v ≤ #O := fun c hc =>
    (sum_le_sum fun v _ => hc v).trans (by simp)
  by_cases hu : ∃ v ∈ O, (lab (π v)).1 = (lab v).1 ∧ (lab (π v)).2 = (lab v).2 + 1
  · -- the second coordinate goes around
    have step : ∀ v, ∃ c b : ℤ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ b ∧
        ((lab (π v)).2.val : ℤ) - (lab v).2.val = c - n * b ∧
        ((lab (π v)).2 = (lab v).2 + 1 → c = 1) := by
      intro v
      have key : (lab (π v)).2 = (lab v).2 + 1 ∨ (lab (π v)).2 = (lab v).2 := by
        rcases h v with (h | h | h) | h
        · exact Or.inl h.2
        · exact Or.inr h.2
        · exact Or.inr h.2.2
        · exact Or.inr (by rw [h.1])
      by_cases h1 : (lab (π v)).2 = (lab v).2 + 1
      · have h2 := val_succ (by omega : 1 < n) (lab v).2
        rw [h1, h2]
        split_ifs with h3
        · exact ⟨1, 1, by norm_num, le_rfl, by norm_num, by push_cast; omega, fun _ => rfl⟩
        · exact ⟨1, 0, by norm_num, le_rfl, le_rfl, by push_cast; omega, fun _ => rfl⟩
      · exact ⟨0, 0, le_rfl, by norm_num, le_rfl, by rw [key.resolve_left h1]; ring,
          fun e => absurd e h1⟩
    choose c b c0 c1 b0 e1 e2 using step
    have s1 := sum_cycle hO fun v => ((lab v).2.val : ℤ)
    rw [sum_congr rfl fun v _ => e1 v, sum_sub_distrib, ← mul_sum] at s1
    obtain ⟨v, hv, -, hv2⟩ := hu
    have s2 : 1 ≤ ∑ v ∈ O, c v := by
      rw [← e2 v hv2]; exact single_le_sum (fun w _ => c0 w) hv
    have s3 : 1 ≤ ∑ v ∈ O, b v := by
      by_contra h'
      have : ∑ v ∈ O, b v = 0 := le_antisymm (by omega) (sum_nonneg fun w _ => b0 w)
      rw [this, mul_zero] at s1; omega
    have s4 := card_le c c1
    have : (n : ℤ) ≤ #O := by nlinarith
    omega
  by_cases ht : ∃ v ∈ O, lab (π v) ≠ lab v
  · -- the first coordinate goes around
    have key : ∀ v ∈ O, (lab (π v)).1 = (lab v).1 + 1 ∨
        ((lab v).1 = 0 ∧ (lab (π v)).1 = 3) ∨ lab (π v) = lab v := by
      intro v hv
      rcases h v with (h | h | h) | h
      · exact absurd ⟨v, hv, h⟩ hu
      · exact Or.inl h.1
      · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
      · exact Or.inr (Or.inr h.1)
    let θ : ZMod n → ℤ := fun t => if t.val ≤ 2 then 0 else t.val - 2
    have step : ∀ v, ∃ c b : ℤ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ b ∧ (v ∈ O →
        θ (lab (π v)).1 - θ (lab v).1 = c - (n - 2) * b ∧
        (b = 0 → ((lab v).1.val : ℤ) ≤ (lab (π v)).1.val ∧
          (lab (π v) ≠ lab v → ((lab v).1.val : ℤ) < (lab (π v)).1.val))) := by
      intro v
      by_cases hv : v ∈ O
      swap
      · exact ⟨0, 0, le_rfl, by norm_num, le_rfl, fun h => absurd h hv⟩
      have hlt := ZMod.val_lt (lab v).1
      rcases key v hv with h1 | ⟨h1, h2⟩ | h1
      · have h2 := val_succ (by omega : 1 < n) (lab v).1
        rw [← h1] at h2
        split_ifs at h2 with h3
        · refine ⟨1, 1, by norm_num, le_rfl, by norm_num, fun _ => ⟨?_, fun h => absurd h (by norm_num)⟩⟩
          simp only [θ, h2]
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          push_cast; omega
        · by_cases h4 : (lab v).1.val ≤ 1
          · refine ⟨0, 0, le_rfl, by norm_num, le_rfl, fun _ => ⟨?_, fun _ => ⟨by omega, fun _ => by omega⟩⟩⟩
            simp only [θ, h2]
            rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
          · refine ⟨1, 0, by norm_num, le_rfl, le_rfl, fun _ => ⟨?_, fun _ => ⟨by omega, fun _ => by omega⟩⟩⟩
            simp only [θ, h2]
            rw [ite_eq_right (by omega)]
            split_ifs <;> push_cast <;> omega
      · refine ⟨1, 0, by norm_num, le_rfl, le_rfl, fun _ => ⟨?_, fun _ => ?_⟩⟩
        · simp only [θ, h1, h2, val_three (by omega : 3 < n), ZMod.val_zero]; norm_num
        · rw [h1, h2, val_three (by omega : 3 < n), ZMod.val_zero]; norm_num
      · refine ⟨0, 0, le_rfl, by norm_num, le_rfl, fun _ => ⟨by rw [h1]; ring, fun _ => ?_⟩⟩
        exact ⟨by rw [h1], fun e => absurd h1 e⟩
    choose c b c0 c1 b0 e1 using step
    have s1 := sum_cycle hO fun v => θ (lab v).1
    rw [sum_congr rfl fun v hv => (e1 v hv).1, sum_sub_distrib, ← mul_sum] at s1
    have s3 : 1 ≤ ∑ v ∈ O, b v := by
      by_contra h'
      have h0 : ∑ v ∈ O, b v = 0 := le_antisymm (by omega) (sum_nonneg fun w _ => b0 w)
      have hb : ∀ v ∈ O, b v = 0 := (sum_eq_zero_iff_of_nonneg fun w _ => b0 w).1 h0
      have s5 := sum_cycle hO fun v => ((lab v).1.val : ℤ)
      obtain ⟨v, hv, hv2⟩ := ht
      have : 0 < ∑ v ∈ O, (((lab (π v)).1.val : ℤ) - (lab v).1.val) :=
        sum_pos' (fun w hw => by have := ((e1 w hw).2 (hb w hw)).1; omega)
          ⟨v, hv, by have := ((e1 v hv).2 (hb v hv)).2 hv2; omega⟩
      omega
    have s4 := card_le c c1
    have : (n : ℤ) - 2 ≤ #O := by
      have : (4 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    omega
  · -- only the linear order: impossible
    push Not at ht
    have hc : ∀ v ∈ O, lab v = lab x := by
      intro v hv
      refine sameCycle_induction (σ := π) (fun y => y ∈ O ∧ lab y = lab x)
        (fun y hy => ⟨(hO y).2 hy.1, by rw [ht y hy.1, hy.2]⟩) (mem_filter.1 hv).2 ⟨hx, rfl⟩ |>.2
    have s := sum_cycle hO rk
    have hs : ∀ v ∈ O, (up (lab x) ∧ rk v < rk (π v)) ∨ (¬ up (lab x) ∧ rk (π v) < rk v) := by
      intro v hv
      rcases h v with h1 | h1
      · exfalso
        have h2 := ht v hv
        have h3 : (lab v).1 ≠ (lab v).1 + 1 := fun e => by
          have := val_succ (by omega : 1 < n) (lab v).1
          rw [← e] at this; split_ifs at this <;> omega
        have h4 : (lab v).2 ≠ (lab v).2 + 1 := fun e => by
          have := val_succ (by omega : 1 < n) (lab v).2
          rw [← e] at this; split_ifs at this <;> omega
        rw [h2] at h1
        rcases h1 with h1 | h1 | h1
        · exact h4 h1.2
        · exact h3 h1.1
        · have := congrArg ZMod.val (h1.1.symm.trans h1.2.1)
          rw [val_three (by omega), ZMod.val_zero] at this; omega
      · rw [← hc v hv]; exact h1.2
    exfalso
    by_cases hup : up (lab x)
    · have : 0 < ∑ v ∈ O, (rk (π v) - rk v) := sum_pos (fun v hv => by
        rcases hs v hv with h | h
        · omega
        · exact absurd hup h.1) ⟨x, hx⟩
      omega
    · have : 0 < ∑ v ∈ O, (rk v - rk (π v)) := sum_pos (fun v hv => by
        rcases hs v hv with h | h
        · exact absurd h.1 hup
        · omega) ⟨x, hx⟩
      have e : ∑ v ∈ O, (rk v - rk (π v)) = -∑ v ∈ O, (rk (π v) - rk v) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun v _ => by ring
      omega

end ProductCycles
