import CubeCount.Join

/-! # Switches

Replacing two disjoint edges of a 2-factor by two others on the same four vertices gives a 2-factor.
2-factors are represented by permutations without 2-cycles. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- No fixed points and no 2-cycles. -/
def Good (τ : Perm W) : Prop := ∀ w, τ (τ w) ≠ w

omit [Fintype W] [DecidableEq W] in
theorem Good.ne {τ : Perm W} (h : Good τ) (w : W) : τ w ≠ w := fun e => h w (by rw [e, e])

omit [Fintype W] [DecidableEq W] in
theorem Good.edge_inj {τ : Perm W} (h : Good τ) : Function.Injective fun w => s(w, τ w) := by
  intro w w' e
  rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exact absurd (by rw [h2, h1]) (h w)

theorem card_edges {τ : Perm W} (h : Good τ) : (edges τ).card = Fintype.card W := by
  rw [edges, card_image_of_injective _ h.edge_inj, card_univ]

theorem edges_mul_swap {τ : Perm W} (h : Good τ) (a d : W) :
    edges (τ * swap a d) = (edges τ \ {s(a, τ a), s(d, τ d)}) ∪ {s(a, τ d), s(d, τ a)} := by
  have h1 : (univ : Finset W) = (univ \ {a, d}) ∪ {a, d} :=
    (sdiff_union_of_subset (subset_univ _)).symm
  rw [edges, h1, image_union]
  congr 1
  · have e1 : ({s(a, τ a), s(d, τ d)} : Finset (Sym2 W)) = ({a, d} : Finset W).image
        fun w => s(w, τ w) := by simp [image_insert]
    rw [edges, e1, ← image_sdiff _ _ h.edge_inj]
    refine image_congr fun w hw => ?_
    have := (mem_sdiff.mp (mem_coe.mp hw)).2
    simp only [mem_insert, mem_singleton, not_or] at this
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne this.1 this.2]
  · simp [image_insert]

omit [Fintype W] in
theorem good_mul_swap {τ : Perm W} (h : Good τ) {a d : W} (h1 : τ (τ d) ≠ a) (h2 : τ (τ a) ≠ d)
    (h3 : τ d ≠ a) (h4 : τ a ≠ d) : Good (τ * swap a d) := by
  have ta : (τ * swap a d) a = τ d := by simp
  have td : (τ * swap a d) d = τ a := by simp
  have tx : ∀ x, x ≠ a → x ≠ d → (τ * swap a d) x = τ x := fun x h1 h2 => by
    simp [swap_apply_of_ne_of_ne h1 h2]
  have ka : (τ * swap a d) ((τ * swap a d) a) ≠ a := by
    rw [ta, tx _ h3 (h.ne d)]; exact h1
  have kd : (τ * swap a d) ((τ * swap a d) d) ≠ d := by
    rw [td, tx _ (h.ne a) h4]; exact h2
  intro w hw
  by_cases e1 : w = a
  · exact ka (e1 ▸ hw)
  by_cases e2 : w = d
  · exact kd (e2 ▸ hw)
  have hw' := hw
  rw [tx w e1 e2] at hw'
  by_cases e3 : τ w = a
  · refine ka ?_
    rw [e3] at hw'
    rw [hw', tx w e1 e2, e3]
  by_cases e4 : τ w = d
  · refine kd ?_
    rw [e4] at hw'
    rw [hw', tx w e1 e2, e4]
  rw [tx _ e3 e4] at hw'
  exact h w hw'

theorem edges_rev {τ : Perm W} {B : W → Prop} [DecidablePred B] {hB : ∀ w, B (τ w) ↔ B w} :
    edges (rev τ B hB) = edges τ := by
  ext z
  induction z using Sym2.ind with
  | _ u v =>
  rw [mem_edges, mem_edges, links, links, rev_apply, rev_apply]
  have key : ∀ x y, (B x ↔ B y) → ((if B x then τ⁻¹ x else τ x) = y ∨
      (if B y then τ⁻¹ y else τ y) = x ↔ τ x = y ∨ τ y = x) := by
    intro x y hxy
    by_cases hx : B x
    · rw [ite_eq_left hx, ite_eq_left (hxy.mp hx), Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
      constructor
      · rintro (h | h)
        · exact Or.inr h.symm
        · exact Or.inl h.symm
      · rintro (h | h)
        · exact Or.inr h.symm
        · exact Or.inl h.symm
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (hxy.mpr h)]
  have hB' : ∀ w, B (τ⁻¹ w) ↔ B w := fun w => by rw [← hB, ap_inv]
  constructor
  · intro h
    refine (key u v ?_).mp h
    rcases h with h | h
    · rw [← h]; split_ifs
      · exact (hB' u).symm
      · exact (hB u).symm
    · rw [← h]; split_ifs
      · exact hB' v
      · exact hB v
  · intro h
    refine (key u v ?_).mpr h
    rcases h with h | h
    · rw [← h]; exact (hB u).symm
    · rw [← h]; exact hB v

omit [Fintype W] [DecidableEq W] in
theorem good_rev {τ : Perm W} (h : Good τ) {B : W → Prop} [DecidablePred B]
    {hB : ∀ w, B (τ w) ↔ B w} : Good (rev τ B hB) := by
  intro w
  have hB' : B (τ⁻¹ w) ↔ B w := by rw [← hB, ap_inv]
  by_cases hw : B w
  · rw [rev_apply τ B hB w, ite_eq_left hw, rev_apply, ite_eq_left (hB'.mpr hw)]
    intro e
    rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq] at e
    exact h w e.symm
  · rw [rev_apply τ B hB w, ite_eq_right hw, rev_apply, ite_eq_right fun h => hw ((hB w).mp h)]
    exact h w

/-- The same edges can be directed so that a given edge has a given direction, without changing the
rest of the permutation outside the cycle of that edge. -/
theorem redirect {τ : Perm W} (h : Good τ) {c d : W} (hcd : s(c, d) ∈ edges τ) (Z : W)
    (hZ : ¬τ.SameCycle Z c) : ∃ ρ : Perm W, Good ρ ∧ edges ρ = edges τ ∧ ρ d = c ∧ ρ Z = τ Z ∧
      ∀ x y, τ.SameCycle x y → ρ.SameCycle x y := by
  classical
  rcases mem_edges.mp hcd with h1 | h1
  · have hB : ∀ w, τ.SameCycle c (τ w) ↔ τ.SameCycle c w := fun w => sameCycle_apply_right
    refine ⟨rev τ (fun w => τ.SameCycle c w) hB, good_rev h, edges_rev, ?_, ?_,
      fun x y => rev_sameCycle⟩
    · have : τ.SameCycle c d := h1 ▸ sameCycle_apply_self τ c
      rw [rev_apply, ite_eq_left this, Perm.inv_eq_iff_eq, h1]
    · rw [rev_apply, ite_eq_right fun h => hZ h.symm]
  · exact ⟨τ, h, rfl, h1, rfl, fun _ _ h => h⟩

theorem sameCycle_of_edge {τ : Perm W} {u v : W} (h : s(u, v) ∈ edges τ) : τ.SameCycle u v := by
  rcases mem_edges.mp h with h | h
  · exact h ▸ sameCycle_apply_self τ u
  · exact (h ▸ sameCycle_apply_self τ v).symm

/-- **Merging switch.** Two edges in different cycles. -/
theorem switch_merge {τ : Perm W} (h : Good τ) {a b c d : W} (hab : s(a, b) ∈ edges τ)
    (hcd : s(c, d) ∈ edges τ) (hac : ¬τ.SameCycle a c) :
    ∃ ρ : Perm W, Good ρ ∧ edges ρ = (edges τ \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} ∧
      (∀ x y, τ.SameCycle x y → ρ.SameCycle x y) ∧ ρ.SameCycle a c := by
  -- it is enough to treat `τ a = b`
  have key : ∀ {a b c d : W}, τ a = b → s(c, d) ∈ edges τ → ¬τ.SameCycle a c →
      ∃ ρ : Perm W, Good ρ ∧ edges ρ = (edges τ \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} ∧
      (∀ x y, τ.SameCycle x y → ρ.SameCycle x y) := by
    intro a b c d hab hcd hac
    obtain ⟨τ₁, g1, e1, d1, a1, s1⟩ := redirect h hcd a hac
    have hc : ∀ x y, τ₁.SameCycle x y → τ.SameCycle x y := fun x y hxy =>
      sameCycle_of_step (fun x => sameCycle_of_edge (e1 ▸ mem_edges.mpr (Or.inl rfl))) hxy
    have had : ¬τ₁.SameCycle a d := fun e =>
      hac ((hc _ _ e).trans (sameCycle_of_edge hcd).symm)
    have ne : ∀ x y, τ₁.SameCycle a x → τ₁.SameCycle d y → x ≠ y := fun x y h1 h2 e =>
      had (h1.trans (e ▸ h2.symm))
    have sa := sameCycle_apply_self τ₁ a
    have sd := sameCycle_apply_self τ₁ d
    refine ⟨τ₁ * swap a d, good_mul_swap g1 ?_ ?_ ?_ ?_, ?_, fun x y hxy =>
      (merge_two had).1 x y (s1 x y hxy)⟩
    · exact (ne _ _ (SameCycle.refl _ _) (sd.trans (sameCycle_apply_self _ _))).symm
    · exact ne _ _ (sa.trans (sameCycle_apply_self _ _)) (SameCycle.refl _ _)
    · exact (ne _ _ (SameCycle.refl _ _) sd).symm
    · exact ne _ _ sa (SameCycle.refl _ _)
    · rw [edges_mul_swap g1, a1, d1, hab, e1, Sym2.eq_swap (a := d) (b := c),
        Sym2.eq_swap (a := d) (b := b)]
  have fin : ∃ ρ : Perm W, Good ρ ∧
      edges ρ = (edges τ \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} ∧
      (∀ x y, τ.SameCycle x y → ρ.SameCycle x y) := by
    rcases mem_edges.mp hab with h1 | h1
    · exact key h1 hcd hac
    · obtain ⟨ρ, r1, r2, r3⟩ := key (d := c) h1 (Sym2.eq_swap ▸ hcd) fun e => hac
        ((sameCycle_of_edge hab).trans (e.trans (sameCycle_of_edge hcd).symm))
      refine ⟨ρ, r1, ?_, r3⟩
      rw [r2, Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := c),
        Finset.pair_comm s(b, d)]
  obtain ⟨ρ, r1, r2, r3⟩ := fin
  refine ⟨ρ, r1, r2, r3, sameCycle_of_edge ?_⟩
  rw [r2]; simp

/-- Cutting a cycle at two arcs. -/
theorem split_two {τ : Perm W} {a c : W} (hac : a ≠ c) (hs : τ.SameCycle a c) : ¬(τ * swap a c).SameCycle a c := by
  set b := τ a with hb
  have ex : ∃ m : ℕ, (τ ^ m) b = c := by
    obtain ⟨k, _, hk⟩ := ((sameCycle_apply_self τ a).symm.trans hs).exists_pow_eq'
    exact ⟨k, hk⟩
  have hm := Nat.find_spec ex
  have hmin := fun k => Nat.find_min ex (m := k)
  set m := Nat.find ex with hmdef
  -- the part from `b` to `c` is invariant
  have ta : (τ * swap a c) a = τ c := by simp
  have tc : (τ * swap a c) c = b := by simp [hb]
  have tx : ∀ x, x ≠ a → x ≠ c → (τ * swap a c) x = τ x := fun x h1 h2 => by
    simp [swap_apply_of_ne_of_ne h1 h2]
  have na : ∀ i ≤ m, (τ ^ i) b ≠ a := by
    intro i hi e
    have hi' : i ≠ m := fun e' => hac (by rw [← e, e', hm])
    refine hmin (m - (i + 1)) (by omega) ?_
    have : (τ ^ (i + 1)) b = b := by rw [pow_succ', Perm.mul_apply, e]
    calc (τ ^ (m - (i + 1))) b = (τ ^ (m - (i + 1))) ((τ ^ (i + 1)) b) := by rw [this]
      _ = (τ ^ m) b := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ = c := hm
  have inv : ∀ x, (∃ i ≤ m, (τ ^ i) b = x) → ∃ i ≤ m, (τ ^ i) b = (τ * swap a c) x := by
    rintro x ⟨i, hi, rfl⟩
    by_cases e : i = m
    · rw [e, hm, tc]; exact ⟨0, Nat.zero_le _, rfl⟩
    · rw [tx _ (na i hi) (hmin i (by omega))]
      exact ⟨i + 1, by omega, by rw [pow_succ', Perm.mul_apply]⟩
  have all : ∀ k : ℕ, ∃ i ≤ m, (τ ^ i) b = ((τ * swap a c) ^ k) c := by
    intro k
    induction k with
    | zero => exact ⟨m, le_rfl, by rw [hm]; rfl⟩
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact inv _ ih
  intro hs'
  obtain ⟨k, _, hk⟩ := hs'.symm.exists_pow_eq'
  obtain ⟨i, hi, h3⟩ := all k
  exact na i hi (h3.trans hk)

/-- **Switch.** Two disjoint edges `ab`, `cd` of a 2-factor can be replaced by `ac`, `bd`. -/
theorem switch {τ : Perm W} (h : Good τ) {a b c d : W} (hab : s(a, b) ∈ edges τ)
    (hcd : s(c, d) ∈ edges τ) (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) (hbc : b ≠ c)
    (nac : s(a, c) ∉ edges τ) (nbd : s(b, d) ∉ edges τ)
    (nad : s(a, d) ∉ edges τ) (nbc : s(b, c) ∉ edges τ) :
    ∃ ρ : Perm W, Good ρ ∧ edges ρ = (edges τ \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} := by
  by_cases hs : τ.SameCycle a c
  swap
  · obtain ⟨ρ, r1, r2, _⟩ := switch_merge h hab hcd hs
    exact ⟨ρ, r1, r2⟩
  have key : ∀ {a b c d : W}, τ a = b → s(c, d) ∈ edges τ → τ.SameCycle a c → a ≠ c → b ≠ d →
      a ≠ d → b ≠ c → s(a, c) ∉ edges τ → s(b, d) ∉ edges τ →
      s(a, d) ∉ edges τ → s(b, c) ∉ edges τ →
      ∃ ρ : Perm W, Good ρ ∧ edges ρ = (edges τ \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} := by
    intro a b c d hab hcd hs hac hbd had hbc nac nbd nad nbc
    rcases mem_edges.mp hcd with h1 | h1
    · -- parallel arcs: cut, reverse one part, join
      have g1 : Good (τ * swap a c) := by
        refine good_mul_swap h ?_ ?_ ?_ ?_
        · rw [h1]; exact fun e => nad (mem_edges.mpr (Or.inr e))
        · rw [hab]; exact fun e => nbc (mem_edges.mpr (Or.inl e))
        · rw [h1]; exact had.symm
        · rw [hab]; exact hbc
      have e1 := edges_mul_swap h a c
      rw [hab, h1] at e1
      have n1 := split_two hac hs
      obtain ⟨ρ, r1, r2, _⟩ := switch_merge g1 (a := a) (b := d) (c := c) (d := b)
        (by rw [e1]; simp) (by rw [e1]; simp) n1
      refine ⟨ρ, r1, ?_⟩
      rw [r2, e1, Sym2.eq_swap (a := d) (b := b)]
      congr 1
      ext z
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact h2
        · exact absurd h2 h3
      · rintro ⟨h2, h3⟩
        refine ⟨Or.inl ⟨h2, h3⟩, ?_⟩
        rintro (h4 | h4)
        · exact nad (h4 ▸ h2)
        · rw [Sym2.eq_swap] at h4; exact nbc (h4 ▸ h2)
    · -- antiparallel arcs
      refine ⟨τ * swap a d, good_mul_swap h ?_ ?_ ?_ ?_, ?_⟩
      · rw [h1]; exact fun e => nac (mem_edges.mpr (Or.inr e))
      · rw [hab]; exact fun e => nbd (mem_edges.mpr (Or.inl e))
      · rw [h1]; exact hac.symm
      · rw [hab]; exact hbd
      · rw [edges_mul_swap h, hab, h1, Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := d) (b := b)]
  rcases mem_edges.mp hab with h1 | h1
  · exact key h1 hcd hs hac hbd had hbc nac nbd nad nbc
  · obtain ⟨ρ, r1, r2⟩ := key (d := c) h1 (Sym2.eq_swap ▸ hcd)
      ((sameCycle_of_edge hab).symm.trans (hs.trans (sameCycle_of_edge hcd))) hbd hac hbc had
      nbd nac nbc nad
    refine ⟨ρ, r1, ?_⟩
    rw [r2, Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := c),
      Finset.pair_comm s(b, d)]

end
end CubeCount
