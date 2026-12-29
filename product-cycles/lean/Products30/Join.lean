import Products30.Ladder

/-!
# Joining all cycles

`join_copies` joins, for every cycle of `σ`, the copies over all vertices of `R` to one cycle which
keeps the rungs over the edge `u v`. `join_all` then joins everything along edges of the graph `B`.
-/

namespace ProductCycles
open Finset Equiv Equiv.Perm SimpleGraph

theorem half_free {Z : Type*} [Fintype Z] [DecidableEq Z] {σ : Perm Z} {M : Z → Prop}
    [DecidablePred M] (hM : ∀ z, M z → ¬ M (σ z)) (x : Z) :
    #{y | σ.SameCycle x y} ≤ 2 * #{y | σ.SameCycle x y ∧ ¬ M (σ y)} := by
  have h1 : #{y | σ.SameCycle x y} = #{y | σ.SameCycle x y ∧ M (σ y)} +
      #{y | σ.SameCycle x y ∧ ¬ M (σ y)} := by
    rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
  have h2 : #{y | σ.SameCycle x y ∧ M (σ y)} ≤ #{y | σ.SameCycle x y ∧ ¬ M (σ y)} := by
    refine card_le_card_of_injOn σ (fun y hy => ?_) σ.injective.injOn
    have hy := (mem_filter.1 hy).2
    exact mem_filter.2 ⟨mem_univ _, sameCycle_apply_right.2 hy.1, hM _ hy.2⟩
  omega

theorem join_copies {Z R Q : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
    {Γ : SimpleGraph Z} {G : SimpleGraph R} {σ : Perm Z} (hσ : ∀ z, Γ.Adj z (σ z))
    {M : Z → Prop} [DecidablePred M] (hM : ∀ z, M z → ¬ M (σ z))
    (h3 : ∀ z, M z ∨ M (σ z) ∨ M (σ (σ z))) {u v w : R} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) {par : R → R} {rank : R → ℕ}
    (hpar : ∀ r, r ≠ u → r ≠ v → r ≠ w →
      par r ≠ u ∧ par r ≠ v ∧ G.Adj (par r) r ∧ rank (par r) < rank r)
    (h2 : ∀ z, 3 ≤ #{y | σ.SameCycle z y})
    (hlong : ∀ z, 2 * Fintype.card R ≤ #{y | σ.SameCycle z y}) (f : Z → Q)
    (hf : ∀ z, f (σ z) = f z) :
    ∃ τ : Perm (Z × R), (∀ x, (Γ □ G).Adj x (τ x)) ∧
      (∀ z z' r r', σ.SameCycle z z' → τ.SameCycle (z, r) (z', r')) ∧
      (∀ z, M z ∨ M (σ.symm z) → Link τ (z, u) (z, v)) ∧ ∀ x, f (τ x).1 = f x.1 := by
  classical
  let ρ := ladder hM huv.ne huw.ne hvw
  let C := Quotient (SameCycle.setoid σ)
  let cl : Z → C := fun x => Quotient.mk _ x
  have hcl : ∀ x y, cl x = cl y ↔ σ.SameCycle x y := fun x y => Quotient.eq
  have hclσ : ∀ x, cl (σ x) = cl x := fun x => (hcl _ _).2 (sameCycle_apply_self σ x).symm
  have hz : ∀ c : C, ∃ ζ : R → Z, Function.Injective ζ ∧ ∀ r, cl (ζ r) = c ∧ ¬ M (σ (ζ r)) := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have h1 : Fintype.card R ≤ Fintype.card
        ({y ∈ (univ : Finset Z) | σ.SameCycle x y ∧ ¬ M (σ y)} : Finset Z) := by
      rw [Fintype.card_coe]
      have := half_free hM x
      have := hlong x
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h1
    refine ⟨fun r => (e r).1, Subtype.val_injective.comp e.injective, fun r => ?_⟩
    have := (mem_filter.1 (e r).2).2
    exact ⟨(hcl _ _).2 this.1.symm, this.2⟩
  choose ζ z1 z2 using hz
  have h4 : ∀ x, σ (σ x) ≠ x := fun x => three_le_cycle (h2 x)
  let g : R → R := fun r => if r = u ∨ r = v then w else r
  have hg : ∀ r, r ≠ u → r ≠ v → g r = r := fun r h1 h2 => by simp [g, h1, h2]
  have hgρ : ∀ x, g (ρ x).2 = g x.2 := by
    rintro ⟨z, r⟩
    have gu : g u = w := by simp [g]
    have gv : g v = w := by simp [g]
    have gw : g w = w := by simp [g]
    by_cases e1 : r = v
    · subst e1; simp only [ρ]; rw [ladder_v]; split_ifs <;> simp [gu, gv]
    by_cases e2 : r = u
    · subst e2; simp only [ρ]; rw [ladder_u]; split_ifs <;> simp [gu, gv, gw]
    by_cases e3 : r = w
    · subst e3; simp only [ρ]; rw [ladder_w]; split_ifs <;> simp [gu, gw]
    · simp only [ρ]; rw [ladder_other _ _ _ _ _ e2 e1 e3]
  have hlink : ∀ c r r', r' ≠ u → r' ≠ v → Link ρ (ζ c r, r') (σ (ζ c r), r') := by
    intro c r r' h1 h2
    left
    by_cases h3 : r' = w
    · subst h3; simp only [ρ]; rw [ladder_w, ite_eq_right (z2 c r).2]
    · exact ladder_other _ _ _ _ _ h1 h2 h3
  let S : Finset (C × R) := univ.filter fun i => i.2 ≠ u ∧ i.2 ≠ v ∧ i.2 ≠ w
  have hS : ∀ i ∈ S, i.2 ≠ u ∧ i.2 ≠ v ∧ i.2 ≠ w := fun i hi => (mem_filter.1 hi).2
  have hP := fun i hi => hpar i.2 (hS i hi).1 (hS i hi).2.1 (hS i hi).2.2
  have hzz : ∀ (i j : C × R) (p q : R), s((ζ i.1 i.2, p), (σ (ζ i.1 i.2), p)) =
      s((ζ j.1 j.2, q), (σ (ζ j.1 j.2), q)) → i = j := by
    intro i j p q e
    have e2 : ζ i.1 i.2 = ζ j.1 j.2 := by
      refine link_injective (h4 _) ?_
      have := congrArg (Sym2.map Prod.fst) e
      simpa using this
    have e3 : i.1 = j.1 := by rw [← (z2 i.1 i.2).1, e2, (z2 _ _).1]
    rw [e3] at e2
    exact Prod.ext e3 (z1 _ e2)
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := splice_all (A := (Γ □ G).Adj) (fun _ _ h => h.symm) (σ := ρ)
    (ladder_adj hM huv.ne huw.ne hvw hσ huv huw) (fun x => (cl x.1, g x.2))
    (fun x => Prod.ext (ladder_const hM huv.ne huw.ne hvw hclσ x) (hgρ x)) (fun i => rank i.2)
    (fun i => (ζ i.1 i.2, par i.2)) (fun i => (σ (ζ i.1 i.2), par i.2))
    (fun i => (ζ i.1 i.2, i.2)) (fun i => (σ (ζ i.1 i.2), i.2))
    (fun x => f x.1) (ladder_const hM huv.ne huw.ne hvw hf) S
    (fun i hi => Prod.ext (z2 _ _).1 (hg _ (hS i hi).1 (hS i hi).2.1))
    (fun i hi => hlink _ _ _ (hP i hi).1 (hP i hi).2.1)
    (fun i hi => hlink _ _ _ (hS i hi).1 (hS i hi).2.1)
    (fun i hi => boxProd_adj_right.2 (hP i hi).2.2.1)
    (fun i hi => boxProd_adj_right.2 (hP i hi).2.2.1)
    (fun i hi => by simp only [hg _ (hP i hi).1 (hP i hi).2.1]; exact (hP i hi).2.2.2)
    (fun i _ j _ hij e => hij (hzz i j _ _ e)) (fun i _ j _ hij e => hij (hzz i j _ _ e))
    (fun i _ => rfl)
  have conn := fun z z' hz => ladder_connected hM huv.ne huw.ne hvw h3 (z := z) (z' := z') hz
  refine ⟨τ, t1, ?_, fun z hz => ?_, t5⟩
  · have key : ∀ d r, rank r = d → ∀ z, τ.SameCycle (z, r) (z, w) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hr z
        by_cases h : r = u ∨ r = v ∨ r = w
        · exact t2 _ _ ((conn z z (SameCycle.refl _ _)).1 r w h (by simp))
        · push Not at h
          obtain ⟨p1, p2, p3, p4⟩ := hpar r h.1 h.2.1 h.2.2
          have h1 := t3 (cl z, r) (mem_filter.2 ⟨mem_univ _, h⟩)
          have h2 : σ.SameCycle z (ζ (cl z) r) := ((hcl _ _).1 (z2 _ _).1).symm
          have h5 := ih _ (hr ▸ p4) (par r) rfl z
          refine (t2 _ _ ((conn _ _ h2).2 r h.1 h.2.1 h.2.2)).trans (h1.symm.trans (.trans ?_ h5))
          by_cases hw : par r = w
          · rw [hw]; exact t2 _ _ ((conn _ _ h2.symm).1 w w (by simp) (by simp))
          · exact t2 _ _ ((conn _ _ h2.symm).2 _ p1 p2 hw)
    intro z z' r r' h
    exact (key _ r rfl z).trans ((t2 _ _ ((conn _ _ h).1 w w (by simp) (by simp))).trans
      (key _ r' rfl z').symm)
  · refine t4 _ _ (ladder_rung hM huv.ne huw.ne hvw hz) fun i hi => ⟨fun e => ?_, fun e => ?_⟩
    · have := (hP i hi)
      rcases Sym2.eq_iff.1 e with ⟨e, _⟩ | ⟨e, _⟩
      · exact this.1 (congrArg Prod.snd e).symm
      · exact this.1 (congrArg Prod.snd e).symm
    · have := (hS i hi)
      rcases Sym2.eq_iff.1 e with ⟨e, _⟩ | ⟨e, _⟩
      · exact this.1 (congrArg Prod.snd e).symm
      · exact this.1 (congrArg Prod.snd e).symm

/-- All cycles are joined. `col` is a proper colouring of the edges of `B`, and the colours are
embedded in `P` with one point `o` left over. -/
theorem join_all {X P R K : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] {B : SimpleGraph X} {H : SimpleGraph P} {G : SimpleGraph R}
    (hB : B.Connected) {π : Perm X} {σ : Perm (X × P)} (hσ : ∀ z, (B □ H).Adj z (σ z))
    (s1 : ∀ x x' p p', π.SameCycle x x' → σ.SameCycle (x, p) (x', p'))
    (s2 : ∀ z, π.SameCycle z.1 (σ z).1) {u v w : R} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) {par : R → R} {rank : R → ℕ}
    (hpar : ∀ r, r ≠ u → r ≠ v → r ≠ w →
      par r ≠ u ∧ par r ≠ v ∧ G.Adj (par r) r ∧ rank (par r) < rank r)
    (hP : 2 * Fintype.card R ≤ Fintype.card P) (col : X → X → K)
    (col1 : ∀ x y, col x y = col y x)
    (col2 : ∀ x y z, B.Adj x y → B.Adj x z → col x y = col x z → y = z)
    (ψ : K → P) (hψ : Function.Injective ψ) (o : P) (ho : ∀ k, ψ k ≠ o) :
    ∃ (v : (X × P) × R) (p : ((B □ H) □ G).Walk v v), p.IsHamiltonianCycle := by
  classical
  have cR : 3 ≤ Fintype.card R := by
    have : #{u, v, w} ≤ Fintype.card R := card_le_univ _
    rwa [card_insert_of_notMem (by simp [huv.ne, huw.ne]), card_insert_of_notMem (by simp [hvw]),
      card_singleton] at this
  have long : ∀ z : X × P, Fintype.card P ≤ #{y | σ.SameCycle z y} := by
    intro z
    have : Fintype.card P = #(univ.map ⟨fun p : P => (z.1, p), Prod.mk_right_injective _⟩) := by
      rw [card_map, card_univ]
    rw [this]
    refine card_le_card fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := mem_map.1 hy
    exact mem_filter.2 ⟨mem_univ _, s1 z.1 z.1 z.2 p (SameCycle.refl _ _)⟩
  let Q := Quotient (SameCycle.setoid π)
  let cl : X → Q := fun x => Quotient.mk _ x
  have hcl : ∀ x y, cl x = cl y ↔ π.SameCycle x y := fun x y => Quotient.eq
  have hclσ : ∀ z, cl (σ z).1 = cl z.1 := fun z => (hcl _ _).2 (s2 z).symm
  have hout : ∀ x, π.SameCycle x (cl x).out := fun x =>
    (hcl _ _).1 (Quotient.out_eq (cl x)).symm
  -- the ladder starts at a point over `o`
  have hconst : ∀ z z', σ.SameCycle z z' → cl z.1 = cl z'.1 := fun z z' h =>
    (sameCycle_const (f := fun z : X × P => cl z.1) hclσ h).symm
  obtain ⟨idx, i1, i2⟩ := exists_index σ (fun z => ((cl z.1).out, o))
    (fun z => s1 _ _ _ _ (hout _)) (fun z z' h => by simp only [hconst z z' h])
  let M : X × P → Prop := fun z => idx z % 2 = 1
  have hM : ∀ z, M z → ¬ M (σ z) := fun z h h' => by
    have := i1 z
    simp only [M] at h h'
    omega
  have h3 : ∀ z, M z ∨ M (σ z) ∨ M (σ (σ z)) := by
    intro z
    by_contra! h
    simp only [M] at h
    have a1 := i1 z
    have a2 := i1 (σ z)
    have b1 := i2 (σ z) (by omega)
    have b2 := i2 (σ (σ z)) (by omega)
    have : σ (σ z) = σ z := by
      rw [b2, ← hconst _ _ (sameCycle_apply_self σ (σ z)), ← b1]
    exact (hσ (σ z)).ne this.symm
  have hrung : ∀ x k, M (x, ψ k) ∨ M (σ.symm (x, ψ k)) := by
    intro x k
    by_contra! h
    simp only [M] at h
    have a1 := i1 (σ.symm (x, ψ k))
    rw [apply_symm_apply] at a1
    have := i2 (x, ψ k) (by omega)
    exact ho k (congrArg Prod.snd this)
  obtain ⟨τ, t1, t2, t3, t4⟩ := join_copies hσ hM h3 huv huw hvw hpar
    (fun z => by have := long z; omega) (fun z => by have := long z; omega) (fun z => cl z.1) hclσ
  -- the contracted graph
  let K' : SimpleGraph Q := .fromRel fun c c' => ∃ x x', cl x = c ∧ cl x' = c' ∧ B.Adj x x'
  have hK : K'.Connected := by
    obtain ⟨x0⟩ := hB.nonempty
    have : Nonempty Q := ⟨cl x0⟩
    refine ⟨fun c c' => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨x', rfl⟩ := Quotient.exists_rep c'
    obtain ⟨p⟩ := hB x x'
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c h q ih =>
      refine Reachable.trans ?_ ih
      by_cases e : cl a = cl b
      · change K'.Reachable (cl a) (cl b); rw [e]
      · exact Adj.reachable ((fromRel_adj _ _ _).2 ⟨e, Or.inl ⟨a, b, rfl, rfl, h⟩⟩)
  obtain ⟨x0⟩ := hB.nonempty
  obtain ⟨up, hup⟩ := exists_parent hK (cl x0)
  have he : ∀ c, ∃ x x', c ≠ cl x0 → cl x = up c ∧ cl x' = c ∧ B.Adj x x' := by
    intro c
    by_cases hc : c = cl x0
    · exact ⟨x0, x0, fun h => absurd hc h⟩
    · rcases ((fromRel_adj _ _ _).1 (hup c hc).1).2 with ⟨x, x', h1, h2, h3⟩ | ⟨x, x', h1, h2, h3⟩
      · exact ⟨x, x', fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨x', x, fun _ => ⟨h2, h1, h3.symm⟩⟩
  choose e e' he using he
  let y : Q → P := fun c => ψ (col (e c) (e' c))
  let S : Finset Q := univ.erase (cl x0)
  have hS : ∀ c ∈ S, c ≠ cl x0 := fun c hc => ne_of_mem_erase hc
  have fst_eq : ∀ a b : X × P, s((a, u), (a, v)) = s((b, u), (b, v)) → a = b := fun a b h => by
    rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Prod.fst h
  obtain ⟨κ, k1, k2, k3, -, -⟩ := splice_all (A := ((B □ H) □ G).Adj) (fun _ _ h => h.symm)
    (σ := τ) t1 (fun x => cl x.1.1) t4 (K'.dist (cl x0))
    (fun c => ((e c, y c), u)) (fun c => ((e c, y c), v))
    (fun c => ((e' c, y c), u)) (fun c => ((e' c, y c), v)) (fun _ => ()) (fun _ => rfl) S
    (fun c hc => (he c (hS c hc)).2.1) (fun c _ => t3 _ (hrung _ _)) (fun c _ => t3 _ (hrung _ _))
    (fun c hc => boxProd_adj_left.2 (boxProd_adj_left.2 (he c (hS c hc)).2.2))
    (fun c hc => boxProd_adj_left.2 (boxProd_adj_left.2 (he c (hS c hc)).2.2))
    (fun c hc => by simp only [(he c (hS c hc)).1]; exact (hup c (hS c hc)).2)
    (fun c hc d hd hcd h => by
      have h1 := fst_eq _ _ h
      have h2 : e c = e d := congrArg Prod.fst h1
      have h4 := hψ (congrArg Prod.snd h1)
      have a1 := (he c (hS c hc)).2.2
      have a2 := (he d (hS d hd)).2.2
      rw [h2] at h4 a1
      have := col2 _ _ _ a1 a2 h4
      exact hcd (by rw [← (he c (hS c hc)).2.1, this, (he d (hS d hd)).2.1]))
    (fun c hc d hd hcd h => by
      have h1 := fst_eq _ _ h
      have h2 : e c = e' d := congrArg Prod.fst h1
      have h4 := hψ (congrArg Prod.snd h1)
      have a1 := (he c (hS c hc)).2.2
      have a2 := (he d (hS d hd)).2.2.symm
      rw [col1 (e d), h2] at h4
      rw [h2] at a1
      have h5 := col2 _ _ _ a1 a2 h4
      have b1 : up c = d := by rw [← (he c (hS c hc)).1, h2, (he d (hS d hd)).2.1]
      have b2 : up d = c := by rw [← (he d (hS d hd)).1, ← h5, (he c (hS c hc)).2.1]
      have r1 := (hup c (hS c hc)).2
      have r2 := (hup d (hS d hd)).2
      rw [b1] at r1; rw [b2] at r2; omega) (fun _ _ => rfl)
  have one : ∀ x x' : X, cl x = cl x' → ∀ p p' r r', κ.SameCycle ((x, p), r) ((x', p'), r') :=
    fun x x' h p p' r r' => k2 _ _ (t2 _ _ _ _ (s1 _ _ _ _ ((hcl _ _).1 h)))
  have key : ∀ d x, K'.dist (cl x0) (cl x) = d → ∀ p r, κ.SameCycle ((x, p), r) ((x0, o), u) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hx p r
      by_cases hc : cl x = cl x0
      · exact one _ _ hc _ _ _ _
      · have h1 := k3 (cl x) (mem_erase.2 ⟨hc, mem_univ _⟩)
        obtain ⟨g1, g2, g3⟩ := he (cl x) hc
        refine (one _ _ g2.symm _ _ _ _).trans (h1.symm.trans (ih _ ?_ (e (cl x)) rfl _ _))
        rw [g1, ← hx]; exact (hup _ hc).2
  refine hamilton_of_perm ?_ k1 fun a b =>
    (key _ a.1.1 rfl a.1.2 a.2).trans (key _ b.1.1 rfl b.1.2 b.2).symm
  have : Nonempty (X × P) := ⟨(x0, o)⟩
  rw [Fintype.card_prod]
  exact cR.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)

end ProductCycles
