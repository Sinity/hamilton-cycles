import Products30.LemmaTree
import Products30.LongCover
import Products30.Join
import Products30.Products
import Products30.Covers

/-!
# Upper bound of Theorem 1.1 (`MainBounds` and `MainAsymptotics`)
-/

namespace ProductCycles
open Finset SimpleGraph Equiv
open scoped Classical

/-- Adding a connected factor of size at most `|V(X)|` preserves `HasHamiltonCycle` (when `|V(X)| ≥ 3`). -/
theorem HasHamiltonCycle.prod_connected {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {G : SimpleGraph X} {H : SimpleGraph Y}
    (hG : HasHamiltonCycle G) (hH : H.Connected) (h3 : 3 ≤ Fintype.card X)
    (hle : Fintype.card Y ≤ Fintype.card X) : HasHamiltonCycle (G □ H) := by
  obtain ⟨v₀, p, hp⟩ := hG
  -- Extract the cycle permutation π from the Hamiltonian cycle p
  let N := Fintype.card X
  have hp_len : p.length = N := hp.length_eq
  have hbij : Function.Bijective (fun k : Fin N => p.getVert k.1) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [N]⟩
    intro a b hab
    have hnd : p.support.tail.Nodup := hp.support_nodup
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    have hget : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ N), p.support.tail[k - 1]'(by
        rw [List.length_tail, Walk.length_support, hp_len]; omega) = p.getVert k := by
      intro k hk1 hkN
      rw [List.getElem_tail]
      have h1 : p.getVert k = p.support[k]'(by rw [Walk.length_support, hp_len]; omega) :=
        Walk.getVert_eq_support_getElem p (by omega)
      rw [h1]
      congr 1; omega
    have hlt : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ N → p.getVert i ≠ p.getVert j := by
      intro i j hi hij hj heq
      rw [← hget i hi (by omega), ← hget j (by omega) hj] at heq
      have := (List.Nodup.getElem_inj_iff hnd).1 heq
      omega
    by_cases ha0 : a.1 = 0
    · have hb1 : 1 ≤ b.1 := by omega
      have h0N : p.getVert 0 = p.getVert N := by
        rw [Walk.getVert_zero, ← hp_len, Walk.getVert_length]
      have haN : p.getVert a.1 = p.getVert N := by rw [ha0, h0N]
      exact hlt b.1 N hb1 b.2 le_rfl (hab.symm.trans haN)
    · by_cases hb0 : b.1 = 0
      · have ha1 : 1 ≤ a.1 := by omega
        have h0N : p.getVert 0 = p.getVert N := by
          rw [Walk.getVert_zero, ← hp_len, Walk.getVert_length]
        have hbN : p.getVert b.1 = p.getVert N := by rw [hb0, h0N]
        exact hlt a.1 N ha1 a.2 le_rfl (hab.trans hbN)
      · rcases lt_or_gt_of_ne hne' with h | h
        · exact hlt a.1 b.1 (by omega) h (by omega) hab
        · exact hlt b.1 a.1 (by omega) h (by omega) hab.symm
  let eX : Fin N ≃ X := Equiv.ofBijective (fun k : Fin N => p.getVert k.1) hbij
  let rot : Perm (Fin N) :=
    ⟨fun k => ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩,
     fun k => ⟨(k.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩,
     fun k => Fin.ext (by
       dsimp only
       have hk := k.2
       by_cases h : k.1 + 1 < N
       · rw [Nat.mod_eq_of_lt h, show k.1 + 1 + N - 1 = k.1 + N by omega,
             Nat.add_mod_right, Nat.mod_eq_of_lt hk]
       · have heq : k.1 + 1 = N := by omega
         rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega),
     fun k => Fin.ext (by
       dsimp only
       have hk := k.2
       by_cases h : k.1 = 0
       · have hmod : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
         rw [h, zero_add, hmod, show N - 1 + 1 = N by omega, Nat.mod_self]
       · have hmod : (k.1 - 1) % N = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
         rw [show k.1 + N - 1 = (k.1 - 1) + N by omega, Nat.add_mod_right,
             hmod, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk])⟩
  let π : Perm X := (eX.symm.trans rot).trans eX
  have hπ_adj : ∀ x, G.Adj x (π x) := by
    intro x
    obtain ⟨k, rfl⟩ := eX.surjective x
    have h1 : π (eX k) = eX (rot k) := by simp [π]
    rw [h1]
    change G.Adj (p.getVert k.1) (p.getVert ((k.1 + 1) % N))
    by_cases hlt : k.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hlt]
      exact p.adj_getVert_succ (by omega)
    · have hk : k.1 + 1 = N := by omega
      have h0 : p.getVert 0 = p.getVert (k.1 + 1) := by
        rw [Walk.getVert_zero, show k.1 + 1 = p.length by omega, Walk.getVert_length]
      rw [hk, Nat.mod_self, h0]
      exact p.adj_getVert_succ (by omega)
  have hπ_same : ∀ x y, π.SameCycle x y := by
    intro x y
    obtain ⟨a, rfl⟩ := eX.surjective x
    obtain ⟨b, rfl⟩ := eX.surjective y
    have hpow : ∀ t : ℕ, ∀ k : Fin N, (rot ^ t) k = ⟨(k.1 + t) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro t; induction t with
      | zero => intro k; ext; simp [Nat.mod_eq_of_lt k.2]
      | succ t ih =>
        intro k
        rw [pow_succ', Perm.mul_apply, ih]
        ext; simp [rot, Nat.add_assoc]
    refine ⟨((b.1 + N - a.1) % N : ℕ), ?_⟩
    rw [zpow_natCast]
    have hconj : ∀ t : ℕ, (π ^ t) (eX a) = eX ((rot ^ t) a) := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; simp [π]
    rw [hconj, hpow]
    congr 1; ext
    have ha := a.2; have hb := b.2
    simp only [Nat.add_mod_mod]
    rw [show a.1 + (b.1 + N - a.1) = b.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  -- Pick a spanning tree T ≤ H
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  have hT_deg : ∀ y : Y, T.degree y ≤ N := fun y =>
    (T.degree_lt_card_verts y).le.trans hle
  have hπ_long : ∀ x : X, N ≤ #{y | π.SameCycle x y} := fun x => by
    have : (univ.filter fun y => π.SameCycle x y) = univ := by ext y; simp [hπ_same x y]
    rw [this, card_univ]
  obtain ⟨τ, hτ_adj, hτ_s1, -⟩ := product_with_tree hT.1 h3 hT_deg hπ_adj hπ_long
  refine hamilton_of_perm (Γ := G □ H) ?_ (fun w => boxProd_mono le_rfl hTH (hτ_adj w)) ?_
  · rw [Fintype.card_prod]
    have hY : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.2 hH.nonempty
    nlinarith
  · intro ⟨x1, y1⟩ ⟨x2, y2⟩
    exact hτ_s1 x1 x2 y1 y2 (hπ_same x1 x2)

/-- Adding `t` extra connected factors of order `≤ m` to a graph with a Hamilton cycle and
`≥ m` vertices preserves `HasHamiltonCycle`. -/
theorem HasHamiltonCycle.prod_boxPi {m : ℕ} (hm : 3 ≤ m) {X : Type} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (hG : HasHamiltonCycle G) (hX : m ≤ Fintype.card X)
    (t : ℕ) (V : Fin t → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, SimpleGraph (V i)) (hH : ∀ i, (H i).Connected ∧ Fintype.card (V i) ≤ m) :
    HasHamiltonCycle (G □ boxPi H) := by
  induction t generalizing X with
  | zero =>
    have : Unique (∀ i : Fin 0, V i) := inferInstance
    let e : G ≃g G □ boxPi H :=
      { toFun := fun x => (x, default)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, y⟩ => Prod.ext rfl (Subsingleton.elim _ _)
        map_rel_iff' := by
          intro x y
          change (G □ boxPi H).Adj (x, default) (y, default) ↔ G.Adj x y
          simp [boxProd_adj] }
    exact hG.iso e
  | succ t ih =>
    have h0 : HasHamiltonCycle (G □ H 0) :=
      hG.prod_connected (hH 0).1 (by omega) ((hH 0).2.trans hX)
    have hX' : m ≤ Fintype.card (X × V 0) := by
      rw [Fintype.card_prod]
      have : 1 ≤ Fintype.card (V 0) := Fintype.card_pos_iff.2 (hH 0).1.nonempty
      nlinarith
    have hrec := ih h0 hX' (fun i => V i.succ) (fun i => H i.succ) (fun i => hH i.succ)
    exact hrec.iso ((boxProdAssoc _ _ _).trans (boxProdCongr Iso.refl (boxPiSucc H).symm))

end ProductCycles
