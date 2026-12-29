import Products30.Statement
import Products30.Bp

/-!
# Products of families of graphs

Isomorphisms that split a product, connectedness, colourings of the edges, and the shape of the last
three factors.
-/

namespace ProductCycles
open Finset Equiv SimpleGraph

/-- Renaming the factors. -/
def boxPiCongr {ι κ : Type*} {V : κ → Type*} (G : ∀ k, SimpleGraph (V k)) (e : ι ≃ κ) :
    boxPi G ≃g boxPi (fun i => G (e i)) where
  toEquiv := (Equiv.piCongrLeft V e).symm
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨i, h1, h2⟩
      refine ⟨e i, h1, fun k hk => ?_⟩
      obtain ⟨j, rfl⟩ := e.surjective k
      exact h2 j fun h => hk (by rw [h])
    · rintro ⟨k, h1, h2⟩
      obtain ⟨i, rfl⟩ := e.surjective k
      exact ⟨i, h1, fun j hj => h2 (e j) fun h => hj (e.injective h)⟩

/-- Splitting a family into two. -/
def boxPiSum {ι κ : Type*} {V : ι ⊕ κ → Type*} (G : ∀ k, SimpleGraph (V k)) :
    boxPi G ≃g boxPi (fun i => G (.inl i)) □ boxPi (fun j => G (.inr j)) where
  toEquiv := Equiv.sumPiEquivProdPi V
  map_rel_iff' := by
    intro x y
    rw [boxProd_adj]
    constructor
    · rintro (⟨⟨i, h1, h2⟩, h3⟩ | ⟨⟨i, h1, h2⟩, h3⟩)
      · refine ⟨.inl i, h1, ?_⟩
        rintro (j | j) hj
        · exact h2 j (fun h => hj (by rw [h]))
        · exact congrFun h3 j
      · refine ⟨.inr i, h1, ?_⟩
        rintro (j | j) hj
        · exact congrFun h3 j
        · exact h2 j (fun h => hj (by rw [h]))
    · rintro ⟨i | i, h1, h2⟩
      · exact Or.inl ⟨⟨i, h1, fun j hj => h2 (.inl j) (by simpa using hj)⟩,
          funext fun j => h2 (.inr j) (by simp)⟩
      · exact Or.inr ⟨⟨i, h1, fun j hj => h2 (.inr j) (by simpa using hj)⟩,
          funext fun j => h2 (.inl j) (by simp)⟩

/-- A family with one member. -/
def boxPiUnique {ι : Type*} [Unique ι] {V : ι → Type*} (G : ∀ k, SimpleGraph (V k)) :
    boxPi G ≃g G default where
  toEquiv := Equiv.piUnique V
  map_rel_iff' := by
    intro x y
    constructor
    · exact fun h => ⟨default, h, fun j hj => absurd (Subsingleton.elim _ _) hj⟩
    · rintro ⟨i, h, -⟩
      obtain rfl : i = default := Subsingleton.elim _ _
      exact h

/-- Isomorphic factors. -/
def boxProdCongr {A A' B B' : Type*} {G : SimpleGraph A} {G' : SimpleGraph A'}
    {H : SimpleGraph B} {H' : SimpleGraph B'} (e : G ≃g G') (f : H ≃g H') : G □ H ≃g G' □ H' where
  toEquiv := Equiv.prodCongr e.toEquiv f.toEquiv
  map_rel_iff' := by
    intro x y
    simp [boxProd_adj, Iso.map_adj_iff]

/-- The first factor and the others. -/
def boxPiSucc {k : ℕ} {V : Fin (k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) :
    boxPi G ≃g G 0 □ boxPi (fun i : Fin k => G i.succ) where
  toEquiv := (Fin.consEquiv V).symm
  map_rel_iff' := by
    intro x y
    rw [boxProd_adj]
    constructor
    · rintro (⟨h1, h3⟩ | ⟨⟨i, h1, h2⟩, h3⟩)
      · refine ⟨0, h1, fun j => Fin.cases (fun h => absurd rfl h) (fun j _ => congrFun h3 j) j⟩
      · refine ⟨i.succ, h1, fun j => Fin.cases (fun _ => h3) (fun j hj => h2 j ?_) j⟩
        exact fun h => hj (by rw [h])
    · rintro ⟨i, h1, h2⟩
      revert h1 h2
      refine Fin.cases (fun h1 h2 => ?_) (fun i h1 h2 => ?_) i
      · exact Or.inl ⟨h1, funext fun j => h2 j.succ (Fin.succ_ne_zero j)⟩
      · exact Or.inr ⟨⟨i, h1, fun j hj => h2 j.succ fun h => hj (Fin.succ_injective _ h)⟩,
          h2 0 (Fin.succ_ne_zero i).symm⟩

/-- Induction over the number of factors, for properties that respect isomorphisms. -/
theorem boxPi_induction (P : ∀ (_ : ℕ) {X : Type} [Fintype X] [DecidableEq X], SimpleGraph X → Prop)
    (iso : ∀ (k : ℕ) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {G : SimpleGraph X} {H : SimpleGraph Y}, (G ≃g H) → P k H → P k G)
    (zero : ∀ {X : Type} [Fintype X] [DecidableEq X] [Unique X] (G : SimpleGraph X), P 0 G)
    (A : ∀ {X : Type} [Fintype X] [DecidableEq X], SimpleGraph X → Prop)
    (step : ∀ (k : ℕ) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (G : SimpleGraph X) (H : SimpleGraph Y), A G → P k H → P (k + 1) (G □ H)) :
    ∀ (k : ℕ) (V : Fin k → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
      (G : ∀ i, SimpleGraph (V i)), (∀ i, A (G i)) → P k (boxPi G) := by
  intro k
  induction k with
  | zero => exact fun V _ _ G _ => zero _
  | succ k ih =>
    intro V _ _ G hG
    exact iso _ (boxPiSucc G) (step k _ _ (hG 0) (ih _ _ fun i => hG _))

theorem HasHamiltonCycle.iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) (h : HasHamiltonCycle G) :
    HasHamiltonCycle H := by
  obtain ⟨v, p, hp⟩ := h
  exact ⟨_, p.map e.toHom, hp.map (f := e.toHom) e.bijective⟩

theorem boxPi_connected (k : ℕ) (V : Fin k → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).Connected) : (boxPi G).Connected := by
  refine boxPi_induction (fun _ {X} _ _ G => G.Connected)
    (fun _ {X Y} _ _ _ _ {G H} e h => e.connected_iff.2 h) (fun {X} _ _ _ G => ?_)
    (fun {X} _ _ G => G.Connected) (fun _ {X Y} _ _ _ _ G H h1 h2 => h1.boxProd h2) k V G hG
  exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩

/-- A proper colouring of the edges with `k` colours. -/
def EdgeColours {X : Type*} (G : SimpleGraph X) (k : ℕ) : Prop :=
  ∃ col : X → X → Fin k, (∀ x y, col x y = col y x) ∧
    ∀ x y z, G.Adj x y → G.Adj x z → col x y = col x z → y = z

theorem EdgeColours.iso {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y} {k : ℕ} (e : G ≃g H)
    (h : EdgeColours H k) : EdgeColours G k := by
  obtain ⟨c, c1, c2⟩ := h
  exact ⟨fun x y => c (e x) (e y), fun x y => c1 _ _, fun x y z h1 h2 h3 =>
    e.injective (c2 _ _ _ (e.map_adj_iff.2 h1) (e.map_adj_iff.2 h2) h3)⟩

theorem EdgeColours.mono {X : Type*} {G : SimpleGraph X} {k l : ℕ} (hkl : k ≤ l)
    (h : EdgeColours G k) : EdgeColours G l := by
  obtain ⟨c, c1, c2⟩ := h
  exact ⟨fun x y => Fin.castLE hkl (c x y), fun x y => by simp only [c1 x y], fun x y z h1 h2 h3 =>
    c2 _ _ _ h1 h2 (Fin.castLE_injective hkl h3)⟩

theorem EdgeColours.prod {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y} {k l : ℕ}
    (h1 : EdgeColours G k) (h2 : EdgeColours H l) : EdgeColours (G □ H) (k + l) := by
  classical
  obtain ⟨c, c1, c2⟩ := h1
  obtain ⟨d, d1, d2⟩ := h2
  refine ⟨fun x y => if x.2 = y.2 then Fin.castAdd l (c x.1 y.1) else Fin.natAdd k (d x.2 y.2),
    fun x y => by simp only [eq_comm (a := x.2), c1 x.1, d1 x.2], ?_⟩
  rintro ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩ h1 h2 h3
  simp only [boxProd_adj] at h1 h2 h3
  rcases h1 with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases h2 with ⟨a2, rfl⟩ | ⟨a2, rfl⟩
  · simp only [ite_true] at h3
    rw [c2 _ _ _ a1 a2 (Fin.castAdd_injective _ _ h3)]
  · simp only [ite_true, a2.ne, ite_false] at h3
    exact absurd h3 (by simp [Fin.ext_iff]; omega)
  · simp only [ite_true, a1.ne, ite_false] at h3
    exact absurd h3 (by simp [Fin.ext_iff]; omega)
  · simp only [a1.ne, a2.ne, ite_false] at h3
    rw [d2 _ _ _ a1 a2 (Fin.natAdd_injective _ _ h3)]

theorem edgeColours_small {X : Type*} [Fintype X] (G : SimpleGraph X) :
    EdgeColours G (Fintype.card (Sym2 X)) := by
  classical
  refine ⟨fun x y => Fintype.equivFin _ s(x, y), fun x y => by simp only [Sym2.eq_swap (a := x)],
    fun x y z _ _ h => ?_⟩
  exact Sym2.congr_right.1 ((Fintype.equivFin _).injective h)

theorem card_sym2_le {X : Type*} [Fintype X] {m : ℕ} (h : Fintype.card X ≤ m) :
    Fintype.card (Sym2 X) ≤ m ^ 2 := by
  classical
  calc Fintype.card (Sym2 X) ≤ Fintype.card (X × X) := Fintype.card_le_of_surjective _ Sym2.mk_surjective
    _ ≤ m ^ 2 := by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul h h

theorem boxPi_edgeColours (m k : ℕ) (V : Fin k → Type) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, Fintype.card (V i) ≤ m) :
    EdgeColours (boxPi G) (k * m ^ 2 + 1) := by
  refine boxPi_induction (fun k {X} _ _ G => EdgeColours G (k * m ^ 2 + 1))
    (fun _ {X Y} _ _ _ _ {G H} e h => h.iso e) (fun {X} _ _ _ G => ?_)
    (fun {X} _ _ G => Fintype.card X ≤ m) (fun k {X Y} _ _ _ _ G H h1 h2 => ?_) k V G hG
  · exact ⟨fun _ _ => ⟨0, by omega⟩, fun _ _ => rfl, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · exact ((edgeColours_small G).prod h2).mono (by have := card_sym2_le h1; ring_nf; omega)

theorem boxPi_card (l k : ℕ) (V : Fin k → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hG : ∀ i, l ≤ Fintype.card (V i)) : l ^ k ≤ Fintype.card (∀ i, V i) := by
  rw [Fintype.card_pi]
  calc l ^ k = ∏ _i : Fin k, l := by simp
    _ ≤ _ := prod_le_prod fun i _ => hG i

theorem boxPi_card_le (m k : ℕ) (V : Fin k → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hG : ∀ i, Fintype.card (V i) ≤ m) : Fintype.card (∀ i, V i) ≤ m ^ k := by
  rw [Fintype.card_pi]
  calc _ ≤ ∏ _i : Fin k, m := prod_le_prod fun i _ => hG i
    _ = m ^ k := by simp

/-- What `join_all` needs from the last factors: a path `v u w`, and parents that lead every other
vertex to `w` and avoid `u` and `v`. -/
def Hub {R : Type*} (G : SimpleGraph R) : Prop :=
  ∃ (u v w : R) (par : R → R) (rank : R → ℕ), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
    ∀ r, r ≠ u → r ≠ v → r ≠ w → par r ≠ u ∧ par r ≠ v ∧ G.Adj (par r) r ∧ rank (par r) < rank r

theorem hub_prod {A B C : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} {G₃ : SimpleGraph C}
    (h1 : G₁.Connected) (h2 : G₂.Connected) (h3 : G₃.Connected) [Nontrivial A] [Nontrivial B]
    [Nontrivial C] : Hub (G₁ □ (G₂ □ G₃)) := by
  classical
  obtain ⟨a0⟩ := h1.nonempty
  obtain ⟨b0⟩ := h2.nonempty
  obtain ⟨c0⟩ := h3.nonempty
  obtain ⟨a1, ha⟩ := h1.preconnected.exists_adj_of_nontrivial a0
  obtain ⟨b1, hb⟩ := h2.preconnected.exists_adj_of_nontrivial b0
  obtain ⟨c1, hc⟩ := h3.preconnected.exists_adj_of_nontrivial c0
  set H := G₂ □ G₃ with hH
  set R := G₁ □ H with hR
  let q0 := (b0, c0)
  -- everything except `q0` is connected in the last two factors
  let H' : SimpleGraph (B × C) := .fromRel fun p q => H.Adj p q ∧ p ≠ q0 ∧ q ≠ q0
  have walk3 : ∀ (b : B) (c c' : C), b ≠ b0 → H'.Reachable (b, c) (b, c') := by
    intro b c c' h
    obtain ⟨p⟩ := h3 c c'
    induction p with
    | nil => exact Reachable.refl _
    | cons e q ih =>
      refine Reachable.trans (Adj.reachable ((fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩)) ih
      · simpa using e.ne
      · exact boxProd_adj_right.2 e
      · simp [q0, h]
      · simp [q0, h]
  have walk2 : ∀ (b b' : B) (c : C), c ≠ c0 → H'.Reachable (b, c) (b', c) := by
    intro b b' c h
    obtain ⟨p⟩ := h2 b b'
    induction p with
    | nil => exact Reachable.refl _
    | cons e q ih =>
      refine Reachable.trans (Adj.reachable ((fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩)) ih
      · simpa using e.ne
      · exact boxProd_adj_left.2 e
      · simp [q0, h]
      · simp [q0, h]
  have toq : ∀ q, q ≠ q0 → H'.Reachable q (b1, c1) := by
    rintro ⟨b, c⟩ hq
    by_cases h : b = b0
    · have hc' : c ≠ c0 := fun e => hq (by rw [h, e])
      exact (walk2 b b1 c hc').trans (walk3 b1 c c1 hb.ne.symm)
    · exact (walk3 b c c1 h).trans (walk2 b b1 c1 hc.ne.symm)
  let u := (a0, q0)
  let v := (a1, q0)
  let w := (a0, (b1, c0))
  let R' : SimpleGraph (A × (B × C)) := .fromRel fun p q =>
    R.Adj p q ∧ (p ≠ u ∧ p ≠ v) ∧ (q ≠ u ∧ q ≠ v)
  have lift1 : ∀ (a : A) (q q' : B × C), H'.Reachable q q' → R'.Reachable (a, q) (a, q') := by
    rintro a q q' ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | cons e q ih =>
      refine Reachable.trans (Adj.reachable ((fromRel_adj _ _ _).2 ⟨?_, ?_⟩)) ih
      · simpa using e.ne
      · rcases ((fromRel_adj _ _ _).1 e).2 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · exact Or.inl ⟨boxProd_adj_right.2 e1, by simp [u, v, e2], by simp [u, v, e3]⟩
        · exact Or.inr ⟨boxProd_adj_right.2 e1, by simp [u, v, e2], by simp [u, v, e3]⟩
  have q1 : (b1, c1) ≠ q0 := by simp [q0, hb.ne.symm]
  have lift2 : ∀ a a' : A, R'.Reachable (a, (b1, c1)) (a', (b1, c1)) := by
    intro a a'
    obtain ⟨p⟩ := h1 a a'
    induction p with
    | nil => exact Reachable.refl _
    | cons e q ih =>
      refine Reachable.trans (Adj.reachable ((fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩)) ih
      · simpa using e.ne
      · exact boxProd_adj_left.2 e
      · simp [u, v, q1]
      · simp [u, v, q1]
  have tow : ∀ r, r ≠ u → r ≠ v → R'.Reachable w r := by
    have hw : R'.Reachable w (a0, (b1, c1)) :=
      lift1 _ _ _ (toq (b1, c0) (by simp [q0, hb.ne.symm]))
    have main : ∀ a q, q ≠ q0 → R'.Reachable w (a, q) := fun a q hq =>
      hw.trans ((lift2 a0 a).trans (lift1 a _ _ (toq q hq)).symm)
    rintro ⟨a, q⟩ hu hv
    by_cases hq : q = q0
    · have hq' : (b1, c0) ≠ q0 := by simp [q0, hb.ne.symm]
      refine (main a (b1, c0) hq').trans (Adj.reachable ((fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨?_, ?_, hu, hv⟩⟩))
      · rw [hq]; simp [q0, hb.ne.symm]
      · rw [hq]; exact boxProd_adj_right.2 (boxProd_adj_left.2 hb.symm)
      · simp [u, v, hq']
    · exact main a q hq
  have step : ∀ r, r ≠ u → r ≠ v → r ≠ w → ∃ p, p ≠ u ∧ p ≠ v ∧ R.Adj p r ∧
      R'.dist w p < R'.dist w r := by
    intro r hu hv hw
    obtain ⟨p, hp⟩ := (tow r hu hv).symm.exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ s _ e q =>
      rcases ((fromRel_adj _ _ _).1 e).2 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · refine ⟨s, e3.1, e3.2, e1.symm, ?_⟩
        rw [dist_comm (u := w) (v := r), ← hp, Walk.length_cons, dist_comm]
        exact Nat.lt_succ_of_le (dist_le q)
      · refine ⟨s, e2.1, e2.2, e1, ?_⟩
        rw [dist_comm (u := w) (v := r), ← hp, Walk.length_cons, dist_comm]
        exact Nat.lt_succ_of_le (dist_le q)
  choose! par hpar using step
  exact ⟨u, v, w, par, R'.dist w, boxProd_adj_left.2 ha,
    boxProd_adj_right.2 (boxProd_adj_left.2 hb), by simp [v, w, ha.ne.symm], hpar⟩

theorem Hub.iso {R S : Type*} {G : SimpleGraph R} {H : SimpleGraph S} (e : G ≃g H) (h : Hub H) :
    Hub G := by
  obtain ⟨u, v, w, par, rank, h1, h2, h3, h4⟩ := h
  refine ⟨e.symm u, e.symm v, e.symm w, fun r => e.symm (par (e r)), fun r => rank (e r),
    e.symm.map_adj_iff.2 h1, e.symm.map_adj_iff.2 h2, fun h => h3 (e.symm.injective h),
    fun r a1 a2 a3 => ?_⟩
  have key : ∀ r s, r ≠ e.symm s → e r ≠ s := fun r s h h' => h (by rw [← h']; simp)
  obtain ⟨b1, b2, b3, b4⟩ := h4 (e r) (key _ _ a1) (key _ _ a2) (key _ _ a3)
  refine ⟨fun h => b1 (e.symm.injective h), fun h => b2 (e.symm.injective h), ?_, by simpa using b4⟩
  rw [← e.map_adj_iff]; simpa using b3

theorem hub_three (V : Fin 3 → Type) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hG : ∀ i, (G i).Connected) (h2 : ∀ i, 2 ≤ Fintype.card (V i)) : Hub (boxPi G) := by
  have : ∀ i, Nontrivial (V i) := fun i => Fintype.one_lt_card_iff_nontrivial.1 (h2 i)
  refine Hub.iso ((boxPiSucc G).trans (boxProdCongr Iso.refl
    ((boxPiSucc _).trans (boxProdCongr Iso.refl (boxPiUnique _))))) ?_
  exact hub_prod (hG _) (hG _) (hG _)

end ProductCycles
