import Mathlib

/-!
# A theorem of Win on spanning trees of small degree

If deleting any set `U` of vertices leaves at most `(k - 2) |U| + 1` components, then a connected
spanning subgraph of maximum degree at most `k` exists. Components are counted by functions that are
constant along the edges that avoid `U`.

Proof: choose a spanning subgraph `F` of maximum degree at most `k` with the fewest components, and
then with the fewest edges. A vertex is *free* if its degree can be made smaller than `k` by changes
in its own component of `F - U` only. Start with all vertices of degree `k` in `U`. An edge of the
graph between two components of `F - U` either joins two components of `F`, or allows us to free all
vertices of `U` on a path. Take the smallest `U`.
-/

set_option linter.unusedSectionVars false

namespace ProductCycles
namespace Win
open Finset SimpleGraph
open Classical

variable {V : Type*} [Fintype V]

/-- Neighbours. -/
noncomputable def nb (F : SimpleGraph V) (a : V) : Finset V := {b | F.Adj a b}
theorem mem_nb {F : SimpleGraph V} {a b : V} : b ∈ nb F a ↔ F.Adj a b := by simp [nb]

/-- Twice the number of edges. -/
noncomputable def total (F : SimpleGraph V) : ℕ := ∑ a, #(nb F a)

/-- `F` without the vertices of `U`. -/
def cut (F : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj a b := F.Adj a b ∧ a ∉ U ∧ b ∉ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The edges inside a set. -/
def res (F : SimpleGraph V) (X : V → Prop) : SimpleGraph V where
  Adj a b := F.Adj a b ∧ X a ∧ X b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem reach_mono {F F' : SimpleGraph V} (h : ∀ a b, F.Adj a b → F'.Reachable a b) {a b : V}
    (hab : F.Reachable a b) : F'.Reachable a b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact Reachable.refl _
  | cons e q ih => exact (h _ _ e).trans ih

/-- A property that is kept along edges is kept along walks. -/
theorem reach_ind {F : SimpleGraph V} (P : V → Prop) (h : ∀ a b, F.Adj a b → P a → P b) {a b : V}
    (hab : F.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons e q ih => exact ih (h _ _ e ha)

theorem cut_avoid {F : SimpleGraph V} {U : Finset V} {v a : V} (hv : v ∉ U)
    (h : (cut F U).Reachable v a) : a ∉ U :=
  reach_ind (F := cut F U) (fun a => a ∉ U) (fun _ _ e _ => e.2.2) h hv

/-- The component of `v` in `F - U` is connected inside itself. -/
theorem cut_res {F : SimpleGraph V} {U : Finset V} {v a b : V} (ha : (cut F U).Reachable v a)
    (hb : (cut F U).Reachable v b) :
    (res (cut F U) fun x => (cut F U).Reachable v x).Reachable a b := by
  have key : ∀ c, (cut F U).Reachable v c →
      (res (cut F U) fun x => (cut F U).Reachable v x).Reachable v c := by
    intro c hc
    have := reach_ind (F := cut F U) (fun c => (cut F U).Reachable v c ∧
      (res (cut F U) fun x => (cut F U).Reachable v x).Reachable v c) (fun a b e h =>
        ⟨h.1.trans e.reachable, h.2.trans (Adj.reachable ⟨e, h.1, h.1.trans e.reachable⟩)⟩) hc
      ⟨Reachable.refl _, Reachable.refl _⟩
    exact this.2
  exact (key a ha).symm.trans (key b hb)

/-- `F'` arises from `F` by changes inside the component of `v` in `F - U`, with no more edges, and
`v` has degree smaller than `k` there. -/
structure Free (G F : SimpleGraph V) (k : ℕ) (U : Finset V) (v : V) (F' : SimpleGraph V) : Prop where
  le : F' ≤ G
  deg : ∀ a, #(nb F' a) ≤ k
  low : #(nb F' v) < k
  tot : total F' ≤ total F
  same : ∀ a b, ¬ ((cut F U).Reachable v a ∧ (cut F U).Reachable v b) → (F'.Adj a b ↔ F.Adj a b)
  conn : ∀ a b, (cut F U).Reachable v a → (cut F U).Reachable v b →
    (res F' fun x => (cut F U).Reachable v x).Reachable a b

theorem Free.nb_eq {G F F' : SimpleGraph V} {k : ℕ} {U : Finset V} {v a : V}
    (h : Free G F k U v F') (ha : ¬ (cut F U).Reachable v a) : nb F' a = nb F a := by
  ext b; rw [mem_nb, mem_nb]; exact h.same a b fun e => ha e.1

/-- Outside the component the degrees agree, so inside it the total does not grow. -/
theorem Free.tot_in {G F F' : SimpleGraph V} {k : ℕ} {U : Finset V} {v : V}
    (h : Free G F k U v F') : ∑ a with (cut F U).Reachable v a, #(nb F' a) ≤
      ∑ a with (cut F U).Reachable v a, #(nb F a) := by
  have h1 := h.tot
  unfold total at h1
  have e : ∑ a with ¬ (cut F U).Reachable v a, #(nb F' a) =
      ∑ a with ¬ (cut F U).Reachable v a, #(nb F a) :=
    sum_congr rfl fun a ha => by rw [h.nb_eq (mem_filter.1 ha).2]
  rw [← sum_filter_add_sum_filter_not univ (fun a => (cut F U).Reachable v a),
    ← sum_filter_add_sum_filter_not univ (fun a => (cut F U).Reachable v a) (fun a => #(nb F a)),
    e] at h1
  omega

/-- A smaller set `U'` keeps free vertices free. -/
theorem Free.mono {G F F' : SimpleGraph V} {k : ℕ} {U U' : Finset V} {v : V}
    (h : Free G F k U v F') (hU : U' ⊆ U) : Free G F k U' v F' := by
  have hc : ∀ a b, (cut F U).Reachable a b → (cut F U').Reachable a b := fun a b hab =>
    reach_mono (F := cut F U) (F' := cut F U')
      (fun a b e => Adj.reachable ⟨e.1, fun h => e.2.1 (hU h), fun h => e.2.2 (hU h)⟩) hab
  refine ⟨h.le, h.deg, h.low, h.tot, fun a b hab => h.same a b fun e =>
    hab ⟨hc _ _ e.1, hc _ _ e.2⟩, fun a b ha hb => ?_⟩
  refine reach_mono (fun c d e => ?_) (cut_res ha hb)
  obtain ⟨⟨e1, -, -⟩, e2, e3⟩ := e
  by_cases hcd : (cut F U).Reachable v c ∧ (cut F U).Reachable v d
  · refine reach_mono (F := res F' fun x => (cut F U).Reachable v x)
      (F' := res F' fun x => (cut F U').Reachable v x)
      (fun x y e => Adj.reachable ⟨e.1, hc _ _ e.2.1, hc _ _ e.2.2⟩)
      (h.conn c d hcd.1 hcd.2)
  · exact Adj.reachable ⟨(h.same c d hcd).2 e1, e2, e3⟩

/-- Replace edges in two different components. -/
def comb (F F₁ F₂ : SimpleGraph V) (X Y : V → Prop) : SimpleGraph V where
  Adj a b := (X a ∧ X b ∧ F₁.Adj a b) ∨ (Y a ∧ Y b ∧ F₂.Adj a b) ∨
    (F.Adj a b ∧ ¬ (X a ∧ X b) ∧ ¬ (Y a ∧ Y b))
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, fun h => h2 h.symm, fun h => h3 h.symm⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩
    · exact h3.ne rfl
    · exact h3.ne rfl
    · exact h1.ne rfl⟩

/-- Exchange an edge `u x` for `v w`. -/
def swap (F : SimpleGraph V) (v w u x : V) (hvw : v ≠ w) : SimpleGraph V where
  Adj a b := (F.Adj a b ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = v)) ∧
    ¬ ((a = u ∧ b = x) ∨ (a = x ∧ b = u))
  symm := ⟨fun a b h => ⟨by rcases h.1 with h | h | h
                            · exact Or.inl h.symm
                            · exact Or.inr (Or.inr h.symm)
                            · exact Or.inr (Or.inl h.symm), fun h' => h.2 (by tauto)⟩⟩
  loopless := ⟨fun a h => by
    rcases h.1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.ne rfl
    · exact hvw (h1.symm.trans h2)
    · exact hvw (h2.symm.trans h1)⟩

theorem swap_deg {F : SimpleGraph V} {v w u x : V} (hvw : v ≠ w) (hux : F.Adj u x) (a : V) :
    #(nb (swap F v w u x hvw) a) + ((if a = u then 1 else 0) + if a = x then 1 else 0) ≤
      #(nb F a) + ((if a = v then 1 else 0) + if a = w then 1 else 0) := by
  have h1 : nb (swap F v w u x hvw) a ⊆ ((nb F a \ ((if a = u then {x} else ∅) ∪
      if a = x then {u} else ∅)) ∪ ((if a = v then {w} else ∅) ∪ if a = w then {v} else ∅)) := by
    intro b hb
    obtain ⟨h1, h2⟩ := mem_nb.1 hb
    simp only [mem_union, mem_sdiff, mem_nb]
    rcases h1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨h, ?_⟩
      rintro (h' | h') <;> split_ifs at h' with e
      · exact h2 (Or.inl ⟨e, mem_singleton.1 h'⟩)
      · simp at h'
      · exact h2 (Or.inr ⟨e, mem_singleton.1 h'⟩)
      · simp at h'
    · right; left; simp
    · right; right; simp
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : #((if a = v then {w} else ∅ : Finset V) ∪ if a = w then {v} else ∅) ≤
      (if a = v then 1 else 0) + if a = w then 1 else 0 := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;> split_ifs <;> simp
  have h4 : #(nb F a \ ((if a = u then {x} else ∅) ∪ if a = x then {u} else ∅)) +
      ((if a = u then 1 else 0) + if a = x then 1 else 0) ≤ #(nb F a) := by
    have hsub : ((if a = u then {x} else ∅ : Finset V) ∪ if a = x then {u} else ∅) ⊆ nb F a := by
      intro b hb
      rw [mem_nb]
      rcases mem_union.1 hb with h | h <;> split_ifs at h with e
      · rw [e, mem_singleton.1 h]; exact hux
      · simp at h
      · rw [e, mem_singleton.1 h]; exact hux.symm
      · simp at h
    have hc : #((if a = u then {x} else ∅ : Finset V) ∪ if a = x then {u} else ∅) =
        (if a = u then 1 else 0) + if a = x then 1 else 0 := by
      by_cases e1 : a = u
      · have e2 : a ≠ x := fun e => hux.ne (e1.symm.trans e)
        rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left e1, ite_eq_right e2]; simp
      · by_cases e2 : a = x
        · rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right e1, ite_eq_left e2]; simp
        · simp [e1, e2]
    rw [← hc, card_sdiff_add_card_eq_card hsub]
  omega

theorem swap_total {F : SimpleGraph V} {v w u x : V} (hvw : v ≠ w) (hux : F.Adj u x) :
    total (swap F v w u x hvw) ≤ total F := by
  have := sum_le_sum fun a (_ : a ∈ univ) => swap_deg hvw hux a
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at this
  unfold total; omega

/-- **The exchange step.** -/
theorem exchange {G F F₁ F₂ : SimpleGraph V} {k : ℕ} {U : Finset V} {v w : V} (hv : v ∉ U)
    (hw : w ∉ U) (hvw : G.Adj v w) (hne : ¬ (cut F U).Reachable v w) (hFG : F ≤ G)
    (hdeg : ∀ a, #(nb F a) ≤ k) (h1 : Free G F k U v F₁) (h2 : Free G F k U w F₂) :
    (∃ F' ≤ G, (∀ a, #(nb F' a) ≤ k) ∧ (∀ a b, F.Reachable a b → F'.Reachable a b) ∧
      F'.Reachable v w ∧ ¬ F.Reachable v w) ∨
    ∃ U' ⊂ U, ∀ u ∈ U, u ∉ U' → ∃ F', Free G F k U' u F' := by
  let X : V → Prop := fun a => (cut F U).Reachable v a
  let Y : V → Prop := fun a => (cut F U).Reachable w a
  have hXY : ∀ a, X a → ¬ Y a := fun a hx hy => hne (hx.trans hy.symm)
  set C := comb F F₁ F₂ X Y with hC
  have CG : C ≤ G := by
    rintro a b (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
    · exact h1.le h
    · exact h2.le h
    · exact hFG h
  have nX : ∀ a, X a → nb C a = nb F₁ a := by
    intro a ha
    ext b
    rw [mem_nb, mem_nb]
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, h', -⟩)
      · exact h
      · exact absurd h (hXY a ha)
      · exact (h1.same a b h').2 h
    · intro h
      by_cases hb : X b
      · exact Or.inl ⟨ha, hb, h⟩
      · exact Or.inr (Or.inr ⟨(h1.same a b fun e => hb e.2).1 h, fun e => hb e.2,
          fun e => hXY a ha e.1⟩)
  have nY : ∀ a, Y a → nb C a = nb F₂ a := by
    intro a ha
    ext b
    rw [mem_nb, mem_nb]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -, h'⟩)
      · exact absurd ha (hXY a h)
      · exact h
      · exact (h2.same a b h').2 h
    · intro h
      by_cases hb : Y b
      · exact Or.inr (Or.inl ⟨ha, hb, h⟩)
      · exact Or.inr (Or.inr ⟨(h2.same a b fun e => hb e.2).1 h, fun e => hXY a e.1 ha,
          fun e => hb e.2⟩)
  have nO : ∀ a, ¬ X a → ¬ Y a → nb C a = nb F a := by
    intro a hx hy
    ext b
    rw [mem_nb, mem_nb]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h hx
      · exact absurd h hy
      · exact h
    · exact fun h => Or.inr (Or.inr ⟨h, fun e => hx e.1, fun e => hy e.1⟩)
  have Cdeg : ∀ a, #(nb C a) ≤ k := by
    intro a
    by_cases hx : X a
    · rw [nX a hx]; exact h1.deg a
    by_cases hy : Y a
    · rw [nY a hy]; exact h2.deg a
    rw [nO a hx hy]; exact hdeg a
  have Xv : X v := Reachable.refl _
  have Yw : Y w := Reachable.refl _
  have Clv : #(nb C v) < k := by rw [nX v Xv]; exact h1.low
  have Clw : #(nb C w) < k := by rw [nY w Yw]; exact h2.low
  have Ctot : total C ≤ total F := by
    have t1 := h1.tot_in
    have t2 := h2.tot_in
    have sp : ∀ g : V → ℕ, ∑ a, g a = ∑ a with X a, g a + (∑ a with Y a, g a +
        ∑ a with ¬ X a ∧ ¬ Y a, g a) := by
      intro g
      rw [← sum_filter_add_sum_filter_not univ X g]
      congr 1
      rw [← sum_filter_add_sum_filter_not (univ.filter fun a => ¬ X a) Y g, filter_filter,
        filter_filter]
      congr 1
      exact sum_congr (filter_congr fun a _ => ⟨fun h => h.2, fun h => ⟨fun h' => hXY a h' h, h⟩⟩)
        fun _ _ => rfl
    unfold total
    rw [sp, sp fun a => #(nb F a), sum_congr rfl fun a ha => by rw [nX a (mem_filter.1 ha).2],
      sum_congr (s₁ := univ.filter Y) rfl fun a ha => by rw [nY a (mem_filter.1 ha).2],
      sum_congr (s₁ := univ.filter fun a => ¬ X a ∧ ¬ Y a) rfl fun a ha => by
        rw [nO a (mem_filter.1 ha).2.1 (mem_filter.1 ha).2.2]]
    exact Nat.add_le_add t1 (Nat.add_le_add_right t2 _)
  -- `C` connects what `F` connects
  have inX : ∀ a b, X a → X b → (res C X).Reachable a b := fun a b ha hb =>
    reach_mono (F := res F₁ X) (F' := res C X) (fun c d e => Adj.reachable ⟨Or.inl ⟨e.2.1, e.2.2, e.1⟩, e.2.1, e.2.2⟩)
      (h1.conn a b ha hb)
  have inY : ∀ a b, Y a → Y b → (res C Y).Reachable a b := fun a b ha hb =>
    reach_mono (F := res F₂ Y) (F' := res C Y) (fun c d e => Adj.reachable ⟨Or.inr (Or.inl ⟨e.2.1, e.2.2, e.1⟩), e.2.1, e.2.2⟩)
      (h2.conn a b ha hb)
  have Cr : ∀ a b, F.Reachable a b → C.Reachable a b := by
    intro a b
    refine reach_mono fun c d e => ?_
    by_cases hx : X c ∧ X d
    · exact reach_mono (F := res C X) (fun _ _ e => Adj.reachable e.1) (inX c d hx.1 hx.2)
    by_cases hy : Y c ∧ Y d
    · exact reach_mono (F := res C Y) (fun _ _ e => Adj.reachable e.1) (inY c d hy.1 hy.2)
    exact Adj.reachable (Or.inr (Or.inr ⟨e, hx, hy⟩))
  by_cases hreach : C.Reachable v w
  swap
  · -- two components of `F` are joined
    left
    have nF : ¬ F.Reachable v w := fun h => hreach (Cr _ _ h)
    let F' : SimpleGraph V := C ⊔ edge v w
    have adj' : ∀ a b, F'.Adj a b ↔ C.Adj a b ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = v) := by
      intro a b
      simp only [F', sup_adj, edge_adj]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hvw.ne⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hvw.ne.symm⟩
    refine ⟨F', fun a b h => ?_, fun a => ?_, fun a b h => ?_, ?_, nF⟩
    · rcases (adj' a b).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact CG h
      · exact hvw
      · exact hvw.symm
    · have hs : nb F' a ⊆ nb C a ∪ ((if a = v then {w} else ∅) ∪ if a = w then {v} else ∅) := by
        intro b hb
        rcases (adj' a b).1 (mem_nb.1 hb) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_union_left _ (mem_nb.2 h)
        · simp
        · simp
      refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
      by_cases ha : a = v
      · subst ha; simp [hvw.ne]; omega
      · by_cases hb : a = w
        · subst hb; simp [hvw.ne.symm]; omega
        · simp [ha, hb, Cdeg a]
    · exact reach_mono (fun c d e => Adj.reachable ((adj' c d).2 (Or.inl e))) (Cr a b h)
    · exact Adj.reachable ((adj' v w).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · right
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let U' : Finset V := U.filter fun u => u ∉ p.support
    have hU' : U' ⊆ U := filter_subset _ _
    -- walks of `C` that avoid `W ⊆ U` stay in the component of `F - W`
    have mono : ∀ W ⊆ U, ∀ a b, (cut F U).Reachable a b → (cut F W).Reachable a b :=
      fun W hW a b => reach_mono (F := cut F U) (F' := cut F W) fun a b e =>
        Adj.reachable ⟨e.1, fun h => e.2.1 (hW h), fun h => e.2.2 (hW h)⟩
    have follow : ∀ W ⊆ U, ∀ a b (q : C.Walk a b), (∀ x ∈ q.support, x ∉ W) →
        ∀ x ∈ q.support, (cut F W).Reachable a x := by
      intro W hW a b q
      induction q with
      | nil => intro _ x hx; simp at hx; rw [hx]
      | @cons a c b e q ih =>
        intro hav x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Reachable.refl _
        · refine Reachable.trans ?_ (ih (fun y hy => hav y (by
            rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hy)) x hx)
          have ha : a ∉ W := hav a (by simp)
          have hc : c ∉ W := hav c (by simp)
          rcases e with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, -⟩
          · exact mono W hW _ _ (e1.symm.trans e2)
          · exact mono W hW _ _ (e1.symm.trans e2)
          · exact Adj.reachable ⟨e1, ha, hc⟩
    have hsupp : ∀ x ∈ p.support, (cut F U').Reachable v x :=
      follow U' hU' v w p fun x hx h => (mem_filter.1 h).2 hx
    refine ⟨U', ⟨hU', fun hs => ?_⟩, fun u hu hu' => ?_⟩
    · refine hne (follow U (Subset.refl _) v w p (fun x hx h => ?_) w p.end_mem_support)
      exact (mem_filter.1 (hs h)).2 hx
    -- the exchange at `u`
    have hup : u ∈ p.support := by
      by_contra h; exact hu' (mem_filter.2 ⟨hu, h⟩)
    have huv : u ≠ v := fun e => hv (e ▸ hu)
    have huw : u ≠ w := fun e => hw (e ▸ hu)
    let X' : V → Prop := fun a => (cut F U').Reachable u a
    have X'v : ∀ a, (cut F U').Reachable v a → X' a := fun a ha => (hsupp u hup).symm.trans ha
    have hXX' : ∀ a, X a → X' a := fun a ha => X'v a (mono U' hU' _ _ ha)
    have hYX' : ∀ a, Y a → X' a := fun a ha =>
      X'v a ((hsupp w p.end_mem_support).trans (mono U' hU' _ _ ha))
    have pX' : ∀ a ∈ p.support, X' a := fun a ha => X'v a (hsupp a ha)
    have uX : ¬ X u := fun h => cut_avoid hv h hu
    have uY : ¬ Y u := fun h => cut_avoid hw h hu
    -- the next vertex on the path
    obtain ⟨p1, p2, hpp⟩ : ∃ (p1 : C.Walk v u) (p2 : C.Walk u w), p = p1.append p2 :=
      ⟨p.takeUntil u hup, p.dropUntil u hup, (p.take_spec hup).symm⟩
    obtain ⟨x, hux, p3, rfl⟩ : ∃ (x : V) (hux : C.Adj u x) (p3 : C.Walk x w),
        p2 = Walk.cons hux p3 := by
      cases p2 with
      | nil => exact absurd rfl huw
      | cons e q => exact ⟨_, e, q, rfl⟩
    have hnd : (p1.edges ++ (s(u, x) :: p3.edges)).Nodup := by
      have := hp.isTrail.edges_nodup
      rwa [hpp, Walk.edges_append, Walk.edges_cons] at this
    have hx1 : s(u, x) ∉ p1.edges := fun h =>
      (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_cons_self) rfl
    have hx3 : s(u, x) ∉ p3.edges := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    have hsub1 : ∀ a ∈ p1.support, X' a := fun a ha => pX' a (by
      rw [hpp, Walk.mem_support_append_iff]; exact Or.inl ha)
    have hsub3 : ∀ a ∈ p3.support, X' a := fun a ha => pX' a (by
      rw [hpp, Walk.mem_support_append_iff]
      exact Or.inr (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ ha))
    let F' := swap C v w u x hvw.ne
    have keep : ∀ a b, C.Adj a b → s(a, b) ≠ s(u, x) → F'.Adj a b := fun a b h hs =>
      ⟨Or.inl h, fun h' => hs (by
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap)⟩
    have walkres : ∀ a b (q : C.Walk a b), s(u, x) ∉ q.edges → (∀ y ∈ q.support, X' y) →
        (res F' X').Reachable a b := by
      intro a b q
      induction q with
      | nil => exact fun _ _ => Reachable.refl _
      | @cons a c b e q ih =>
        intro h3 h4
        rw [Walk.edges_cons, List.mem_cons, not_or] at h3
        refine Reachable.trans (Adj.reachable ⟨keep _ _ e fun h => h3.1 h.symm, h4 a (by simp),
          h4 c (by simp)⟩) (ih h3.2 fun y hy => h4 y (by
            rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hy))
    have hvw' : F'.Adj v w := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact huv h.symm
      · exact huw h.symm⟩
    have hux' : (res F' X').Reachable u x :=
      (walkres v u p1 hx1 hsub1).symm.trans ((Adj.reachable (G := res F' X') ⟨hvw', pX' v p.start_mem_support,
        pX' w p.end_mem_support⟩).trans (walkres x w p3 hx3 hsub3).symm)
    refine ⟨F', fun a b h => ?_, fun a => ?_, ?_, (swap_total hvw.ne hux).trans Ctot,
      fun a b hab => ?_, fun a b ha hb => ?_⟩
    · rcases h.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact CG h
      · exact hvw
      · exact hvw.symm
    · have := swap_deg hvw.ne hux a
      change #(nb F' a) + _ ≤ _ at this
      by_cases ha : a = v
      · subst ha; simp only [hvw.ne, ite_true, ite_false] at this; omega
      · by_cases hb : a = w
        · subst hb; simp only [hvw.ne.symm, ite_true, ite_false] at this; omega
        · simp only [ha, hb, ite_false] at this
          have := Cdeg a; omega
    · have := swap_deg hvw.ne hux u
      change #(nb F' u) + _ ≤ _ at this
      simp only [huv, huw, ite_true, ite_false] at this
      have := Cdeg u; omega
    · -- no change outside
      have hX : ¬ (X a ∧ X b) := fun h => hab ⟨hXX' a h.1, hXX' b h.2⟩
      have hY : ¬ (Y a ∧ Y b) := fun h => hab ⟨hYX' a h.1, hYX' b h.2⟩
      have xX' : X' x := hsub3 x p3.start_mem_support
      constructor
      · rintro ⟨h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · rcases h with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨h, -⟩
          · exact absurd ⟨h, h'⟩ hX
          · exact absurd ⟨h, h'⟩ hY
          · exact h
        · exact absurd ⟨pX' _ p.start_mem_support, pX' _ p.end_mem_support⟩ hab
        · exact absurd ⟨pX' _ p.end_mem_support, pX' _ p.start_mem_support⟩ hab
      · intro h
        refine keep a b (Or.inr (Or.inr ⟨h, hX, hY⟩)) fun e => hab ?_
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Reachable.refl _, xX'⟩
        · exact ⟨xX', Reachable.refl _⟩
    · refine reach_mono (fun c d e => ?_) (cut_res ha hb)
      obtain ⟨⟨e1, -, -⟩, e2, e3⟩ := e
      by_cases hx : X c ∧ X d
      · refine reach_mono (F := res C X) (fun y y' e => ?_) (inX c d hx.1 hx.2)
        refine Adj.reachable ⟨keep _ _ e.1 fun h => ?_, hXX' _ e.2.1, hXX' _ e.2.2⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
        · exact uX (h ▸ e.2.1)
        · exact uX (h ▸ e.2.2)
      by_cases hy : Y c ∧ Y d
      · refine reach_mono (F := res C Y) (fun y y' e => ?_) (inY c d hy.1 hy.2)
        refine Adj.reachable ⟨keep _ _ e.1 fun h => ?_, hYX' _ e.2.1, hYX' _ e.2.2⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
        · exact uY (h ▸ e.2.1)
        · exact uY (h ▸ e.2.2)
      have hCcd : C.Adj c d := Or.inr (Or.inr ⟨e1, hx, hy⟩)
      by_cases hs : s(c, d) = s(u, x)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hux'
        · exact hux'.symm
      · exact Adj.reachable ⟨keep _ _ hCcd hs, e2, e3⟩

end Win
end ProductCycles
