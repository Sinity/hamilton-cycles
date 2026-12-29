import CubeCount.Unfold

/-! # Coincidences in an unfolding

If two positions of the unfolding have the same vertex then there are two such positions for which
all other vertices on the way to them are different. So the mean number of coincidences is at most
the weight of these pairs of walks (`Ex_coin_le`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-! ## Prefixes -/

section
variable {α : Type*}

/-- The nonempty prefixes of a list. -/
def prl : List α → List (List α)
  | [] => []
  | c :: l => [c] :: (prl l).map (List.cons c)

theorem prl_length : ∀ l : List α, (prl l).length = l.length
  | [] => rfl
  | c :: l => by simp [prl, prl_length l]

theorem mem_prl : ∀ {l p : List α}, p ∈ prl l ↔ p ≠ [] ∧ p <+: l
  | [], p => by
    simp only [prl, List.not_mem_nil, false_iff, not_and]
    intro h h'
    exact h (List.prefix_nil.mp h')
  | c :: l, p => by
    rw [prl, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simpa using (mem_prl.mp hq).2⟩
    · rintro ⟨h1, h2⟩
      cases p with
      | nil => exact absurd rfl h1
      | cons c' q =>
        obtain ⟨rfl, h3⟩ := List.cons_prefix_cons.mp h2
        by_cases hq : q = []
        · exact Or.inl (by rw [hq])
        · exact Or.inr ⟨q, mem_prl.mpr ⟨hq, h3⟩, rfl⟩

theorem prl_nodup : ∀ l : List α, (prl l).Nodup
  | [] => List.nodup_nil
  | c :: l => by
    rw [prl, List.nodup_cons]
    refine ⟨?_, (prl_nodup l).map fun _ _ h => (List.cons.inj h).2⟩
    rw [List.mem_map]
    rintro ⟨q, hq, h⟩
    exact (mem_prl.mp hq).1 (List.cons.inj h).2

/-- The nonempty proper prefixes. -/
theorem mem_prl_dropLast {l p : List α} : p ∈ (prl l).dropLast ↔ p ≠ [] ∧ p <+: l ∧ p ≠ l := by
  induction l generalizing p with
  | nil =>
    simp only [prl, List.dropLast_nil, List.not_mem_nil, false_iff, not_and, not_not]
    intro _ h; exact List.prefix_nil.mp h
  | cons c l ih =>
    cases l with
    | nil =>
      simp only [prl, List.map_nil, List.dropLast_singleton, List.not_mem_nil, false_iff]
      rintro ⟨h1, h2, h3⟩
      cases p with
      | nil => exact h1 rfl
      | cons c' q =>
        obtain ⟨rfl, h4⟩ := List.cons_prefix_cons.mp h2
        exact h3 (by rw [List.prefix_nil.mp h4])
    | cons c' l =>
      have hne : (prl (c' :: l)).map (List.cons c) ≠ [] := by simp [prl]
      rw [prl, List.dropLast_cons_of_ne_nil hne, List.mem_cons, ← List.map_dropLast, List.mem_map]
      constructor
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨by simp, by simp, by simp⟩
        · obtain ⟨_, h2, h3⟩ := ih.mp hq
          exact ⟨by simp, by simpa using h2, fun h => h3 (List.cons.inj h).2⟩
      · rintro ⟨h1, h2, h3⟩
        cases p with
        | nil => exact absurd rfl h1
        | cons c'' q =>
          obtain ⟨rfl, h4⟩ := List.cons_prefix_cons.mp h2
          by_cases hq : q = []
          · exact Or.inl (by rw [hq])
          · exact Or.inr ⟨q, ih.mpr ⟨hq, h4, fun h => h3 (by rw [h])⟩, rfl⟩

/-- Two lists, the first not longer, split at the end of their common part. -/
theorem split_common [DecidableEq α] : ∀ {l l' : List α}, l ≠ l' → l.length ≤ l'.length →
    ∃ g a b, l = g ++ a ∧ l' = g ++ b ∧ b ≠ [] ∧ (a = [] ∨ a.head? ≠ b.head?)
  | [], [], h, _ => absurd rfl h
  | [], c :: l', _, _ => ⟨[], [], c :: l', rfl, rfl, by simp, Or.inl rfl⟩
  | c :: l, [], _, h => by simp at h
  | c :: l, c' :: l', h, hl => by
    by_cases hc : c = c'
    · subst hc
      obtain ⟨g, a, b, h1, h2, h3, h4⟩ := split_common (l := l) (l' := l')
        (fun e => h (by rw [e])) (by simpa using hl)
      exact ⟨c :: g, a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3, h4⟩
    · exact ⟨[], c :: l, c' :: l', rfl, rfl, by simp, Or.inr (by simpa using hc)⟩

end

section
variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- No unused port along a walk. -/
def nd (σ : Perm (V × Fin (d + 1))) : St V d → List (Port d) → Prop
  | _, [] => True
  | x, c :: l => ¬dummy x.1 c ∧ nd σ (nx σ x c) l

omit [DecidableEq V] in
theorem endv_cons (σ : Perm (V × Fin (d + 1))) (x : St V d) (c : Port d) (l : List (Port d)) :
    endv σ x (c :: l) = endv σ (nx σ x c) l := rfl

theorem mem_pos_U (σ : Perm (V × Fin (d + 1))) (M : Finset V) : ∀ (r : ℕ) (x : St V d)
    (l : List (Port d)), l ∈ pos r (U σ M r x) ↔
      l ≠ [] ∧ l.length ≤ r ∧ nd σ x l ∧ ∀ p ∈ prl l, endv σ x p ∈ M
  | 0, _, l => by
    simp only [pos, notMem_empty, Nat.le_zero, List.length_eq_zero_iff, false_iff]
    rintro ⟨h, h', _⟩; exact h h'
  | r + 1, x, [] => by simp [nil_notMem_pos]
  | r + 1, x, c :: l => by
    rw [mem_pos_cons]
    have ih := mem_pos_U σ M r (nx σ x c) l
    constructor
    · rintro ⟨s', hs, h⟩
      change (if _ then _ else _) = _ at hs
      split_ifs at hs with hc
      obtain rfl := Option.some.inj hs
      have h0 : endv σ x [c] ∈ M := hc.2
      rcases h with rfl | h
      · exact ⟨by simp, by simp, ⟨hc.1, trivial⟩, by simpa [prl] using h0⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih.mp h
        refine ⟨by simp, by simpa using h2, ⟨hc.1, h3⟩, fun p hp => ?_⟩
        rw [prl, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · exact h0
        · exact h4 q hq
    · rintro ⟨_, h2, h3, h4⟩
      have h0 : vx (nx σ x c) ∈ M := h4 [c] (by simp [prl])
      refine ⟨U σ M r (nx σ x c), ite_eq_left ⟨h3.1, h0⟩, ?_⟩
      by_cases hl : l = []
      · exact Or.inl hl
      · refine Or.inr (ih.mpr ⟨hl, by simpa using h2, h3.2, fun p hp => ?_⟩)
        exact h4 (c :: p) (by rw [prl]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hp))

theorem mem_abs_U (σ : Perm (V × Fin (d + 1))) (M : Finset V) : ∀ (r : ℕ) (x : St V d)
    (l : List (Port d)), l ∈ abs' r x.1 (U σ M r x) ↔
      l ≠ [] ∧ l.length ≤ r ∧ nd σ x l ∧ (∀ p ∈ (prl l).dropLast, endv σ x p ∈ M) ∧
        endv σ x l ∉ M
  | 0, _, l => by
    simp only [abs', notMem_empty, Nat.le_zero, List.length_eq_zero_iff, false_iff]
    rintro ⟨h, h', _⟩; exact h h'
  | r + 1, x, [] => by simp [nil_notMem_abs]
  | r + 1, x, c :: l => by
    rw [mem_abs_cons]
    have ih := mem_abs_U σ M r (nx σ x c) l
    rw [nx_kind] at ih
    have hU : U σ M (r + 1) x c =
      if ¬dummy x.1 c ∧ vx (nx σ x c) ∈ M then some (U σ M r (nx σ x c)) else none := rfl
    rw [hU]
    constructor
    · rintro (⟨hs, hd, rfl⟩ | ⟨s', hs, h⟩)
      · split_ifs at hs with hc
        refine ⟨by simp, by simp, ⟨hd, trivial⟩, by simp [prl], fun h => hc ⟨hd, h⟩⟩
      · split_ifs at hs with hc
        obtain rfl := Option.some.inj hs
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih.mp h
        refine ⟨by simp, by simpa using h2, ⟨hc.1, h3⟩, fun p hp => ?_, h5⟩
        obtain ⟨p1, p2, p3⟩ := mem_prl_dropLast.mp hp
        cases p with
        | nil => exact absurd rfl p1
        | cons c' q =>
          obtain ⟨rfl, p4⟩ := List.cons_prefix_cons.mp p2
          by_cases hq : q = []
          · subst hq; exact hc.2
          · exact h4 q (mem_prl_dropLast.mpr ⟨hq, p4, fun h => p3 (by rw [h])⟩)
    · rintro ⟨_, h2, h3, h4, h5⟩
      by_cases hl : l = []
      · subst hl
        exact Or.inl ⟨ite_eq_right fun h => h5 h.2, h3.1, rfl⟩
      · have h0 : vx (nx σ x c) ∈ M := h4 [c] (mem_prl_dropLast.mpr ⟨by simp, by simp, by
          simpa using hl⟩)
        refine Or.inr ⟨_, ite_eq_left ⟨h3.1, h0⟩, ih.mpr ⟨hl, by simpa using h2, h3.2,
          fun p hp => ?_, h5⟩⟩
        obtain ⟨p1, p2, p3⟩ := mem_prl_dropLast.mp hp
        exact h4 (c :: p) (mem_prl_dropLast.mpr ⟨by simp, by simpa using p2, fun h =>
          p3 (List.cons.inj h).2⟩)

/-- The positions on the way to `g ++ a` and `g ++ b`, except `g ++ b`. -/
def plist (g a b : List (Port d)) : List (List (Port d)) :=
  prl g ++ ((prl a).map (g ++ ·) ++ (prl b).dropLast.map (g ++ ·))

/-- The positions on the way to `g ++ a` and `g ++ b`, except these two. -/
def plist' (g a b : List (Port d)) : List (List (Port d)) :=
  prl g ++ ((prl a).dropLast.map (g ++ ·) ++ (prl b).dropLast.map (g ++ ·))

/-- Two walks with a common part `g` that end at the same vertex, all other vertices being
different. -/
def Red (σ : Perm (V × Fin (d + 1))) (x : St V d) (g a b : List (Port d)) : Prop :=
  b ≠ [] ∧ (a = [] ∨ a.head? ≠ b.head?) ∧ g ++ a ≠ [] ∧ nd σ x (g ++ a) ∧ nd σ x (g ++ b) ∧
    endv σ x (g ++ a) = endv σ x (g ++ b) ∧ ((plist g a b).map (endv σ x)).Nodup

theorem plist_length {g a b : List (Port d)} (hb : b ≠ []) :
    (plist g a b).length + 1 = g.length + a.length + b.length := by
  have : 0 < b.length := List.length_pos_iff.mpr hb
  simp only [plist, List.length_append, List.length_map, List.length_dropLast, prl_length]
  omega

theorem plist'_length {g a b : List (Port d)} (ha : a ≠ []) (hb : b ≠ []) :
    (plist' g a b).length + 2 = g.length + a.length + b.length := by
  have : 0 < b.length := List.length_pos_iff.mpr hb
  have : 0 < a.length := List.length_pos_iff.mpr ha
  simp only [plist', List.length_append, List.length_map, List.length_dropLast, prl_length]
  omega

theorem plist_nodup {g a b : List (Port d)} (h : a = [] ∨ a.head? ≠ b.head?) :
    (plist g a b).Nodup := by
  have inj : Function.Injective fun l : List (Port d) => g ++ l := fun _ _ h => List.append_cancel_left h
  rw [plist, List.nodup_append, List.nodup_append]
  refine ⟨prl_nodup g, ⟨(prl_nodup a).map inj, ((prl_nodup b).sublist (List.dropLast_sublist _)).map inj,
    ?_⟩, ?_⟩
  · intro p hp q hq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    intro e
    have e := List.append_cancel_left e
    subst e
    obtain ⟨h1, h2⟩ := mem_prl.mp hp'
    obtain ⟨_, h3, _⟩ := mem_prl_dropLast.mp hq'
    cases p' with
    | nil => exact h1 rfl
    | cons c l =>
      obtain ⟨u, rfl⟩ := h2
      obtain ⟨v, rfl⟩ := h3
      simp at h
  · intro p hp q hq
    obtain ⟨h1, h2⟩ := mem_prl.mp hp
    have h3 : ∃ q', q' ≠ [] ∧ q = g ++ q' := by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ⟨q', (mem_prl.mp hq').1, rfl⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ⟨q', (mem_prl_dropLast.mp hq').1, rfl⟩
    obtain ⟨q', h4, rfl⟩ := h3
    intro e
    have := h2.length_le
    rw [e, List.length_append] at this
    exact h4 (List.length_eq_zero_iff.mp (by omega))

theorem mem_plist {g a b p : List (Port d)} (hb : b ≠ []) (h : a = [] ∨ a.head? ≠ b.head?)
    (hp : p ∈ plist g a b) : (p ∈ prl (g ++ a) ∨ p ∈ prl (g ++ b)) ∧ p ≠ g ++ b := by
  rw [plist, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_prl.mp hp
    refine ⟨Or.inl (mem_prl.mpr ⟨h1, h2.trans (List.prefix_append _ _)⟩), fun e => hb ?_⟩
    have := h2.length_le
    rw [e, List.length_append] at this
    exact List.length_eq_zero_iff.mp (by omega)
  · obtain ⟨h1, h2⟩ := mem_prl.mp hq
    refine ⟨Or.inl (mem_prl.mpr ⟨by simp [h1], (List.prefix_append_right_inj g).mpr h2⟩),
      fun e => ?_⟩
    have e := List.append_cancel_left e
    subst e
    cases q with
    | nil => exact h1 rfl
    | cons c l =>
      obtain ⟨u, rfl⟩ := h2
      simp at h
  · obtain ⟨h1, h2, h3⟩ := mem_prl_dropLast.mp hq
    exact ⟨Or.inr (mem_prl.mpr ⟨by simp [h1], (List.prefix_append_right_inj g).mpr h2⟩),
      fun e => h3 (List.append_cancel_left e)⟩

theorem mem_plist' {g a b p : List (Port d)} (hp : p ∈ plist' g a b) (ha : a ≠ []) :
    p ∈ (prl (g ++ a)).dropLast ∨ p ∈ (prl (g ++ b)).dropLast := by
  rw [plist', List.mem_append, List.mem_append, List.mem_map, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_prl.mp hp
    refine Or.inl (mem_prl_dropLast.mpr ⟨h1, h2.trans (List.prefix_append _ _), fun e => ha ?_⟩)
    have := h2.length_le
    rw [e, List.length_append] at this
    exact List.length_eq_zero_iff.mp (by omega)
  · obtain ⟨h1, h2, h3⟩ := mem_prl_dropLast.mp hq
    exact Or.inl (mem_prl_dropLast.mpr ⟨by simp [h1], (List.prefix_append_right_inj g).mpr h2,
      fun e => h3 (List.append_cancel_left e)⟩)
  · obtain ⟨h1, h2, h3⟩ := mem_prl_dropLast.mp hq
    exact Or.inr (mem_prl_dropLast.mpr ⟨by simp [h1], (List.prefix_append_right_inj g).mpr h2,
      fun e => h3 (List.append_cancel_left e)⟩)

theorem plist'_sublist (g a b : List (Port d)) : (plist' g a b).Sublist (plist g a b) :=
  (List.Sublist.refl _).append (((List.dropLast_sublist _).map _).append (List.Sublist.refl _))

/-- A shortest coincidence. -/
theorem exists_red (σ : Perm (V × Fin (d + 1))) (x : St V d) (B : Finset (List (Port d)))
    (hB : ∀ l ∈ B, l ≠ [] ∧ nd σ x l ∧ ∀ p ∈ prl l, p ∈ B) (h : ¬Set.InjOn (endv σ x) B) :
    ∃ g a b, Red σ x g a b ∧ g ++ a ∈ B ∧ g ++ b ∈ B := by
  classical
  -- the longer list is as short as possible, then the other one
  let Q : List (Port d) → List (Port d) → Prop := fun l l' =>
    l ∈ B ∧ l' ∈ B ∧ l ≠ l' ∧ endv σ x l = endv σ x l' ∧ l.length ≤ l'.length
  have ex : ∃ n, ∃ l l', Q l l' ∧ l'.length = n := by
    simp only [Set.InjOn, not_forall] at h
    obtain ⟨l, hl, l', hl', e, hne⟩ := h
    rcases le_total l.length l'.length with h1 | h1
    · exact ⟨_, l, l', ⟨hl, hl', hne, e, h1⟩, rfl⟩
    · exact ⟨_, l', l, ⟨hl', hl, Ne.symm hne, e.symm, h1⟩, rfl⟩
  obtain ⟨_, l', hQ', hn⟩ := Nat.find_spec ex
  have min1 : ∀ p q, Q p q → l'.length ≤ q.length := fun p q hpq => by
    rw [hn]; exact Nat.find_min' ex ⟨p, q, hpq, rfl⟩
  have ex2 : ∃ n, ∃ l, Q l l' ∧ l.length = n := ⟨_, _, hQ', rfl⟩
  obtain ⟨l, hQ, hm⟩ := Nat.find_spec ex2
  have min2 : ∀ p, Q p l' → l.length ≤ p.length := fun p hp => by
    rw [hm]; exact Nat.find_min' ex2 ⟨p, hp, rfl⟩
  obtain ⟨hl, hl', hne, he, hlen⟩ := hQ
  obtain ⟨g, a, b, h1, h2, h3, h4⟩ := split_common hne hlen
  refine ⟨g, a, b, ⟨h3, h4, h1 ▸ (hB l hl).1, h1 ▸ (hB l hl).2.1, h2 ▸ (hB l' hl').2.1,
    by rw [← h1, ← h2]; exact he, ?_⟩, h1 ▸ hl, h2 ▸ hl'⟩
  -- the other vertices are different
  have mem : ∀ p ∈ plist g a b, (p ∈ prl l ∨ p ∈ prl l') ∧ p ≠ l' := fun p hp => by
    rw [h1, h2]; exact mem_plist h3 h4 hp
  have inB : ∀ p ∈ plist g a b, p ∈ B := fun p hp => by
    rcases (mem p hp).1 with h5 | h5
    · exact (hB l hl).2.2 p h5
    · exact (hB l' hl').2.2 p h5
  have key : ∀ p ∈ plist g a b, ∀ q ∈ plist g a b, p.length ≤ q.length →
      endv σ x p = endv σ x q → p = q := by
    intro p hp q hq hpq e
    by_contra hne'
    have h5 := min1 p q ⟨inB p hp, inB q hq, hne', e, hpq⟩
    -- `q` is not shorter than `l'`, so it is `l`
    have hq' : q = l := by
      rcases (mem q hq).1 with h6 | h6
      · have h7 := (mem_prl.mp h6).2
        exact h7.eq_of_length (le_antisymm h7.length_le (hlen.trans h5))
      · have h7 := (mem_prl.mp h6).2
        exact absurd (h7.eq_of_length (le_antisymm h7.length_le h5)) (mem q hq).2
    subst hq'
    have h6 := min2 p ⟨inB p hp, hl', (mem p hp).2, e.trans he, hpq.trans hlen⟩
    rcases (mem p hp).1 with h7 | h7
    · have h8 := (mem_prl.mp h7).2
      exact hne' (h8.eq_of_length (le_antisymm hpq h6))
    · have h8 := (mem_prl.mp h7).2
      exact (mem p hp).2 (h8.eq_of_length (le_antisymm h8.length_le (h5.trans h6)))
  refine (List.nodup_map_iff_inj_on (plist_nodup h4)).mpr fun p hp q hq e => ?_
  rcases le_total p.length q.length with h5 | h5
  · exact key p hp q hq h5 e
  · exact (key q hq p hp h5 e.symm).symm

/-- Two different absent positions with the same vertex. -/
theorem red_of_abs (σ : Perm (V × Fin (d + 1))) (M : Finset V) (r : ℕ) (x : St V d)
    (hinj : Set.InjOn (endv σ x) (pos r (U σ M r x))) {l l' : List (Port d)}
    (hl : l ∈ abs' r x.1 (U σ M r x)) (hl' : l' ∈ abs' r x.1 (U σ M r x)) (hne : l ≠ l')
    (hlen : l.length ≤ l'.length) (he : endv σ x l = endv σ x l') :
    ∃ g a b, Red σ x g a b ∧ a ≠ [] ∧ g ++ a = l ∧ g ++ b = l' ∧
      ∀ p ∈ plist' g a b, endv σ x p ∈ M := by
  obtain ⟨g, a, b, h1, h2, h3, h4⟩ := split_common hne hlen
  have c := (mem_abs_U σ M r x l).mp hl
  have c' := (mem_abs_U σ M r x l').mp hl'
  have ha : a ≠ [] := by
    rintro rfl
    rw [List.append_nil] at h1
    have h5 : l <+: l' := by rw [h2, h1]; exact List.prefix_append g b
    have : l ∈ (prl l').dropLast := mem_prl_dropLast.mpr ⟨c.1, h5, hne⟩
    exact c.2.2.2.2 (c'.2.2.2.1 l this)
  have pM : ∀ p ∈ plist' g a b, endv σ x p ∈ M := fun p hp => by
    rcases mem_plist' hp ha with h5 | h5
    · exact c.2.2.2.1 p (h1 ▸ h5)
    · exact c'.2.2.2.1 p (h2 ▸ h5)
  refine ⟨g, a, b, ⟨h3, h4, h1 ▸ c.1, h1 ▸ c.2.2.1, h2 ▸ c'.2.2.1, by rw [← h1, ← h2]; exact he, ?_⟩,
    ha, h1.symm, h2.symm, pM⟩
  -- present positions have different vertices, and `l` is not in `M`
  have inpos : ∀ p, (p ∈ (prl l).dropLast ∨ p ∈ (prl l').dropLast) → p ∈ pos r (U σ M r x) := by
    have aux : ∀ {l}, l ∈ abs' r x.1 (U σ M r x) → ∀ p ∈ (prl l).dropLast, p ∈ pos r (U σ M r x) := by
      intro l hl p hp
      have c := (mem_abs_U σ M r x l).mp hl
      obtain ⟨p1, p2, p3⟩ := mem_prl_dropLast.mp hp
      refine (mem_pos_U σ M r x p).mpr ⟨p1, p2.length_le.trans c.2.1, ?_, fun q hq => ?_⟩
      · have : ∀ (x : St V d) (p l : List (Port d)), p <+: l → nd σ x l → nd σ x p := by
          intro x p
          induction p generalizing x with
          | nil => intros; trivial
          | cons c p ih =>
            intro l h h'
            cases l with
            | nil => exact absurd (List.prefix_nil.mp h) (by simp)
            | cons c' l =>
              obtain ⟨rfl, h''⟩ := List.cons_prefix_cons.mp h
              exact ⟨h'.1, ih _ _ h'' h'.2⟩
        exact this x p l p2 c.2.2.1
      · obtain ⟨q1, q2⟩ := mem_prl.mp hq
        refine c.2.2.2.1 q (mem_prl_dropLast.mpr ⟨q1, q2.trans p2, fun e => p3 ?_⟩)
        exact p2.eq_of_length (le_antisymm p2.length_le (e ▸ q2.length_le))
    rintro p (h | h)
    · exact aux hl p h
    · exact aux hl' p h
  have mem : ∀ p ∈ plist g a b, p = l ∨ p ∈ pos r (U σ M r x) := by
    intro p hp
    obtain ⟨h5, h6⟩ := mem_plist h3 h4 hp
    rw [← h1, ← h2] at h5
    rw [← h2] at h6
    rcases h5 with h5 | h5
    · obtain ⟨q1, q2⟩ := mem_prl.mp h5
      by_cases e : p = l
      · exact Or.inl e
      · exact Or.inr (inpos p (Or.inl (mem_prl_dropLast.mpr ⟨q1, q2, e⟩)))
    · obtain ⟨q1, q2⟩ := mem_prl.mp h5
      exact Or.inr (inpos p (Or.inr (mem_prl_dropLast.mpr ⟨q1, q2, h6⟩)))
  have inM : ∀ p ∈ pos r (U σ M r x), endv σ x p ∈ M := fun p hp =>
    ((mem_pos_U σ M r x p).mp hp).2.2.2 p (mem_prl.mpr ⟨((mem_pos_U σ M r x p).mp hp).1,
      List.prefix_refl p⟩)
  refine (List.nodup_map_iff_inj_on (plist_nodup h4)).mpr fun p hp q hq e => ?_
  rcases mem p hp with rfl | h5 <;> rcases mem q hq with rfl | h6
  · rfl
  · exact absurd (e ▸ inM q h6) c.2.2.2.2
  · exact absurd (e ▸ inM p h5) c.2.2.2.2
  · exact hinj h5 h6 e

/-- The lists of length at most `r`. -/
def wls (d r : ℕ) : Finset (List (Port d)) :=
  (range (r + 1)).biUnion fun m => univ.image (List.ofFn : (Fin m → Port d) → List (Port d))

omit [DecidableEq V] in
theorem mem_wls {r : ℕ} {l : List (Port d)} : l ∈ wls d r ↔ l.length ≤ r := by
  simp only [wls, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, f, rfl⟩; rw [List.length_ofFn]; omega
  · intro h; exact ⟨l.length, by omega, l.get, List.ofFn_get l⟩

theorem card_sub_image {ι β : Type*} [DecidableEq ι] [DecidableEq β] (A : Finset ι) (f : ι → β)
    (len : ι → ℕ) : A.card ≤ (A.image f).card +
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ len p.1 ≤ len p.2 ∧ f p.1 = f p.2} := by
  have ex : ∀ y ∈ A.image f, ∃ m ∈ A, f m = y ∧ ∀ l ∈ A, f l = y → len m ≤ len l := by
    intro y hy
    obtain ⟨l, hl, hly⟩ := mem_image.mp hy
    obtain ⟨m, hm, h⟩ := exists_min_image (A.filter fun l => f l = y) len
      ⟨l, mem_filter.mpr ⟨hl, hly⟩⟩
    exact ⟨m, (mem_filter.mp hm).1, (mem_filter.mp hm).2, fun l hl h' =>
      h l (mem_filter.mpr ⟨hl, h'⟩)⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨l₀, _⟩
  · simp
  have : Nonempty ι := ⟨l₀⟩
  choose! m m1 m2 m3 using ex
  have h1 : A ⊆ (A.image f).image m ∪ (A.filter fun l => l ∉ (A.image f).image m) := by
    intro l hl
    by_cases h : l ∈ (A.image f).image m
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨hl, h⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
  refine card_le_card_of_injOn (fun l => (m (f l), l)) ?_ fun l _ l' _ h => (Prod.mk.inj h).2
  intro l hl
  obtain ⟨h2, h3⟩ := mem_filter.mp hl
  have h4 := mem_image_of_mem f h2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨m1 _ h4, h2⟩, fun e => h3 (mem_image.mpr ⟨f l, h4, e⟩),
    m3 _ h4 l h2 rfl, m2 _ h4⟩

variable [Fintype V]

open Classical in
/-- The weight of the pairs of walks that end at the same vertex. -/
noncomputable def redW (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) (x : St V d) : ℝ :=
  ∑ t ∈ wls d r ×ˢ (wls d r ×ˢ wls d r), if Red σ x t.1 t.2.1 t.2.2 then
    ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) else 0

theorem Ex_subset (ρ : ℝ) {L : List V} (h : L.Nodup) :
    Ex ρ (fun M => if ∀ v ∈ L, v ∈ M then 1 else 0) = ρ ^ L.length := by
  have := Ex_cyl ρ (P := L.toFinset) (A := ∅) (by simp)
  rw [List.toFinset_card_of_nodup h, card_empty, pow_zero, mul_one] at this
  rw [← this]
  congr 1; funext M
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  simp [Finset.subset_iff]

/-- **The mean number of coincidences.** -/
theorem Ex_coin_le (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ)
    (x : St V d) : Ex ρ (coin σ ρ r x) ≤ 2 * redW σ ρ r x := by
  classical
  set Tr := wls d r ×ˢ (wls d r ×ˢ wls d r) with hTr
  let e₁ : List (Port d) × List (Port d) × List (Port d) → Finset V → ℝ := fun t M =>
    if ∀ v ∈ (plist t.1 t.2.1 t.2.2).map (endv σ x), v ∈ M then 1 else 0
  let e₂ : List (Port d) × List (Port d) × List (Port d) → Finset V → ℝ := fun t M =>
    if ∀ v ∈ (plist' t.1 t.2.1 t.2.2).map (endv σ x), v ∈ M then 1 else 0
  have e₁0 : ∀ t M, 0 ≤ e₁ t M := fun t M => by simp only [e₁]; split_ifs <;> simp
  have e₂0 : ∀ t M, 0 ≤ e₂ t M := fun t M => by simp only [e₂]; split_ifs <;> simp
  -- pointwise
  have key : ∀ M, coin σ ρ r x M ≤ ∑ t ∈ Tr, if Red σ x t.1 t.2.1 t.2.2 then
      e₁ t M + (if t.2.1 ≠ [] then ρ * e₂ t M else 0) else 0 := by
    intro M
    have nn : ∀ t ∈ Tr, 0 ≤ if Red σ x t.1 t.2.1 t.2.2 then
        e₁ t M + (if t.2.1 ≠ [] then ρ * e₂ t M else 0) else 0 := fun t _ => by
      split_ifs
      · exact add_nonneg (e₁0 _ _) (mul_nonneg h0 (e₂0 _ _))
      · exact add_nonneg (e₁0 _ _) le_rfl
      · exact le_rfl
    rw [coin]
    split_ifs with hinj
    · -- absent positions
      set A := abs' r x.1 (U σ M r x) with hA
      set PP := {p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ p.1.length ≤ p.2.length ∧
        endv σ x p.1 = endv σ x p.2} with hPP
      have h2 := card_sub_image A (endv σ x) List.length
      have h3 : ((A.card : ℝ) - (A.image (endv σ x)).card) ≤ PP.card := by
        have : (A.card : ℝ) ≤ (A.image (endv σ x)).card + PP.card := by exact_mod_cast h2
        linarith
      have ex : ∀ p ∈ PP, ∃ t : List (Port d) × List (Port d) × List (Port d),
          Red σ x t.1 t.2.1 t.2.2 ∧ t.2.1 ≠ [] ∧ t.1 ++ t.2.1 = p.1 ∧ t.1 ++ t.2.2 = p.2 ∧
          ∀ q ∈ plist' t.1 t.2.1 t.2.2, endv σ x q ∈ M := by
        intro p hp
        obtain ⟨h4, h5, h6, h7⟩ := mem_filter.mp hp
        obtain ⟨h8, h9⟩ := mem_product.mp h4
        obtain ⟨g, a, b, k1, k2, k3, k4, k5⟩ := red_of_abs σ M r x hinj h8 h9 h5 h6 h7
        exact ⟨(g, a, b), k1, k2, k3, k4, k5⟩
      choose! t t1 t2 t3 t4 t5 using ex
      have t_inj : Set.InjOn t PP := fun p hp p' hp' h => by
        refine Prod.ext ?_ ?_
        · rw [← t3 p hp, ← t3 p' hp', h]
        · rw [← t4 p hp, ← t4 p' hp', h]
      have t_mem : ∀ p ∈ PP, t p ∈ Tr := fun p hp => by
        obtain ⟨h4, _⟩ := mem_filter.mp hp
        obtain ⟨h8, h9⟩ := mem_product.mp h4
        have l1 := ((mem_abs_U σ M r x _).mp h8).2.1
        have l2 := ((mem_abs_U σ M r x _).mp h9).2.1
        rw [← t3 p hp, List.length_append] at l1
        rw [← t4 p hp, List.length_append] at l2
        exact mem_product.mpr ⟨mem_wls.mpr (by omega), mem_product.mpr
          ⟨mem_wls.mpr (by omega), mem_wls.mpr (by omega)⟩⟩
      calc ρ * ((A.card : ℝ) - (A.image (endv σ x)).card) ≤ ρ * PP.card := by gcongr
        _ = ∑ s ∈ PP.image t, ρ := by rw [sum_const, card_image_of_injOn t_inj, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ PP.image t, if Red σ x s.1 s.2.1 s.2.2 then
            e₁ s M + (if s.2.1 ≠ [] then ρ * e₂ s M else 0) else 0 := by
            refine sum_le_sum fun s hs => ?_
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
            have : e₂ (t p) M = 1 := ite_eq_left fun v hv => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
              exact t5 p hp q hq
            rw [ite_eq_left (t1 p hp), ite_eq_left (t2 p hp), this, mul_one]
            linarith [e₁0 (t p) M]
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s hs _ => nn s hs
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
            exact t_mem p hp
    · -- a repeated present vertex
      obtain ⟨g, a, b, k1, k2, k3⟩ := exists_red σ x (pos r (U σ M r x)) (fun l hl => by
        obtain ⟨h2, h3, h4, h5⟩ := (mem_pos_U σ M r x l).mp hl
        refine ⟨h2, h4, fun p hp => (mem_pos_U σ M r x p).mpr ?_⟩
        obtain ⟨p1, p2⟩ := mem_prl.mp hp
        refine ⟨p1, p2.length_le.trans h3, ?_, fun q hq => ?_⟩
        · obtain ⟨u, rfl⟩ := p2
          have : ∀ (x : St V d) (p u : List (Port d)), nd σ x (p ++ u) → nd σ x p := by
            intro x p
            induction p generalizing x with
            | nil => intros; trivial
            | cons c p ih => intro u h; exact ⟨h.1, ih _ _ h.2⟩
          exact this x p u h4
        · obtain ⟨q1, q2⟩ := mem_prl.mp hq
          exact h5 q (mem_prl.mpr ⟨q1, q2.trans p2⟩)) hinj
      obtain ⟨_, l1, _, m1⟩ := (mem_pos_U σ M r x _).mp k2
      obtain ⟨_, l2, _, m2⟩ := (mem_pos_U σ M r x _).mp k3
      rw [List.length_append] at l1 l2
      have ht : (g, a, b) ∈ Tr := mem_product.mpr ⟨mem_wls.mpr (by simp only; omega), mem_product.mpr
          ⟨mem_wls.mpr (by simp only; omega), mem_wls.mpr (by simp only; omega)⟩⟩
      refine le_trans ?_ (single_le_sum nn ht)
      rw [ite_eq_left k1]
      have : e₁ (g, a, b) M = 1 := ite_eq_left fun v hv => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        rcases (mem_plist k1.1 k1.2.1 hq).1 with h5 | h5
        · exact m1 q h5
        · exact m2 q h5
      rw [this]
      have : 0 ≤ if (g, a, b).2.1 ≠ [] then ρ * e₂ (g, a, b) M else 0 := by
        split_ifs
        · exact mul_nonneg h0 (e₂0 _ _)
        · exact le_rfl
      linarith
  refine (Ex_mono h0 h1 key).trans ?_
  rw [Ex_sum, redW, mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases hR : Red σ x t.1 t.2.1 t.2.2
  · simp only [hR, ite_true]
    have n1 := hR.2.2.2.2.2.2
    have E1 : Ex ρ (e₁ t) = ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) := by
      rw [Ex_subset ρ n1, List.length_map]
      congr 1
      have := plist_length (g := t.1) (a := t.2.1) hR.1; omega
    by_cases ha : t.2.1 = []
    · simp only [ha, ne_eq, not_true, ite_false, add_zero]
      rw [ha] at E1
      rw [show (fun M => e₁ t M) = e₁ t from rfl, E1]
      have := pow_nonneg h0 (t.1.length + ([] : List (Port d)).length + t.2.2.length - 1)
      linarith
    · simp only [ha, ne_eq, not_false_eq_true, ite_true]
      rw [Ex_add, Ex_mul]
      have n2 : ((plist' t.1 t.2.1 t.2.2).map (endv σ x)).Nodup :=
        n1.sublist ((plist'_sublist _ _ _).map _)
      have E2 : ρ * Ex ρ (e₂ t) = ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) := by
        rw [Ex_subset ρ n2, List.length_map, ← pow_succ']
        congr 1
        have := plist'_length (g := t.1) ha hR.1; omega
      rw [E1, E2]
      linarith
  · simp only [hR, ite_false, mul_zero]
    rw [Ex_const]

end
end CubeCount
