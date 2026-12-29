/-
Hamilton paths of a relation on a finite set, as lists.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

namespace Johnson30

variable {β γ : Type*}

/-- The list `l` is a path from `a` to `b` along `r`, visiting each element of `S` once. -/
structure IsHP (r : β → β → Prop) (S : Finset β) (a b : β) (l : List β) : Prop where
  nodup : l.Nodup
  mem : ∀ v, v ∈ l ↔ v ∈ S
  chain : l.IsChain r
  head : l.head? = some a
  last : l.getLast? = some b

def HP (r : β → β → Prop) (S : Finset β) (a b : β) : Prop := ∃ l, IsHP r S a b l

/-- Any two distinct elements of `S` are the ends of such a path. -/
def HConn (r : β → β → Prop) (S : Finset β) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → HP r S a b

theorem HP.symm {r : β → β → Prop} (hr : ∀ a b, r a b → r b a) {S : Finset β} {a b : β}
    (h : HP r S a b) : HP r S b a := by
  obtain ⟨l, h⟩ := h
  refine ⟨l.reverse, by simpa using h.nodup, by simpa using h.mem, ?_, by simpa using h.last,
    by simpa using h.head⟩
  rw [List.isChain_reverse]
  exact h.chain.imp (fun a b hab => hr a b hab)

theorem HP.image [DecidableEq γ] {r : β → β → Prop} {r' : γ → γ → Prop} {S : Finset β} {a b : β}
    (f : β → γ) (hf : Set.InjOn f S) (hr : ∀ x ∈ S, ∀ y ∈ S, r x y → r' (f x) (f y))
    (h : HP r S a b) : HP r' (S.image f) (f a) (f b) := by
  obtain ⟨l, h⟩ := h
  refine ⟨l.map f, ?_, ?_, ?_, by simp [h.head], by simp [h.last]⟩
  · refine (List.nodup_map_iff_inj_on h.nodup).2 fun x hx y hy hxy => ?_
    exact hf ((h.mem x).1 hx) ((h.mem y).1 hy) hxy
  · intro v; simp [h.mem]
  · rw [List.isChain_map]
    exact h.chain.imp_of_mem_imp fun x y hx hy hxy =>
      hr x ((h.mem x).1 hx) y ((h.mem y).1 hy) hxy

theorem HConn.image [DecidableEq γ] {r : β → β → Prop} {r' : γ → γ → Prop} {S : Finset β}
    (f : β → γ) (hf : Set.InjOn f S) (hr : ∀ x ∈ S, ∀ y ∈ S, r x y → r' (f x) (f y))
    (h : HConn r S) : HConn r' (S.image f) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  exact (h x hx y hy (fun e => hab (by rw [e]))).image f hf hr

theorem HP.single {r : β → β → Prop} (a : β) : HP r {a} a a :=
  ⟨[a], by simp, by simp, by simp, by simp, by simp⟩

/-- Join two paths by an edge. -/
theorem HP.append [DecidableEq β] {r : β → β → Prop} {S T : Finset β} {a u v b : β}
    (h : HP r S a u) (h' : HP r T v b) (huv : r u v) (hd : Disjoint S T) :
    HP r (S ∪ T) a b := by
  obtain ⟨l, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  refine ⟨l ++ m, ?_, ?_, ?_, by simp [h.head], by simp [h'.last]⟩
  · refine List.nodup_append'.2 ⟨h.nodup, h'.nodup, fun x hx hx' => ?_⟩
    exact Finset.disjoint_left.1 hd ((h.mem x).1 hx) ((h'.mem x).1 hx')
  · intro x; simp [h.mem, h'.mem]
  · refine h.chain.append h'.chain ?_
    intro x hx y hy
    rw [h.last] at hx; rw [h'.head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy; exact huv

/-- Replace a step `u, v` of a path by a path of another set. -/
theorem HP.splice [DecidableEq β] {r : β → β → Prop} {S T : Finset β} {a b u v u' v' : β}
    {l₁ l₂ : List β} (h : IsHP r S a b (l₁ ++ u :: v :: l₂)) (h' : HP r T u' v')
    (hu : r u u') (hv : r v' v) (hd : Disjoint S T) : HP r (S ∪ T) a b := by
  obtain ⟨m, h'⟩ := h'
  have hdm : ∀ x, x ∈ l₁ ++ u :: v :: l₂ → x ∈ m → False := fun x hx hx' =>
    Finset.disjoint_left.1 hd ((h.mem x).1 hx) ((h'.mem x).1 hx')
  have hperm : (l₁ ++ u :: (m ++ v :: l₂)).Perm ((l₁ ++ u :: v :: l₂) ++ m) := by
    have : (l₁ ++ u :: (m ++ v :: l₂)) = (l₁ ++ [u]) ++ (m ++ v :: l₂) := by simp
    rw [this]
    have e : (l₁ ++ u :: v :: l₂) ++ m = (l₁ ++ [u]) ++ (v :: l₂ ++ m) := by simp
    rw [e]
    exact List.Perm.append_left _ List.perm_append_comm
  refine ⟨l₁ ++ u :: (m ++ v :: l₂), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hperm.nodup_iff]
    exact List.nodup_append'.2 ⟨h.nodup, h'.nodup, fun x hx hx' => hdm x hx hx'⟩
  · intro x
    rw [hperm.mem_iff, List.mem_append, h.mem, h'.mem, Finset.mem_union]
  · have hc := h.chain
    rw [List.isChain_append_cons_cons] at hc
    obtain ⟨c1, _, c2⟩ := hc
    have e : l₁ ++ u :: (m ++ v :: l₂) = (l₁ ++ [u]) ++ (m ++ v :: l₂) := by simp
    rw [e]
    refine c1.append (h'.chain.append c2 ?_) ?_
    · intro x hx y hy
      rw [h'.last] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx; subst hy; exact hv
    · intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq, List.head?_append, h'.head] at hx hy
      subst hx; subst hy; exact hu
  · have := h.head
    cases l₁ <;> simpa using this
  · have := h.last
    have e : l₁ ++ u :: (m ++ v :: l₂) = (l₁ ++ u :: m) ++ v :: l₂ := by simp
    have e' : l₁ ++ u :: v :: l₂ = (l₁ ++ [u]) ++ v :: l₂ := by simp
    rw [e', List.getLast?_append_of_ne_nil _ (by simp)] at this
    rw [e, List.getLast?_append_of_ne_nil _ (by simp)]
    exact this

/-- In a clique every order works. -/
theorem HP.clique [DecidableEq β] {r : β → β → Prop} {S : Finset β} {a b : β}
    (hr : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    HP r S a b := by
  have hnd : (a :: (((S.erase a).erase b).toList ++ [b])).Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [hab], ?_⟩
    refine List.nodup_append'.2 ⟨Finset.nodup_toList _, by simp, ?_⟩
    intro x hx hx'
    simp only [List.mem_singleton] at hx'
    subst hx'
    simp at hx
  have hmem : ∀ v, v ∈ (a :: (((S.erase a).erase b).toList ++ [b])) ↔ v ∈ S := by
    intro v
    simp only [List.mem_cons, List.mem_append, Finset.mem_toList, Finset.mem_erase,
      List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨_, _, h⟩ | rfl) <;> assumption
    · intro h
      by_cases h1 : v = a
      · exact Or.inl h1
      · by_cases h2 : v = b
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨h2, h1, h⟩)
  refine ⟨_, hnd, hmem, ?_, by simp, ?_⟩
  · have hp : List.Pairwise (fun x y => x ≠ y) (a :: (((S.erase a).erase b).toList ++ [b])) := hnd
    refine (hp.imp_of_mem (S := r) ?_).isChain
    intro x y hx hy hxy
    exact hr x ((hmem x).1 hx) y ((hmem y).1 hy) hxy
  · rw [← List.cons_append, List.getLast?_append]; simp

theorem HConn.clique [DecidableEq β] {r : β → β → Prop} {S : Finset β}
    (hr : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y) : HConn r S :=
  fun _ ha _ hb hab => HP.clique hr ha hb hab

theorem IsHP.length_eq [DecidableEq β] {r : β → β → Prop} {S : Finset β} {a b : β} {l : List β}
    (h : IsHP r S a b l) : l.length = S.card := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  congr 1
  ext v; simp [h.mem]

theorem IsHP.sum_eq [DecidableEq β] {r : β → β → Prop} {S : Finset β} {a b : β} {l : List β}
    (h : IsHP r S a b l) (c : β → ℕ) : (l.map c).sum = ∑ x ∈ S, c x := by
  have : S = l.toFinset := by ext v; simp [h.mem]
  rw [this, List.sum_toFinset c h.nodup]

/-- If the weights are small on average, some step has small weight. -/
theorem exists_light_step (c : β → ℕ) (x : ℕ) :
    ∀ l : List β, 2 * (l.map c).sum < x * (l.length - 1) →
      ∃ l₁ u v l₂, l = l₁ ++ u :: v :: l₂ ∧ c u + c v < x := by
  have key : ∀ (l : List β) (a : β),
      (∀ l₁ u v l₂, a :: l = l₁ ++ u :: v :: l₂ → x ≤ c u + c v) →
      x * l.length + c a ≤ 2 * ((a :: l).map c).sum := by
    intro l
    induction l with
    | nil => intro a _; simp; omega
    | cons b t ih =>
      intro a h
      have h1 := ih b (fun l₁ u v l₂ e => h (a :: l₁) u v l₂ (by rw [e]; rfl))
      have h2 := h [] a b t rfl
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
      nlinarith
  intro l hl
  by_contra hcon
  push Not at hcon
  cases l with
  | nil => simp at hl
  | cons a t =>
    have := key t a hcon
    simp only [List.length_cons, Nat.add_sub_cancel] at hl
    omega

/-- Each member of a path with at least two vertices has a neighbour on the path. -/
theorem exists_step_at {l : List β} {e : β} (he : e ∈ l) (hl : 2 ≤ l.length) :
    ∃ l₁ u v l₂, l = l₁ ++ u :: v :: l₂ ∧ (e = u ∨ e = v) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  cases t with
  | cons v t => exact ⟨s, e, v, t, rfl, Or.inl rfl⟩
  | nil =>
    rcases List.eq_nil_or_concat s with rfl | ⟨s', u, rfl⟩
    · simp at hl
    · exact ⟨s', u, e, [], by simp, Or.inr rfl⟩

end Johnson30
