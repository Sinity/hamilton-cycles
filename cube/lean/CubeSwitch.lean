import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Tauto

/-! Finite switching bounds for undirected Hamilton cycles of Q_(p+1).
The base edge (i,x) starts at x with bit i zero. Each edge occurs once.
The two inputs record only the horizontal edges outside the fixed patch. -/
namespace CubeSwitch
open Finset
noncomputable section
open scoped Classical
abbrev V (p : ℕ) := Fin p → Bool
abbrev E (p : ℕ) := Fin p × V p
abbrev Layer (p : ℕ) := Finset (E p)
variable {p : ℕ}

def edges (p : ℕ) : Layer p := univ.filter fun e => e.2 e.1 = false

theorem edges_card (p : ℕ) : (edges p).card = p * 2^(p-1) := by
  unfold edges
  rw [← univ_product_univ, card_filter, sum_product]
  have aux (i : Fin p) : #{x : V p | x i = false} = 2^(p-1) := by
    have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset Bool) i (mem_univ false)
    rw [Fintype.piFinset_univ] at h
    simpa using h
  calc
    _ = ∑ _i : Fin p, 2^(p-1) := by
      apply sum_congr rfl
      intro i _
      simpa only [card_filter] using aux i
    _ = _ := by simp

def tip (e : E p) : V p := Function.update e.2 e.1 true
def ends (m : Layer p) := m.biUnion fun e => ({e.2, tip e} : Finset (V p))

/-- Perfect matchings on the specified support, for support size 2k. -/
def completions (k : ℕ) (s : Finset (V p)) :=
  ((edges p).powersetCard k).filter fun m => ends m = s

def choices (p k B : ℕ) :=
  ((edges p).powersetCard k).filter fun m =>
    (ends m).card = 2*k ∧ (completions k (ends m)).card ≤ B

structure Graph (p : ℕ) where
  low : Layer p
  high : Layer p
  rungs : Finset (V p)
  deriving DecidableEq, Fintype

def Graph.adj (g : Graph p) (a b : Bool × V p) : Prop :=
  (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ a.2 ∈ g.rungs) ∨
  (a.1 = b.1 ∧ ∃ e ∈ (if a.1 then g.high else g.low),
    (a.2 = e.2 ∧ b.2 = tip e) ∨ (b.2 = e.2 ∧ a.2 = tip e))

def Hamilton (g : Graph p) : Prop :=
  g.low ⊆ edges p ∧ g.high ⊆ edges p ∧
  (∀ a, #{b | g.adj a b} = 2) ∧
  (∀ a b, Relation.ReflTransGen g.adj a b)

def tours (p : ℕ) := (univ : Finset (Graph p)).filter Hamilton

def switch (g : Graph p) (m : Layer p) : Graph p :=
  ⟨g.low \ m, g.high \ m, g.rungs ∪ ends m⟩

/-- A is the set of horizontal positions outside S. D is S ∪ S'.
Inputs are the restrictions of the two factors to A. -/
structure Patch (p : ℕ) where
  A : Layer p
  D : Finset (V p)
  family : Finset (Layer p)
  join : Layer p → Layer p → Graph p
  agrees : ∀ x ∈ family, ∀ y ∈ family,
    (join x y).low ∩ A = x ∧ (join x y).high ∩ A = y ∧
    (join x y).rungs ⊆ D ∧ Hamilton (join x y)

namespace Patch
variable (P : Patch p) (k B : ℕ)
def rows (m : Layer p) := P.family.filter fun x => m ⊆ x ∧ Disjoint (ends m) P.D
def supply (x : Layer p) := (choices p k B).filter fun m => m ⊆ x ∧ Disjoint (ends m) P.D
def triples := (choices p k B).sigma fun m => P.rows m ×ˢ P.rows m
abbrev Input (p : ℕ) := Σ _ : Layer p, Layer p × Layer p
def output (t : Input p) := switch (P.join t.2.1 t.2.2) t.1
def outputs := (P.triples k B).image P.output

theorem read_back (t : Input p) (ht : t ∈ P.triples k B) :
    (P.output t).rungs \ P.D = ends t.1 ∧
    ((P.output t).low ∩ P.A) ∪ t.1 = t.2.1 ∧
    ((P.output t).high ∩ P.A) ∪ t.1 = t.2.2 := by
  obtain ⟨_, hx, hy⟩ := show t.1 ∈ choices p k B ∧ t.2.1 ∈ P.rows t.1 ∧
      t.2.2 ∈ P.rows t.1 by simpa [triples] using ht
  obtain ⟨h₁, h₂, hd⟩ := mem_filter.mp hx
  obtain ⟨h₃, h₄, _⟩ := mem_filter.mp hy
  obtain ⟨hl, hh, hr, _⟩ := P.agrees _ h₁ _ h₃
  have back (u x m : Layer p) (h : u ∩ P.A = x) (hm : m ⊆ x) :
      ((u \ m) ∩ P.A) ∪ m = x := by
    subst x
    ext e
    have he := @hm e
    simp only [mem_union, mem_inter, mem_sdiff] at he ⊢
    tauto
  refine ⟨?_, back _ _ _ hl h₂, back _ _ _ hh h₄⟩
  ext v
  have hdis : v ∈ ends t.1 → v ∉ P.D := fun h => disjoint_left.mp hd h
  have hsub := @hr v
  simp only [output, switch, mem_sdiff, mem_union]
  tauto

theorem multiplicity (g : Graph p) :
    #{t ∈ P.triples k B | P.output t = g} ≤ B := by
  let s := (P.triples k B).filter fun t => P.output t = g
  change s.card ≤ B
  by_cases h : s.Nonempty
  · have info (t : Input p) (ht : t ∈ s) :
        t.1 ∈ completions k (g.rungs \ P.D) ∧
        (completions k (g.rungs \ P.D)).card ≤ B ∧
        (g.low ∩ P.A) ∪ t.1 = t.2.1 ∧ (g.high ∩ P.A) ∪ t.1 = t.2.2 := by
      obtain ⟨ht', he⟩ := mem_filter.mp ht
      have hr := P.read_back k B t ht'
      rw [he] at hr
      obtain ⟨hm, _, hb⟩ := mem_filter.mp (mem_sigma.mp ht').1
      rw [hr.1]
      exact ⟨mem_filter.mpr ⟨hm, rfl⟩, hb, hr.2⟩
    obtain ⟨a, ha⟩ := h
    refine le_trans (card_le_card_of_injOn Sigma.fst (fun t ht => (info t ht).1) ?_)
      (info a ha).2.1
    rintro ⟨m,x,y⟩ ht ⟨n,u,v⟩ hu e
    have h₁ := (info _ ht).2.2
    have h₂ := (info _ hu).2.2
    change m = n at e
    subst n
    have ex : x = u := h₁.1.symm.trans h₂.1
    have ey : y = v := h₁.2.symm.trans h₂.2
    subst u
    subst v
    rfl
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem output_count (L : ℕ) (hs : ∀ x ∈ P.family, L ≤ (P.supply k B x).card) :
    (P.family.card * L)^2 ≤ ((p * 2^(p-1)).choose k * B) * (P.outputs k B).card := by
  have mass : P.family.card * L ≤ ∑ m ∈ choices p k B, (P.rows m).card := by
    calc
      _ = ∑ _x ∈ P.family, L := by simp
      _ ≤ ∑ x ∈ P.family, (P.supply k B x).card := sum_le_sum hs
      _ = _ := by simp only [supply, rows, card_filter]; rw [sum_comm]
  have cap : (choices p k B).card ≤ (p * 2^(p-1)).choose k := by
    rw [← edges_card, ← card_powersetCard]
    exact card_filter_le _ _
  have pairs : (P.triples k B).card = ∑ m ∈ choices p k B, (P.rows m).card ^ 2 := by
    simp [triples, card_sigma, card_product, sq]
  have cs := sum_mul_sq_le_sq_mul_sq (choices p k B) (fun _ => 1 : Layer p → ℕ)
    (fun m => (P.rows m).card)
  simp only [one_mul, one_pow, sum_const, Nat.nsmul_eq_mul, mul_one, ← pairs] at cs
  rw [mul_assoc]
  exact (Nat.pow_le_pow_left mass 2).trans (cs.trans (Nat.mul_le_mul cap
    (card_le_mul_card_image (f := P.output) _ B (fun g _ => P.multiplicity k B g))))
end Patch

def shared (g : Graph p) := g.low ∩ g.high

def undo (g : Graph p) (m : Layer p) : Graph p :=
  ⟨g.low ∪ m, g.high ∪ m, g.rungs \ ends m⟩

/-- Only the local restoration witness is required. No multiplicity assumption. -/
def Restorable (r : ℕ) (g : Graph p) : Prop :=
  ∃ m : Layer p, m.card ≤ r ∧ ends m ⊆ g.rungs ∧ Disjoint m g.low ∧
    Disjoint m g.high ∧ Hamilton (undo g m)

def budget (s r : ℕ) := ∑ i ∈ range (r+1), (s+r).choose i

def codes (r : ℕ) (h : Graph p) :=
  (range (r+1)).biUnion fun i => (shared h).powersetCard i

theorem restore_count (G : Finset (Graph p)) (s r : ℕ)
    (hg : ∀ g ∈ G, (shared g).card ≤ s ∧ Restorable r g) :
    G.card ≤ (tours p).card * budget s r := by
  let T := (tours p).filter fun h => (shared h).card ≤ s+r
  let decode := fun h : Graph p => (codes r h).image (switch h)
  have cover : G ⊆ T.biUnion decode := by
    intro g h
    obtain ⟨hb, m, hm, he, hl, hh, ht⟩ := hg g h
    have eq : shared (undo g m) = shared g ∪ m := by
      ext e
      simp only [shared, undo, mem_inter, mem_union]
      tauto
    have bound : (shared (undo g m)).card ≤ s+r := by
      rw [eq]
      exact (card_union_le _ _).trans (Nat.add_le_add hb hm)
    refine mem_biUnion.mpr ⟨undo g m, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, ht⟩, bound⟩, mem_image.mpr ⟨m, ?_, ?_⟩⟩
    · refine mem_biUnion.mpr ⟨m.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨?_, rfl⟩⟩
      rw [eq]
      exact subset_union_right
    · have erase (u : Layer p) (hd : Disjoint m u) : (u ∪ m) \ m = u := by
        ext e
        have hne : e ∈ m → e ∉ u := fun h => disjoint_left.mp hd h
        simp only [mem_sdiff, mem_union]
        tauto
      simp only [switch, undo, erase _ hl, erase _ hh, sdiff_union_of_subset he]
  have cost (h : Graph p) (hh : h ∈ T) : (decode h).card ≤ budget s r := by
    refine card_image_le.trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (mem_filter.mp hh).2
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul T decode _ cost).trans
    (Nat.mul_le_mul_right _ (card_filter_le _ _)))

/-- Finite switching inequality including exceptional outputs and the
cost of encoding the switches undone to recover a Hamilton cycle. -/
theorem Patch.tour_bound (P : Patch p) (k B L s r X : ℕ)
    (hs : ∀ x ∈ P.family, L ≤ (P.supply k B x).card)
    (bad : Finset (Graph p)) (hx : bad.card ≤ X)
    (hr : ∀ g ∈ P.outputs k B, g ∉ bad → (shared g).card ≤ s ∧ Restorable r g) :
    (P.family.card * L)^2 ≤ ((p * 2^(p-1)).choose k * B) *
      (X + (tours p).card * budget s r) := by
  have h := restore_count (P.outputs k B \ bad) s r fun g hg =>
    hr g (mem_sdiff.mp hg).1 (mem_sdiff.mp hg).2
  apply (P.output_count k B L hs).trans
  apply Nat.mul_le_mul_left
  have hsub : P.outputs k B ⊆ bad ∪ (P.outputs k B \ bad) := by
    intro g hg
    simp only [mem_union, mem_sdiff]
    tauto
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hx h))

/-- Undoing all k switches always works. A small repair is needed only
to improve the loss in this unconditional version for joined families. -/
theorem Patch.full_repair (P : Patch p) (k B : ℕ) (g : Graph p)
    (hg : g ∈ P.outputs k B) :
    (shared g).card ≤ p * 2^(p-1) - k ∧ Restorable k g := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
  obtain ⟨hc, hxy⟩ := mem_sigma.mp ht
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  obtain ⟨h₁, h₂, hd⟩ := mem_filter.mp hx
  obtain ⟨h₃, h₄, _⟩ := mem_filter.mp hy
  obtain ⟨hl, hh, hr, hJ⟩ := P.agrees _ h₁ _ h₃
  let j := P.join t.2.1 t.2.2
  rw [← hl] at h₂
  rw [← hh] at h₄
  have l : t.1 ⊆ j.low := h₂.trans inter_subset_left
  have u : t.1 ⊆ j.high := h₄.trans inter_subset_left
  have d : Disjoint j.rungs (ends t.1) := hd.symm.mono_left hr
  have size := (mem_powersetCard.mp (mem_filter.mp hc).1).2
  change (shared (switch j t.1)).card ≤ _ ∧ Restorable k (switch j t.1)
  constructor
  · have sub : shared (switch j t.1) ⊆ j.low \ t.1 := inter_subset_left
    apply (card_le_card sub).trans
    rw [card_sdiff_of_subset l, size, ← edges_card]
    exact Nat.sub_le_sub_right (card_le_card hJ.1) _
  · refine ⟨t.1, size.le, subset_union_right, disjoint_sdiff_self_right,
      disjoint_sdiff_self_right, ?_⟩
    have rev : undo (switch j t.1) t.1 = j := by
      simp only [undo, switch, sdiff_union_of_subset l, sdiff_union_of_subset u,
        union_sdiff_cancel_right d]
    rw [rev]
    exact hJ

theorem Patch.all_switches_bound (P : Patch p) (k B L : ℕ)
    (hs : ∀ x ∈ P.family, L ≤ (P.supply k B x).card) :
    (P.family.card * L)^2 ≤ ((p * 2^(p-1)).choose k * B) *
      ((tours p).card * budget (p * 2^(p-1) - k) k) := by
  simpa only [zero_add] using P.tour_bound k B L (p * 2^(p-1) - k) k 0 hs ∅
    (by simp) (fun g hg _ => P.full_repair k B g hg)

/-- The empty switch loses no multiplicity, even if the family is empty. -/
theorem Patch.zero_switch (P : Patch p) : P.family.card ^ 2 ≤ (tours p).card := by
  have one (x : Layer p) : 1 ≤ (P.supply 0 1 x).card := by
    apply card_pos.mpr
    refine ⟨∅, ?_⟩
    simp [supply, choices, completions, ends]
    exact (card_filter_le _ _).trans (by simp)
  simpa [budget] using P.all_switches_bound 0 1 1 (fun x _ => one x)

end
end CubeSwitch
