/-
The theorem on Hamilton paths in Johnson graphs after vertex deletions.
-/
import Johnson30.Split
import Johnson30.Coordinate
import Johnson30.Pairs
import Johnson30.Finite
import Johnson30.Upper

namespace Johnson30

open Finset

section induction

variable {α : Type*} [DecidableEq α]

/-- The lower bound on sets: `x`-subsets of `x + y` points, at most `x * y - 3` deletions. -/
theorem good : ∀ n x y : ℕ, x + y = n → 2 ≤ x → 2 ≤ y → Good α x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have main : ∀ x y : ℕ, x + y = n → 2 ≤ x → 2 ≤ y → x ≤ y → Good α x y := by
    intro x y hn hx hy hxy
    rcases Nat.lt_or_ge x 3 with h2 | h3
    · obtain rfl : x = 2 := by omega
      rcases (show y = 2 ∨ y = 3 ∨ 4 ≤ y by omega) with rfl | rfl | h4
      · exact good22
      · exact good23
      · exact good_pairs good24 y h4
    · rcases Nat.lt_or_ge y 4 with h2' | h4
      · obtain rfl : x = 3 := by omega
        obtain rfl : y = 3 := by omega
        exact good33
      · intro D hD F hF hf
        rcases coordinate h3 h4 hD hF hf with ⟨i, hi, h0, h1⟩ | ⟨rfl, C, hC, hc, φ, hφ, hs, rfl⟩
        · exact split h3 (by omega) (by omega) (ih (x + (y - 1)) (by omega) x (y - 1) rfl hx (by omega))
            (ih (x - 1 + y) (by omega) (x - 1) y rfl (by omega) hy) hD hF hf hi h0 h1
        · rcases (show x = 3 ∨ x = 4 by omega) with rfl | rfl
          · exact exceptional_conn normal3 model3 hD hC hc hφ hs hF
          · exact exceptional_conn normal4 model4 hD hC hc hφ hs hF
  intro x y hn hx hy
  rcases Nat.le_total x y with h | h
  · exact main x y hn hx hy h
  · exact (main y x (by omega) hy hx h).compl

end induction

/-- From paths as lists of sets to walks in Mathlib's sense. -/
theorem lower_bound {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) (F : Finset (Vertex (k + h) k))
    (hF : #F ≤ k * h - 3) : HamiltonConnected (deleted (k + h) k F) := by
  have hkh : 4 ≤ k * h := Nat.mul_le_mul hk hh
  have hg := good (α := Fin (k + h)) (k + h) k h rfl hk hh univ (by simp)
    (F.image Subtype.val) (fun s hs => by
      obtain ⟨t, _, rfl⟩ := mem_image.1 hs
      exact mem_powersetCard.2 ⟨subset_univ _, t.2⟩)
    (by have := card_image_le (s := F) (f := Subtype.val); omega)
  intro u v huv
  let c : {t // t ∉ F} → Finset (Fin (k + h)) := fun t => t.1.1
  have hcinj : Function.Injective c := fun s t hst => Subtype.ext (Subtype.ext hst)
  have hcm : ∀ t, c t ∈ (univ : Finset (Fin (k + h))).powersetCard k \ F.image Subtype.val := by
    intro t
    refine mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, t.1.2⟩, fun h' => ?_⟩
    obtain ⟨s, hs, hst⟩ := mem_image.1 h'
    exact t.2 (Subtype.ext hst ▸ hs)
  obtain ⟨l, hl⟩ := hg (c u) (hcm u) (c v) (hcm v) (fun e => huv (hcinj e))
  obtain ⟨m, rfl⟩ : ∃ m : List {t // t ∉ F}, m.map c = l := by
    have : l ∈ Set.range (List.map c) := by
      rw [Set.range_list_map]
      intro s hs
      obtain ⟨h1, h2⟩ := mem_sdiff.1 ((hl.mem s).1 hs)
      exact ⟨⟨⟨s, (mem_powersetCard.1 h1).2⟩, fun h' => h2 (mem_image_of_mem _ h')⟩, rfl⟩
    exact this
  have hnd : m.Nodup := hl.nodup.of_map c
  have hmem : ∀ t, t ∈ m := fun t => by
    obtain ⟨s, hs, hst⟩ := List.mem_map.1 ((hl.mem (c t)).2 (hcm t))
    exact hcinj hst ▸ hs
  have hch : m.IsChain (deleted (k + h) k F).Adj := by
    have := hl.chain
    rw [List.isChain_map] at this
    refine this.imp fun s t hst => ?_
    change #(s.1.1 ∩ t.1.1) + 1 = k
    have h1 := card_sdiff_add_card_inter s.1.1 t.1.1
    have h2 : #(s.1.1 \ t.1.1) = 1 := hst.1
    have h3 := s.1.2
    omega
  have hne : m ≠ [] := List.ne_nil_of_mem (hmem u)
  have hhead : m.head hne = u := by
    have := hl.head
    rw [List.head?_map, List.head?_eq_some_head hne, Option.map_some, Option.some.injEq] at this
    exact hcinj this
  have hlast : m.getLast hne = v := by
    have := hl.last
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, Option.map_some,
      Option.some.injEq] at this
    exact hcinj this
  refine ⟨(SimpleGraph.Walk.ofSupport m hne hch).copy hhead hlast, ?_⟩
  have hs : ((SimpleGraph.Walk.ofSupport m hne hch).copy hhead hlast).support = m := by
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
  exact (SimpleGraph.Walk.IsPath.mk' (by rw [hs]; exact hnd)).isHamiltonian_of_mem
    (fun t => by rw [hs]; exact hmem t)

/-- **Theorem.** For `k, h ≥ 2` the greatest number of arbitrary vertex deletions after which the
Johnson graph `J(k + h, k)` is always still Hamilton-connected is `k * h - 3`. -/
theorem johnson_vertex_deletion : VertexDeletionTheorem := by
  intro k h hk hh
  refine ⟨fun F hF => lower_bound hk hh F hF, fun m hm => ?_⟩
  obtain ⟨F, hF, hn⟩ := upper_bound hk hh
  by_contra hcon
  exact hn (hm F (by omega))

/-- The two halves: at most `k * h - 3` deletions never destroy Hamilton connectivity, and some
`k * h - 2` deletions do. -/
theorem johnson_vertex_deletion' (k h : ℕ) (hk : 2 ≤ k) (hh : 2 ≤ h) :
    (∀ F : Finset (Vertex (k + h) k), F.card ≤ k * h - 3 →
      HamiltonConnected (deleted (k + h) k F)) ∧
    ∃ F : Finset (Vertex (k + h) k), F.card = k * h - 2 ∧
      ¬ HamiltonConnected (deleted (k + h) k F) := by
  refine ⟨fun F hF => lower_bound hk hh F hF, ?_⟩
  obtain ⟨F, hF, hn⟩ := upper_bound hk hh
  refine ⟨F, le_antisymm hF ?_, hn⟩
  by_contra hcon
  exact hn (lower_bound hk hh F (by omega))

end Johnson30
