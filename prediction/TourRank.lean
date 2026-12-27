import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A finite inequality for the ranks along Hamilton paths and tours

`rank G l y` is the number of neighbours of `y` that come after `y` in the vertex order `l`.
Any scores in `[0,1]`, one for each vertex and rank, have a total over all Hamilton paths
from a fixed start that is at most a product over the vertices.
-/

open Finset Real

namespace TourRank

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbours of `y` that come strictly after `y` in the order `l`. -/
def rank (l : List V) (y : V) : ℕ := #{z | G.Adj y z ∧ l.idxOf y < l.idxOf z}

/-- `l` lists every vertex once, starts at `o`, and moves along edges. -/
structure IsPathFrom (o : V) (l : List V) : Prop where
  nodup : l.Nodup
  mem : ∀ v, v ∈ l
  head : l.head? = some o
  chain : l.IsChain G.Adj

/-- Product of the scores of a list, each vertex scored by its later neighbours. -/
def weight (a : V → ℕ → ℝ) : List V → ℝ
  | [] => 1
  | y :: t => a y #{z ∈ t.toFinset | G.Adj y z} * weight a t

/-- One induction for all path sums. `U` is the set of unvisited vertices and `x` the current one.
`f x l` is the weight of continuing along `l`, with factor `c x U y` for the step to `y`,
and `Φ` is a potential that pays for one step. -/
theorem path_sum_le (f : V → List V → ℝ) (c : V → Finset V → V → ℝ) (Φ : V → Finset V → ℝ)
    (hc : ∀ x U y, 0 ≤ c x U y) (f0 : ∀ x, 0 ≤ f x []) (hf0 : ∀ x, f x [] ≤ Φ x ∅)
    (hf : ∀ x y t, y ∉ t → f x (y :: t) = c x (insert y t.toFinset) y * f y t)
    (hΦ : ∀ x U, x ∉ U → U.Nonempty →
      ∑ y ∈ U with G.Adj x y, c x U y * Φ y (U.erase y) ≤ Φ x U) (n : ℕ) :
    ∀ (U : Finset V) (x : V) (T : Finset (List V)), #U = n → x ∉ U →
      (∀ l ∈ T, l.Nodup ∧ l.toFinset = U ∧ (x :: l).IsChain G.Adj) →
      ∑ l ∈ T, f x l ≤ Φ x U := by
  induction n with
  | zero =>
    intro U x T hU _ hT
    obtain rfl := card_eq_zero.mp hU
    have hsub : T ⊆ {[]} := fun l hl => by
      have := (hT l hl).2.1
      simpa using (List.toFinset_eq_empty_iff l).mp this
    calc ∑ l ∈ T, f x l ≤ ∑ l ∈ ({[]} : Finset (List V)), f x l :=
          sum_le_sum_of_subset_of_nonneg hsub (by simp [f0])
      _ ≤ _ := by simpa using hf0 x
  | succ n ih =>
    intro U x T hU hx hT
    set S : Finset V := {y ∈ U | G.Adj x y} with hS
    have hne : U.Nonempty := card_pos.mp (by omega)
    -- every list starts with an unvisited neighbour of `x`
    have hmaps : ∀ l ∈ T, l.headD x ∈ S := by
      intro l hl
      obtain ⟨h1, h2, h3⟩ := hT l hl
      cases l with
      | nil => simp at h2; exact absurd h2.symm hne.ne_empty
      | cons y t =>
        rw [List.isChain_cons_cons] at h3
        simp only [List.headD_cons, hS, mem_filter]
        exact ⟨by rw [← h2]; simp, h3.1⟩
    have fiber : ∀ y ∈ S, ∑ l ∈ T with l.headD x = y, f x l ≤ c x U y * Φ y (U.erase y) := by
      intro y hy
      obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
      have hform : ∀ l ∈ T.filter (fun l => l.headD x = y), l = y :: l.tail := by
        intro l hl
        obtain ⟨hl, h⟩ := mem_filter.mp hl
        cases l with
        | nil => have h2 := (hT _ hl).2.1; simp at h2; exact absurd h2.symm hne.ne_empty
        | cons u t => simp at h; simp [h]
      set T' := (T.filter (fun l => l.headD x = y)).image List.tail with hT'
      have himg : T.filter (fun l => l.headD x = y) = T'.image (List.cons y) := by
        rw [hT', image_image]
        ext l
        constructor
        · intro hl
          exact mem_image.mpr ⟨l, hl, (hform l hl).symm⟩
        · intro hl
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
          simpa only [Function.comp, ← hform m hm] using hm
      have hprop : ∀ t ∈ T', y ∉ t ∧ t.Nodup ∧ t.toFinset = U.erase y ∧
          (y :: t).IsChain G.Adj := by
        intro t ht
        have : y :: t ∈ T.filter (fun l => l.headD x = y) := by
          rw [himg]; exact mem_image_of_mem _ ht
        obtain ⟨h1, h2, h3⟩ := hT _ (mem_filter.mp this).1
        rw [List.nodup_cons] at h1
        refine ⟨h1.1, h1.2, ?_, (List.isChain_cons_cons.mp h3).2⟩
        rw [← h2, List.toFinset_cons, erase_insert (by simpa using h1.1)]
      have step := ih (U.erase y) y T' (by rw [card_erase_of_mem hyU, hU]; rfl)
        (notMem_erase _ _) (fun t ht => (hprop t ht).2)
      calc ∑ l ∈ T with l.headD x = y, f x l
          = ∑ t ∈ T', c x U y * f y t := by
            rw [himg, sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
            exact sum_congr rfl fun t ht => by
              rw [hf x y t (hprop t ht).1, (hprop t ht).2.2.1, insert_erase hyU]
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left step (hc _ _ _)
    calc ∑ l ∈ T, f x l = ∑ y ∈ S, ∑ l ∈ T with l.headD x = y, f x l :=
          (sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ y ∈ S, c x U y * Φ y (U.erase y) := sum_le_sum fiber
      _ ≤ _ := hΦ x U hx hne

/-- Scores of a vertex by its number of unvisited neighbours, with a potential `b`. -/
theorem weight_sum_le (a b : V → ℕ → ℝ) (ha : ∀ y j, 0 ≤ a y j) (hb : ∀ y j, 0 < b y j)
    (hab : ∀ y j, b y j * exp (a y j / b y j) ≤ b y (j + 1))
    (U : Finset V) (x : V) (T : Finset (List V)) (hx : x ∉ U)
    (hT : ∀ l ∈ T, l.Nodup ∧ l.toFinset = U ∧ (x :: l).IsChain G.Adj) :
    ∑ l ∈ T, weight G a l ≤
      ∏ y ∈ U, (b y (#{z ∈ U | G.Adj y z} + if G.Adj x y then 1 else 0) * exp (-1)) := by
  refine path_sum_le G (fun _ l => weight G a l) (fun _ U y => a y #{z ∈ U | G.Adj y z})
    (fun x U => ∏ y ∈ U, (b y (#{z ∈ U | G.Adj y z} + if G.Adj x y then 1 else 0) * exp (-1)))
    (fun _ _ _ => ha _ _) (fun _ => zero_le_one) (fun _ => by simp [weight]) ?_ ?_ _
    U x T rfl hx hT
  · intro _ y t _
    simp only [weight]
    rw [filter_insert, ite_eq_right (G.loopless.irrefl y)]
  intro x U hx _
  set k : V → ℕ := fun y => #{z ∈ U | G.Adj y z} with hk
  set β : V → ℝ := fun y => b y (k y) * exp (-1) with hβ
  have hβ0 : ∀ y, 0 < β y := fun y => mul_pos (hb _ _) (exp_pos _)
  have term : ∀ y ∈ ({y ∈ U | G.Adj x y} : Finset V), a y (k y) *
      ∏ z ∈ U.erase y, (b z (#{u ∈ U.erase y | G.Adj z u} + if G.Adj y z then 1 else 0) * exp (-1))
      = exp 1 * (a y (k y) / b y (k y)) * ∏ z ∈ U, β z := by
    intro y hy
    obtain ⟨hyU, _⟩ := mem_filter.mp hy
    have hidx : ∀ z ∈ U.erase y,
        #{u ∈ U.erase y | G.Adj z u} + (if G.Adj y z then 1 else 0) = k z := by
      intro z _
      by_cases h : G.Adj y z
      · have hy' : y ∈ ({u ∈ U | G.Adj z u} : Finset V) := mem_filter.mpr ⟨hyU, h.symm⟩
        rw [ite_eq_left h, filter_erase, card_erase_add_one hy']
      · have hy' : y ∉ ({u ∈ U | G.Adj z u} : Finset V) := fun h' =>
          h (mem_filter.mp h').2.symm
        rw [ite_eq_right h, filter_erase, erase_eq_of_notMem hy', add_zero]
    rw [prod_congr rfl fun z hz => by rw [hidx z hz], ← mul_prod_erase U β hyU]
    have h1 := (hb y (k y)).ne'
    have h2 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
    have h3 : exp 1 * (a y (k y) / b y (k y)) * (β y * ∏ z ∈ U.erase y, β z)
        = (exp 1 * exp (-1)) * (a y (k y) / b y (k y) * b y (k y)) * ∏ z ∈ U.erase y, β z := by
      simp only [hβ]; ring
    rw [h3, h2, div_mul_cancel₀ _ h1, one_mul]
  have hP : 0 < ∏ z ∈ U, β z := prod_pos fun z _ => hβ0 z
  rw [sum_congr rfl term, ← sum_mul, ← mul_sum]
  calc (exp 1 * ∑ y ∈ U with G.Adj x y, a y (k y) / b y (k y)) * ∏ z ∈ U, β z
      ≤ exp (∑ y ∈ U with G.Adj x y, a y (k y) / b y (k y)) * ∏ z ∈ U, β z := by
        refine mul_le_mul_of_nonneg_right ?_ hP.le
        set s := ∑ y ∈ U with G.Adj x y, a y (k y) / b y (k y)
        have h := add_one_le_exp (s - 1)
        calc exp 1 * s ≤ exp 1 * exp (s - 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ = exp s := by rw [← exp_add]; congr 1; ring
    _ = ∏ y ∈ U, ((if G.Adj x y then exp (a y (k y) / b y (k y)) else 1) * β y) := by
        rw [exp_sum, prod_filter, ← prod_mul_distrib]
    _ ≤ _ := by
        refine prod_le_prod₀ (fun y _ => ?_) (fun y _ => ?_)
        · split_ifs
          · exact (mul_pos (exp_pos _) (hβ0 y)).le
          · simpa using (hβ0 y).le
        · simp only [hβ]
          split_ifs with h
          · rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
            rw [mul_comm]; exact hab _ _
          · simp [hk]

/-- The weight in terms of ranks. -/
theorem weight_eq (a : V → ℕ → ℝ) (l : List V) (hl : l.Nodup) :
    weight G a l = ∏ y ∈ l.toFinset, a y #{z ∈ l.toFinset | G.Adj y z ∧ l.idxOf y < l.idxOf z} := by
  induction l with
  | nil => simp [weight]
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    have hx' : x ∉ t.toFinset := by simpa using hx
    rw [weight, List.toFinset_cons, prod_insert hx', ih ht]
    congr 1
    · congr 2
      ext z
      simp only [mem_filter, mem_insert, List.idxOf_cons_self]
      constructor
      · rintro ⟨hz, h⟩
        refine ⟨Or.inr hz, h, ?_⟩
        rw [List.idxOf_cons_ne _ h.ne]; exact Nat.succ_pos _
      · rintro ⟨hz | hz, h, _⟩
        · subst hz; exact absurd h (G.loopless.irrefl _)
        · exact ⟨hz, h⟩
    · refine prod_congr rfl fun y hy => ?_
      have hxy : x ≠ y := fun h => hx' (h ▸ hy)
      congr 2
      ext z
      simp only [mem_filter, mem_insert, List.idxOf_cons_ne _ hxy]
      constructor
      · rintro ⟨hz, h, h'⟩
        have hxz : x ≠ z := fun h => hx' (h ▸ hz)
        exact ⟨Or.inr hz, h, by rw [List.idxOf_cons_ne _ hxz]; exact Nat.succ_lt_succ h'⟩
      · rintro ⟨hz | hz, h, h'⟩
        · subst hz; simp at h'
        · have hxz : x ≠ z := fun h => hx' (h ▸ hz)
          rw [List.idxOf_cons_ne _ hxz] at h'
          exact ⟨hz, h, Nat.lt_of_succ_lt_succ h'⟩

/-- The recursion for the potential: `b 0 = 1`, `b (j+1) = b j * (1 + w + w ^ 2)`, `w = a j / b j`. -/
noncomputable def pot (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => pot a j * (1 + a j / pot a j + (a j / pot a j) ^ 2)

theorem one_le_pot (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (j : ℕ) : 1 ≤ pot a j := by
  induction j with
  | zero => simp [pot]
  | succ j ih =>
    have h : 0 ≤ a j / pot a j := div_nonneg (ha j) (by linarith)
    rw [pot]
    nlinarith [mul_nonneg (by linarith : 0 ≤ pot a j) (add_nonneg h (sq_nonneg (a j / pot a j)))]

/-- `exp w ≤ 1 + w + w ^ 2` on `[0,1]`. -/
theorem exp_le_quad {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : exp w ≤ 1 + w + w ^ 2 := by
  have h := abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, h1⟩ : |w| ≤ 1)
  linarith [(abs_le.mp h).2]

theorem pot_facts (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (d : ℕ) :
    pot a d = 1 + ∑ j ∈ range d, a j + ∑ j ∈ range d, a j * (a j / pot a j) ∧
    ∑ j ∈ range d, a j / pot a j ≤ log (pot a d) ∧ pot a d ≤ 1 + 2 * d := by
  induction d with
  | zero => simp [pot]
  | succ d ih =>
    obtain ⟨e, s, u⟩ := ih
    have hb := one_le_pot a h0 d
    have hb0 : 0 < pot a d := by linarith
    have hw0 : 0 ≤ a d / pot a d := div_nonneg (h0 d) hb0.le
    have hw1 : a d / pot a d ≤ 1 := (div_le_one hb0).mpr ((h1 d).trans hb)
    have exp1 : pot a (d + 1) = pot a d + a d + a d * (a d / pot a d) := by
      rw [pot]; field_simp
    refine ⟨?_, ?_, ?_⟩
    · rw [exp1, sum_range_succ, sum_range_succ]; linarith
    · rw [sum_range_succ, pot, log_mul hb0.ne' (by positivity)]
      have : a d / pot a d ≤ log (1 + a d / pot a d + (a d / pot a d) ^ 2) := by
        rw [le_log_iff_exp_le (by positivity)]; exact exp_le_quad hw0 hw1
      linarith
    · rw [exp1]; push_cast
      nlinarith [h1 d, h0 d, mul_le_mul (h1 d) hw1 hw0 zero_le_one]

theorem pot_le (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (d : ℕ) :
    pot a d ≤ ∑ j ∈ range d, a j + (1 + log (1 + 2 * d)) := by
  obtain ⟨e, s, u⟩ := pot_facts a h0 h1 d
  have hb : 0 < pot a d := by linarith [one_le_pot a h0 d]
  have h2 : ∑ j ∈ range d, a j * (a j / pot a j) ≤ ∑ j ∈ range d, a j / pot a j :=
    sum_le_sum fun j _ => mul_le_of_le_one_left
      (div_nonneg (h0 j) (by linarith [one_le_pot a h0 j])) (h1 j)
  linarith [log_le_log hb u]

variable {G}

theorem IsPathFrom.exists_tail {o : V} {l : List V} (h : IsPathFrom G o l) :
    ∃ t, l = o :: t := by
  have := h.head
  cases l with
  | nil => simp at this
  | cons x t => simp at this; exact ⟨t, by rw [this]⟩

/-- A vertex other than the start has an earlier neighbour. -/
theorem IsPathFrom.rank_lt {o : V} {l : List V} (h : IsPathFrom G o l) {y : V} (hy : y ≠ o) :
    rank G l y < G.degree y := by
  obtain ⟨t, rfl⟩ := h.exists_tail
  have hi : (o :: t).idxOf y < (o :: t).length := List.idxOf_lt_length_iff.mpr (h.mem y)
  have hpos : 0 < (o :: t).idxOf y := by rw [List.idxOf_cons_ne _ hy.symm]; exact Nat.succ_pos _
  obtain ⟨i, hi'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hc := List.isChain_iff_getElem.mp h.chain i (by omega)
  have hyi : (o :: t)[i + 1]'(by omega) = y := by
    simp only [← Nat.succ_eq_add_one, ← hi']; exact List.getElem_idxOf hi
  rw [hyi] at hc
  set z := (o :: t)[i]'(by omega) with hz
  have hzi : (o :: t).idxOf z = i := h.nodup.idxOf_getElem i (by omega)
  rw [rank, ← G.card_neighborFinset_eq_degree]
  refine card_lt_card ⟨fun u hu => by simpa using (mem_filter.mp hu).2.1, fun hsub => ?_⟩
  have := (mem_filter.mp (hsub ((G.mem_neighborFinset y z).mpr hc.symm))).2.2
  omega

/-- **The finite inequality.** `T` is any set of Hamilton paths from `o`. -/
theorem sum_prod_rank_le (o : V) (T : Finset (List V)) (hT : ∀ l ∈ T, IsPathFrom G o l)
    (a : V → ℕ → ℝ) (h0 : ∀ y, ∀ j < G.degree y, 0 ≤ a y j)
    (h1 : ∀ y, ∀ j < G.degree y, a y j ≤ 1) :
    ∑ l ∈ T, ∏ y ∈ univ.erase o, a y (rank G l y) ≤
      ∏ y ∈ univ.erase o,
        ((∑ j ∈ range (G.degree y), a y j + (1 + log (1 + 2 * G.degree y))) / exp 1) := by
  classical
  set a' : V → ℕ → ℝ := fun y j => if j < G.degree y then a y j else 0 with ha'
  have h0' : ∀ y j, 0 ≤ a' y j := fun y j => by
    simp only [ha']; split_ifs with h
    · exact h0 y j h
    · exact le_rfl
  have h1' : ∀ y j, a' y j ≤ 1 := fun y j => by
    simp only [ha']; split_ifs with h
    · exact h1 y j h
    · exact zero_le_one
  have hb : ∀ y j, 1 ≤ pot (a' y) j := fun y j => one_le_pot _ (h0' y) j
  have hb0 : ∀ y j, 0 < pot (a' y) j := fun y j => by linarith [hb y j]
  have hab : ∀ y j, pot (a' y) j * exp (a' y j / pot (a' y) j) ≤ pot (a' y) (j + 1) := by
    intro y j
    rw [pot]
    exact mul_le_mul_of_nonneg_left (exp_le_quad (div_nonneg (h0' y j) (hb0 y j).le)
      ((div_le_one (hb0 y j)).mpr ((h1' y j).trans (hb y j)))) (hb0 y j).le
  have hform : ∀ l ∈ T, l = o :: l.tail := fun l hl => by
    obtain ⟨t, rfl⟩ := (hT l hl).exists_tail; rfl
  have hprop : ∀ t ∈ T.image List.tail,
      t.Nodup ∧ t.toFinset = univ.erase o ∧ (o :: t).IsChain G.Adj := by
    intro t ht
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
    have h := hT l hl
    rw [hform l hl] at h
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp h.nodup
    refine ⟨n2, ?_, h.chain⟩
    ext v
    simp only [List.mem_toFinset, mem_erase, mem_univ, and_true]
    refine ⟨fun hv hvo => n1 (hvo ▸ hv), fun hv => ?_⟩
    exact (List.mem_cons.mp (h.mem v)).resolve_left hv
  have main := weight_sum_le G a' (fun y => pot (a' y)) h0' hb0 hab
    (univ.erase o) o (T.image List.tail) (notMem_erase _ _) hprop
  have hinj : Set.InjOn List.tail (T : Set (List V)) := fun l hl m hm h => by
    rw [hform l hl, hform m hm, h]
  rw [sum_image hinj] at main
  have hleft : ∀ l ∈ T, ∏ y ∈ univ.erase o, a y (rank G l y) = weight G a' l.tail := by
    intro l hl
    have h := hT l hl
    obtain ⟨n2, hs, _⟩ := hprop l.tail (mem_image_of_mem _ hl)
    obtain ⟨t, rfl⟩ := h.exists_tail
    simp only [List.tail_cons] at n2 hs ⊢
    rw [weight_eq G a' _ n2, hs]
    refine prod_congr rfl fun y hy => ?_
    have hyo : y ≠ o := (mem_erase.mp hy).1
    have hr : #{z ∈ univ.erase o | G.Adj y z ∧ t.idxOf y < t.idxOf z}
        = rank G (o :: t) y := by
      rw [rank]
      congr 1
      ext z
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and,
        List.idxOf_cons_ne _ hyo.symm]
      by_cases hz : z = o
      · subst hz; simp
      · rw [List.idxOf_cons_ne _ (Ne.symm hz)]
        simp only [ne_eq, hz, not_false_eq_true, true_and, Nat.succ_lt_succ_iff]
    rw [hr]
    simp only [ha', ite_eq_left (h.rank_lt hyo)]
  rw [sum_congr rfl hleft]
  refine main.trans (prod_le_prod₀ (fun y _ => mul_nonneg (hb0 _ _).le (exp_pos _).le) ?_)
  intro y hy
  have hyo : y ≠ o := (mem_erase.mp hy).1
  have hdeg : #{z ∈ univ.erase o | G.Adj y z} + (if G.Adj o y then 1 else 0) = G.degree y := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    by_cases h : G.Adj o y
    · have : o ∈ ({z | G.Adj y z} : Finset V) := by simpa using h.symm
      rw [ite_eq_left h, filter_erase, card_erase_add_one this]
    · have : o ∉ ({z | G.Adj y z} : Finset V) := by simpa using fun h' => h h'.symm
      rw [ite_eq_right h, filter_erase, erase_eq_of_notMem this, add_zero]
  rw [hdeg, exp_neg, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (exp_pos _).le
  refine (pot_le (a' y) (h0' y) (h1' y) _).trans_eq ?_
  congr 1
  exact sum_congr rfl fun j hj => by simp only [ha', ite_eq_left (mem_range.mp hj)]

/-- Choosing uniformly among the unvisited neighbours gives the paths total mass at most one. -/
theorem sum_uniform_le_one (o : V) (T : Finset (List V)) (hT : ∀ l ∈ T, IsPathFrom G o l) :
    ∑ l ∈ T, ∏ y, (max (rank G l y : ℝ) 1)⁻¹ ≤ 1 := by
  classical
  set a : V → ℕ → ℝ := fun _ j => (max (j : ℝ) 1)⁻¹ with ha
  have ha0 : ∀ y j, 0 ≤ a y j := fun y j => by simp only [ha]; positivity
  have hform : ∀ l ∈ T, l = o :: l.tail := fun l hl => by
    obtain ⟨t, rfl⟩ := (hT l hl).exists_tail; rfl
  have hinj : Set.InjOn List.tail (T : Set (List V)) := fun l hl m hm h => by
    rw [hform l hl, hform m hm, h]
  have main := path_sum_le G (fun x t => weight G a (x :: t))
    (fun x U _ => a x #{z ∈ U | G.Adj x z}) (fun _ _ => 1) (fun x _ _ => ha0 x _)
    (fun x => by simp [weight, ha]) (fun x => by simp [weight, ha])
    (fun x y t _ => by rw [weight, List.toFinset_cons])
    (fun x U _ _ => by
      simp only [mul_one, sum_const, nsmul_eq_mul, ha]
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (le_max_left _ _) (by positivity)) _
    (univ.erase o) o (T.image List.tail) rfl (notMem_erase _ _) (by
      intro t ht
      obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
      have h := hT l hl
      rw [hform l hl] at h
      obtain ⟨n1, n2⟩ := List.nodup_cons.mp h.nodup
      refine ⟨n2, ?_, h.chain⟩
      ext v
      simp only [List.mem_toFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun hv hvo => n1 (hvo ▸ hv),
        fun hv => (List.mem_cons.mp (h.mem v)).resolve_left hv⟩)
  rw [sum_image hinj] at main
  refine (sum_congr rfl fun l hl => ?_).trans_le main
  rw [← hform l hl, weight_eq G a l (hT l hl).nodup]
  have : l.toFinset = univ := by ext v; simp [(hT l hl).mem v]
  rw [this]; rfl

/-- The vertex order of a closed walk, without the return to its start. -/
def order {o : V} (p : G.Walk o o) : List V := p.dropLast.support

/-- Mathlib's Hamilton cycles, as directed closed walks from `o`, are covered. -/
theorem isPathFrom_order {o : V} {p : G.Walk o o} (hp : p.IsHamiltonianCycle) :
    IsPathFrom G o (order p) where
  nodup := hp.isHamiltonian_dropLast.isPath.support_nodup
  mem := hp.isHamiltonian_dropLast.mem_support
  head := by
    rw [order, List.head?_eq_some_head p.dropLast.support_ne_nil, SimpleGraph.Walk.head_support]
  chain := p.dropLast.isChain_adj_support

#print axioms sum_prod_rank_le
#print axioms sum_uniform_le_one
#print axioms isPathFrom_order
end TourRank
