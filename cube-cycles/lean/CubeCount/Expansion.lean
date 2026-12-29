import CubeCount.Monomer

/-! # Expansion around the regular tree

`unmatched_lower`: for the solution `x` of `1 = x + (D-1) t² x²` the expected number of unmatched
vertices of a `D`-regular bipartite graph is at least `#V / (1 + D t² x)` up to a sum over alternating
closed walks. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

variable (Γ) in
/-- The number of neighbours of the end of a path that were visited before its last step. -/
def defect (D : ℕ) (v : V) (S : Finset V) : ℝ := D - 1 - #{u | Γ.Adj v u ∧ u ∉ S}

variable (Γ) in
/-- Deviation from the tree. -/
def dev (t x : ℝ) (v : V) (S : Finset V) : ℝ := Z Γ t S - x * Z Γ t (S.erase v)

theorem dev_rel {D : ℕ} {t x : ℝ} (hx : x + (D - 1) * t ^ 2 * x ^ 2 = 1) {v : V} {S : Finset V}
    (hv : v ∈ S) : dev Γ t x v S =
      t ^ 2 * x * (x * (defect Γ D v S * Z Γ t S) - Lo Γ (dev Γ t x) v S) := by
  have h1 := Z_rec (Γ := Γ) (t := t) (notMem_erase v S)
  have h2 : (univ.filter fun u => Γ.Adj v u ∧ u ∉ S.erase v) =
      univ.filter fun u => Γ.Adj v u ∧ u ∉ S := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_erase, not_and]
    exact ⟨fun h => ⟨h.1, h.2 h.1.ne'⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  rw [insert_erase hv, h2] at h1
  have h3 : Lo Γ (dev Γ t x) v S = ∑ u with Γ.Adj v u ∧ u ∉ S, Z Γ t (insert u S) -
      x * (#{u | Γ.Adj v u ∧ u ∉ S} * Z Γ t S) := by
    rw [Lo, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [dev, erase_insert (mem_filter.mp hu).2.2]
  rw [h3, dev, h1, defect]
  linear_combination (Z Γ t S) * (-hx)

theorem defect_nonneg {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D) {v : V} {S : Finset V}
    (h : ∃ w ∈ S, Γ.Adj v w) : 0 ≤ defect Γ D v S := by
  obtain ⟨w, hw, h⟩ := h
  have h1 : insert w (univ.filter fun u => Γ.Adj v u ∧ u ∉ S) ⊆ univ.filter fun u => Γ.Adj v u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simpa using h
    · simpa using (mem_filter.mp hu).2.1
  have h2 := card_le_card h1
  rw [card_insert_of_notMem (by simp [hw]), hreg] at h2
  have h3 : ((#{u | Γ.Adj v u ∧ u ∉ S} + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast h2
  push_cast at h3
  rw [defect]
  linarith

variable (Γ) in
/-- Sums over the paths with `j` edges. -/
def Fs (t x : ℝ) (j : ℕ) : ℝ := ∑ v, (Lo Γ)^[j] (dev Γ t x) v {v}

variable (Γ) in
def As (D : ℕ) (t : ℝ) (j : ℕ) : ℝ := ∑ v, (Lo Γ)^[j] (fun v S => defect Γ D v S * Z Γ t S) v {v}

theorem Fs_rel {D : ℕ} {t x : ℝ} (hx : x + (D - 1) * t ^ 2 * x ^ 2 = 1) (j : ℕ) :
    Fs Γ t x j = t ^ 2 * x ^ 2 * As Γ D t j - t ^ 2 * x * Fs Γ t x (j + 1) := by
  rw [Fs, As, Fs, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h1 : ∀ v S, v ∈ S → dev Γ t x v S = t ^ 2 * x ^ 2 * (defect Γ D v S * Z Γ t S) +
      -(t ^ 2 * x) * Lo Γ (dev Γ t x) v S := fun v S hv => by rw [dev_rel hx hv]; ring
  rw [Lo_iter_congr h1 j v {v} (mem_singleton_self v),
    Lo_iter_add (fun v S => defect Γ D v S * Z Γ t S) (Lo Γ (dev Γ t x)) _ _ j,
    ← Function.iterate_succ_apply]
  ring

theorem As_nonneg {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    0 ≤ As Γ D t (j + 1) := by
  refine sum_nonneg fun v _ => ?_
  rw [Function.iterate_succ_apply']
  refine sum_nonneg fun u hu => Lo_nonneg (fun v S _ h => ?_) j u _ (mem_insert_self _ _)
    ⟨v, by simp, (mem_filter.mp hu).2.1.symm⟩
  exact mul_nonneg (defect_nonneg hreg h) (Z_pos ht S).le

theorem Fs_le {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D) {t x : ℝ} (ht : 0 < t) (hx0 : 0 < x)
    (hx : x + (D - 1) * t ^ 2 * x ^ 2 = 1) (n : ℕ) :
    Fs Γ t x 1 ≤ ∑ i ∈ range n, (t ^ 2 * x) ^ (2 * i) * (t ^ 2 * x ^ 2 * As Γ D t (2 * i + 1)) +
      (t ^ 2 * x) ^ (2 * n) * Fs Γ t x (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := Fs_rel (Γ := Γ) hx (2 * n + 1)
    have h2 := Fs_rel (Γ := Γ) hx (2 * n + 1 + 1)
    have h3 := As_nonneg (D := D) hreg ht (2 * n + 1)
    have h4 : Fs Γ t x (2 * n + 1) ≤ t ^ 2 * x ^ 2 * As Γ D t (2 * n + 1) +
        (t ^ 2 * x) ^ 2 * Fs Γ t x (2 * (n + 1) + 1) := by
      rw [h1, h2, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
      have : 0 ≤ t ^ 2 * x * (t ^ 2 * x ^ 2 * As Γ D t (2 * n + 1 + 1)) := by positivity
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (t ^ 2 * x) ^ (2 * n) by positivity)
    have e : (t ^ 2 * x) ^ (2 * (n + 1)) = (t ^ 2 * x) ^ (2 * n) * (t ^ 2 * x) ^ 2 := by
      rw [← pow_add]; congr 1
    rw [e]
    linarith

theorem Fs_zero {t x : ℝ} {j : ℕ} (hj : Fintype.card V ≤ j) : Fs Γ t x j = 0 :=
  sum_eq_zero fun v _ => Lo_long _ j v {v} (by rw [card_singleton]; omega)

theorem root {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D) {t x : ℝ} (hx0 : 0 < x)
    (hx : x + (D - 1) * t ^ 2 * x ^ 2 = 1) :
    (1 + D * t ^ 2 * x) * ∑ v, Z Γ t {v} = Fintype.card V * Z Γ t ∅ - t ^ 2 * Fs Γ t x 1 := by
  have h1 := Fs_rel (Γ := Γ) hx 0
  have h2 : Fs Γ t x 0 = ∑ v, Z Γ t {v} - x * (Fintype.card V * Z Γ t ∅) := by
    simp only [Fs, Function.iterate_zero, id, dev, sum_sub_distrib]
    congr 1
    have : ∀ v : V, ({v} : Finset V).erase v = ∅ := fun v => by simp
    simp [this]
    ring
  have h3 : As Γ D t 0 = -∑ v, Z Γ t {v} := by
    simp only [As, Function.iterate_zero, id]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    have : (univ.filter fun u => Γ.Adj v u ∧ u ∉ ({v} : Finset V)) = univ.filter fun u => Γ.Adj v u := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_singleton, and_iff_left_iff_imp]
      exact fun h => h.ne'
    rw [defect, this, hreg]
    ring
  rw [h2, h3, zero_add] at h1
  have h4 : x * ((1 + D * t ^ 2 * x) * ∑ v, Z Γ t {v}) =
      x * (Fintype.card V * Z Γ t ∅ - t ^ 2 * Fs Γ t x 1) := by
    linear_combination h1 + (∑ v, Z Γ t {v}) * hx
  exact mul_left_cancel₀ hx0.ne' h4

/-- The expansion with positive terms dropped. -/
theorem expansion {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D) {t x : ℝ} (ht : 0 < t) (hx0 : 0 < x)
    (hx : x + (D - 1) * t ^ 2 * x ^ 2 = 1) :
    Fintype.card V * Z Γ t ∅ - ∑ i ∈ range (Fintype.card V), (t ^ 2 * x ^ 2) ^ (i + 1) *
      ((t ^ 2) ^ (i + 1) * As Γ D t (2 * i + 1)) ≤ (1 + D * t ^ 2 * x) * ∑ v, Z Γ t {v} := by
  rw [root hreg hx0 hx]
  have h1 := Fs_le hreg ht hx0 hx (Fintype.card V)
  rw [Fs_zero (j := 2 * Fintype.card V + 1) (by omega), mul_zero, add_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ t ^ 2 by positivity)
  have e : t ^ 2 * ∑ i ∈ range (Fintype.card V), (t ^ 2 * x) ^ (2 * i) *
      (t ^ 2 * x ^ 2 * As Γ D t (2 * i + 1)) = ∑ i ∈ range (Fintype.card V),
      (t ^ 2 * x ^ 2) ^ (i + 1) * ((t ^ 2) ^ (i + 1) * As Γ D t (2 * i + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [e] at h2
  linarith

/-! ### Alternating walks -/

variable (Γ) in
/-- The alternating walks along a matching `σ` that continue a path with end `b`, weighted by the
defect of their end. -/
def Lam (D : ℕ) (σ : Perm V) : ℕ → V → Finset V → ℝ
  | 0, b, S => if σ b ≠ b then defect Γ D (σ b) (insert (σ b) S) else 0
  | i + 1, b, S => if σ b ≠ b then ∑ c with Γ.Adj (σ b) c ∧ c ∉ insert (σ b) S,
      Lam D σ i c (insert c (insert (σ b) S)) else 0

theorem Lam_congr {D : ℕ} (i : ℕ) : ∀ {σ σ' : Perm V} {b : V} {S : Finset V},
    (∀ w ∉ S.erase b, σ w = σ' w) → Lam Γ D σ i b S = Lam Γ D σ' i b S := by
  induction i with
  | zero =>
    intro σ σ' b S h
    rw [Lam, Lam, h b (notMem_erase b S)]
  | succ i ih =>
    intro σ σ' b S h
    rw [Lam, Lam, h b (notMem_erase b S)]
    split_ifs
    · refine sum_congr rfl fun c hc => ih fun w hw => h w fun h1 => hw ?_
      have h2 := (mem_filter.mp hc).2.2
      refine mem_erase.mpr ⟨fun e => h2 ?_, ?_⟩
      · rw [← e]; exact mem_insert_of_mem (mem_of_mem_erase h1)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase h1))
    · rfl

theorem fiber_sum {t : ℝ} {b : V} {S : Finset V} (F : Perm V → ℝ) (hF : ∀ σ, σ b = b → F σ = 0) :
    ∑ σ ∈ mats Γ (S.erase b), wt t σ * F σ = ∑ u with Γ.Adj b u ∧ u ∉ S,
      ∑ σ ∈ mats Γ (S.erase b) with σ b = u, wt t σ * F σ := by
  have h1 : ∀ σ ∈ mats Γ (S.erase b), σ b ∈ insert b (univ.filter fun u => Γ.Adj b u ∧ u ∉ S) := by
    intro σ hσ
    obtain ⟨a, c, d⟩ := mem_mats.mp hσ
    by_cases h : σ b = b
    · rw [h]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, c b h, fun h' => ?_⟩)
      have := d _ (mem_erase.mpr ⟨h, h'⟩)
      rw [a] at this
      exact h this.symm
  rw [← sum_fiberwise_of_maps_to h1, sum_insert (by simp)]
  rw [sum_eq_zero, zero_add]
  intro σ hσ
  rw [hF σ (mem_filter.mp hσ).2, mul_zero]

/-- Reading the matching along the path. -/
theorem walks_eq {D : ℕ} {t : ℝ} (i : ℕ) : ∀ {b : V} {S : Finset V}, b ∈ S →
    (t ^ 2) ^ (i + 1) * (Lo Γ)^[2 * i + 1] (fun v S => defect Γ D v S * Z Γ t S) b S =
      ∑ σ ∈ mats Γ (S.erase b), wt t σ * Lam Γ D σ i b S := by
  induction i with
  | zero =>
    intro b S hb
    rw [fiber_sum _ fun σ h => by rw [Lam]; simp [h]]
    rw [Nat.mul_zero, Nat.zero_add, pow_one, Function.iterate_one, Lo, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨a, c⟩ := (mem_filter.mp hu).2
    have h1 : ∀ σ ∈ (mats Γ (S.erase b)).filter (fun σ => σ b = u), wt t σ * Lam Γ D σ 0 b S =
        wt t σ * defect Γ D u (insert u S) := by
      intro σ hσ
      have h2 := (mem_filter.mp hσ).2
      rw [Lam, h2, ite_eq_left a.ne']
    rw [sum_congr rfl h1, swap_sum (notMem_erase b S) (fun h => c (mem_of_mem_erase h)) a
      (fun _ => defect Γ D u (insert u S)), insert_erase hb, ← sum_mul, Z]
    ring
  | succ i ih =>
    intro b S hb
    rw [fiber_sum _ fun σ h => by rw [Lam]; simp [h]]
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring, Function.iterate_succ_apply', Lo, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨a, c⟩ := (mem_filter.mp hu).2
    have h1 : ∀ σ ∈ (mats Γ (S.erase b)).filter (fun σ => σ b = u),
        wt t σ * Lam Γ D σ (i + 1) b S = wt t σ * ∑ c with Γ.Adj u c ∧ c ∉ insert u S,
          Lam Γ D σ i c (insert c (insert u S)) := by
      intro σ hσ
      have h2 := (mem_filter.mp hσ).2
      rw [Lam, h2, ite_eq_left a.ne']
    rw [sum_congr rfl h1, swap_sum (notMem_erase b S) (fun h => c (mem_of_mem_erase h)) a
      (fun σ => ∑ c with Γ.Adj u c ∧ c ∉ insert u S, Lam Γ D σ i c (insert c (insert u S))),
      insert_erase hb, Function.iterate_succ_apply', Lo, pow_succ, mul_comm ((t ^ 2) ^ (i + 1)),
      mul_assoc]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    have h3 := (mem_filter.mp hc).2.2
    rw [ih (mem_insert_self _ _), erase_insert h3]
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    refine Lam_congr i fun w hw => ?_
    rw [erase_insert h3, mem_insert, not_or] at hw
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e : w = b => hw.2 (by rw [e]; exact hb)) hw.1]

theorem As_eq (D : ℕ) (t : ℝ) (i : ℕ) : (t ^ 2) ^ (i + 1) * As Γ D t (2 * i + 1) =
    ∑ σ ∈ mats Γ ∅, wt t σ * ∑ b, Lam Γ D σ i b {b} := by
  simp only [As, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [walks_eq i (mem_singleton_self b)]
  simp

variable (Γ) in
/-- One step along the matching and one step along another edge, between matched vertices. -/
def alt (σ : Perm V) : Matrix V V ℝ := Matrix.of fun b c =>
  if σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c then 1 else 0

omit [Fintype V] in
theorem alt_nonneg (σ : Perm V) (b c : V) : 0 ≤ alt Γ σ b c := by
  rw [alt, Matrix.of_apply]; split_ifs <;> simp

theorem alt_pow_nonneg (σ : Perm V) (n : ℕ) : ∀ b c, 0 ≤ (alt Γ σ ^ n) b c := by
  induction n with
  | zero => intro b c; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ n ih =>
    intro b c
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih b k) (alt_nonneg σ k c)

theorem Lam_le {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (hσ : σ ∈ mats Γ ∅) (i : ℕ) :
    ∀ {b : V} {S H : Finset V}, b ∈ S → (∀ w ∈ H, σ w ≠ w) →
      (∀ w ∈ S, par w = par b → w = b ∨ w ∈ H) →
      Lam Γ D σ i b S ≤ ∑ w ∈ H, (alt Γ σ ^ (i + 1)) b w +
        ∑ l ∈ range i, ∑ c, (alt Γ σ ^ l) b c * (alt Γ σ ^ (i - l + 1)) c c := by
  obtain ⟨s1, s2, _⟩ := mem_mats.mp hσ
  induction i with
  | zero =>
    intro b S H hb hH hS
    rw [Lam, range_zero, sum_empty, add_zero, zero_add, pow_one]
    split_ifs with h
    · have hadj := s2 b h
      have h1 : (univ.filter fun u => Γ.Adj (σ b) u ∧ u ∉ insert (σ b) S) =
          univ.filter fun u => Γ.Adj (σ b) u ∧ u ∉ S := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.ne', h.2⟩⟩
      have h2 := card_filter_add_card_filter_not (s := univ.filter fun u => Γ.Adj (σ b) u)
        (fun u => u ∈ S)
      rw [hreg, filter_filter, filter_filter] at h2
      have h3 := congrArg (Nat.cast (R := ℝ)) h2
      rw [Nat.cast_add] at h3
      rw [defect, h1]
      have h4 : (univ.filter fun u => Γ.Adj (σ b) u ∧ u ∈ S) ⊆
          insert b (H.filter fun w => Γ.Adj (σ b) w ∧ b ≠ w) := by
        intro u hu
        obtain ⟨a, c⟩ := (mem_filter.mp hu).2
        by_cases e : u = b
        · rw [e]; exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_filter.mpr ⟨?_, a, Ne.symm e⟩)
          refine (hS u c ?_).resolve_left e
          rw [hpar _ _ a, hpar _ _ hadj, Bool.not_not]
      have h5 := (card_le_card h4).trans (card_insert_le _ _)
      have h6 : ((#{u | Γ.Adj (σ b) u ∧ u ∈ S} : ℕ) : ℝ) ≤
          #{w ∈ H | Γ.Adj (σ b) w ∧ b ≠ w} + 1 := by exact_mod_cast h5
      have h7 : ∑ w ∈ H, alt Γ σ b w = #{w ∈ H | Γ.Adj (σ b) w ∧ b ≠ w} := by
        rw [card_filter, Nat.cast_sum]
        refine sum_congr rfl fun w hw => ?_
        rw [alt, Matrix.of_apply]
        simp [h, hH w hw]
      rw [h7]
      linarith
    · exact sum_nonneg fun w _ => alt_nonneg σ b w
  | succ i ih =>
    intro b S H hb hH hS
    have hrhs : 0 ≤ ∑ w ∈ H, (alt Γ σ ^ (i + 1 + 1)) b w +
        ∑ l ∈ range (i + 1), ∑ c, (alt Γ σ ^ l) b c * (alt Γ σ ^ (i + 1 - l + 1)) c c :=
      add_nonneg (sum_nonneg fun w _ => alt_pow_nonneg σ _ _ _) (sum_nonneg fun l _ =>
        sum_nonneg fun c _ => mul_nonneg (alt_pow_nonneg σ _ _ _) (alt_pow_nonneg σ _ _ _))
    rw [Lam]
    split_ifs with h
    swap
    · exact hrhs
    have hadj := s2 b h
    -- the bound for a next vertex
    set B : V → ℝ := fun c => ∑ w ∈ insert b H, (alt Γ σ ^ (i + 1)) c w +
      ∑ l ∈ range i, ∑ d, (alt Γ σ ^ l) c d * (alt Γ σ ^ (i - l + 1)) d d with hB
    have hB0 : ∀ c, 0 ≤ B c := fun c =>
      add_nonneg (sum_nonneg fun w _ => alt_pow_nonneg σ _ _ _) (sum_nonneg fun l _ =>
        sum_nonneg fun c _ => mul_nonneg (alt_pow_nonneg σ _ _ _) (alt_pow_nonneg σ _ _ _))
    have h1 : ∑ c with Γ.Adj (σ b) c ∧ c ∉ insert (σ b) S,
        Lam Γ D σ i c (insert c (insert (σ b) S)) ≤ ∑ c, alt Γ σ b c * B c := by
      rw [sum_filter]
      refine sum_le_sum fun c _ => ?_
      split_ifs with hc
      swap
      · exact mul_nonneg (alt_nonneg σ b c) (hB0 c)
      obtain ⟨c1, c2⟩ := hc
      by_cases hcm : σ c = c
      · have : Lam Γ D σ i c (insert c (insert (σ b) S)) = 0 := by
          cases i <;> rw [Lam] <;> simp [hcm]
        rw [this]
        exact mul_nonneg (alt_nonneg σ b c) (hB0 c)
      · have hbc : b ≠ c := fun e => c2 (e ▸ mem_insert_of_mem hb)
        have h2 : alt Γ σ b c = 1 := by
          rw [alt, Matrix.of_apply, ite_eq_left ⟨h, hcm, c1, hbc⟩]
        rw [h2, one_mul]
        have hpc : par c = par b := by rw [hpar _ _ c1, hpar _ _ hadj, Bool.not_not]
        refine ih (mem_insert_self _ _) (fun w hw => ?_) fun w hw hp => ?_
        · rcases mem_insert.mp hw with rfl | hw
          · exact h
          · exact hH w hw
        · rcases mem_insert.mp hw with rfl | hw
          · exact Or.inl rfl
          · right
            rcases mem_insert.mp hw with rfl | hw
            · rw [hpc, hpar _ _ hadj] at hp
              exact absurd hp (by simp)
            · rcases hS w hw (hp.trans hpc) with rfl | hw
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem hw
    refine h1.trans ?_
    have e1 : ∀ n w, ∑ c, alt Γ σ b c * (alt Γ σ ^ n) c w = (alt Γ σ ^ (n + 1)) b w := fun n w => by
      rw [pow_succ', Matrix.mul_apply]
    have e2 : ∑ c, alt Γ σ b c * B c = ∑ w ∈ insert b H, (alt Γ σ ^ (i + 1 + 1)) b w +
        ∑ l ∈ range i, ∑ d, (alt Γ σ ^ (l + 1)) b d * (alt Γ σ ^ (i - l + 1)) d d := by
      simp only [hB, mul_add, sum_add_distrib, mul_sum]
      congr 1
      · rw [sum_comm]
        exact sum_congr rfl fun w _ => e1 _ w
      · rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← e1 l d, sum_mul]
        exact sum_congr rfl fun c _ => by ring
    have e3 : ∑ w ∈ insert b H, (alt Γ σ ^ (i + 1 + 1)) b w ≤
        (alt Γ σ ^ (i + 1 + 1)) b b + ∑ w ∈ H, (alt Γ σ ^ (i + 1 + 1)) b w := by
      by_cases hbH : b ∈ H
      · rw [insert_eq_of_mem hbH]
        linarith [alt_pow_nonneg (Γ := Γ) σ (i + 1 + 1) b b]
      · rw [sum_insert hbH]
    rw [e2, sum_range_succ']
    have e4 : ∑ c, (alt Γ σ ^ 0) b c * (alt Γ σ ^ (i + 1 - 0 + 1)) c c =
        (alt Γ σ ^ (i + 1 + 1)) b b := by
      simp [Matrix.one_apply]
    have e5 : ∀ l ∈ range i, i + 1 - (l + 1) + 1 = i - l + 1 := fun l _ => by omega
    have e6 : ∑ l ∈ range i, ∑ c, (alt Γ σ ^ (l + 1)) b c *
        (alt Γ σ ^ (i + 1 - (l + 1) + 1)) c c =
        ∑ l ∈ range i, ∑ d, (alt Γ σ ^ (l + 1)) b d * (alt Γ σ ^ (i - l + 1)) d d :=
      sum_congr rfl fun l hl => by rw [e5 l hl]
    rw [e4, e6]
    linarith

/-- Column sums. -/
theorem alt_col {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {σ : Perm V}
    (hσ : σ ∈ mats Γ ∅) (c : V) : ∑ b, alt Γ σ b c ≤ (D : ℝ) - 1 := by
  obtain ⟨s1, s2, _⟩ := mem_mats.mp hσ
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases h : σ c = c
  · rw [sum_eq_zero fun b _ => by rw [alt, Matrix.of_apply]; simp [h]]
    linarith
  have h1 : ∑ b, alt Γ σ b c = #{b | σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c} := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [alt, Matrix.of_apply]
    simp
  have h2 : (univ.filter fun b => σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c).card ≤
      ((univ.filter fun u => Γ.Adj c u).erase (σ c)).card := by
    refine card_le_card_of_injOn σ (fun b hb => ?_) σ.injective.injOn
    obtain ⟨_, _, a, d⟩ := (mem_filter.mp hb).2
    exact mem_erase.mpr ⟨fun e => d (σ.injective e), mem_filter.mpr ⟨mem_univ _, a.symm⟩⟩
  rw [card_erase_of_mem (by simpa using s2 c h), hreg] at h2
  rw [h1]
  have h3 : ((#{b | σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c} : ℕ) : ℝ) ≤ (D - 1 : ℕ) := by
    exact_mod_cast h2
  rwa [Nat.cast_sub hD, Nat.cast_one] at h3

theorem alt_pow_col {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {σ : Perm V}
    (hσ : σ ∈ mats Γ ∅) (l : ℕ) : ∀ c : V, ∑ b, (alt Γ σ ^ l) b c ≤ ((D : ℝ) - 1) ^ l := by
  have hD' : (0 : ℝ) ≤ D - 1 := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                   linarith
  induction l with
  | zero => intro c; simp [Matrix.one_apply]
  | succ l ih =>
    intro c
    simp only [pow_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul]
    calc ∑ k, (∑ b, (alt Γ σ ^ l) b k) * alt Γ σ k c ≤ ∑ k, ((D : ℝ) - 1) ^ l * alt Γ σ k c :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ih k) (alt_nonneg σ k c)
      _ = ((D : ℝ) - 1) ^ l * ∑ k, alt Γ σ k c := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (alt_col hD hreg hσ c) (by positivity)

theorem Lam_sum_le {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (hσ : σ ∈ mats Γ ∅) (i : ℕ) :
    ∑ b, Lam Γ D σ i b {b} ≤
      ∑ l ∈ range i, ((D : ℝ) - 1) ^ l * Matrix.trace (alt Γ σ ^ (i - l + 1)) := by
  have h1 : ∀ b, Lam Γ D σ i b {b} ≤
      ∑ l ∈ range i, ∑ c, (alt Γ σ ^ l) b c * (alt Γ σ ^ (i - l + 1)) c c := by
    intro b
    have := Lam_le hreg hpar hσ i (b := b) (S := {b}) (H := ∅) (mem_singleton_self b) (by simp)
      (fun w hw _ => Or.inl (mem_singleton.mp hw))
    simpa using this
  refine (sum_le_sum fun b _ => h1 b).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  rw [sum_comm, Matrix.trace, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [← sum_mul, Matrix.diag_apply]
  exact mul_le_mul_of_nonneg_right (alt_pow_col hD hreg hσ l c) (alt_pow_nonneg σ _ _ _)

/-- **Lower bound for the number of unmatched vertices.** -/
theorem unmatched_lower {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {par : V → Bool}
    (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {t x : ℝ} (ht : 0 < t) (hx0 : 0 < x)
    (hx : x + (D - 1) * t ^ 2 * x ^ 2 = 1) :
    Fintype.card V * Z Γ t ∅ - ∑ σ ∈ mats Γ ∅, wt t σ * ∑ i ∈ range (Fintype.card V),
      (t ^ 2 * x ^ 2) ^ (i + 1) * ∑ l ∈ range i, ((D : ℝ) - 1) ^ l *
        Matrix.trace (alt Γ σ ^ (i - l + 1)) ≤ (1 + D * t ^ 2 * x) * ∑ v, Z Γ t {v} := by
  refine le_trans (sub_le_sub_left ?_ _) (expansion hreg ht hx0 hx)
  simp only [As_eq, mul_sum (s := mats Γ ∅)]
  rw [sum_comm]
  refine sum_le_sum fun σ hσ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := Lam_sum_le hD hreg hpar hσ i
  calc (t ^ 2 * x ^ 2) ^ (i + 1) * (wt t σ * ∑ b, Lam Γ D σ i b {b}) =
      wt t σ * ((t ^ 2 * x ^ 2) ^ (i + 1) * ∑ b, Lam Γ D σ i b {b}) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
        (wt_pos ht σ).le

end CubeCount
