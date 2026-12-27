import TourRank
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The loss of uniform choice among unvisited neighbours, on a random Hamilton path

An explicit bound on the mean distance between the loss and `(mean log degree) - 1`, in terms
of the number of paths in the family.
-/

open Finset Real

namespace TourRank

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Mean over a finite family. -/
noncomputable def avg {ι : Type*} (T : Finset ι) (f : ι → ℝ) : ℝ := (∑ l ∈ T, f l) / #T

/-- Loss per vertex, in nats, of choosing uniformly among the unvisited neighbours. -/
noncomputable def loss (l : List V) : ℝ :=
  (∑ y, log (max (rank G l y : ℝ) 1)) / Fintype.card V

/-- Mean of the logarithm of the degree. -/
noncomputable def meanLogDeg : ℝ := (∑ y, log (G.degree y)) / Fintype.card V

/-- Correction for finite degrees. -/
noncomputable def degErr (o : V) : ℝ :=
  (∑ y ∈ univ.erase o, 2 * (2 + log (1 + 2 * G.degree y)) / G.degree y) / Fintype.card V

/-- Entropy deficit plus finite-degree correction. -/
noncomputable def deficit (o : V) (T : Finset (List V)) : ℝ :=
  max ((∑ y ∈ univ.erase o, (log (G.degree y) - 1)) / Fintype.card V
    - log #T / Fintype.card V) 0 + degErr G o

section elementary

variable {ι : Type*} {T : Finset ι}

theorem avg_mono {f g : ι → ℝ} (h : ∀ l ∈ T, f l ≤ g l) : avg T f ≤ avg T g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_add (f g : ι → ℝ) : avg T (fun l => f l + g l) = avg T f + avg T g := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_mul (c : ℝ) (f : ι → ℝ) : avg T (fun l => c * f l) = c * avg T f := by
  simp [avg, ← mul_sum, mul_div_assoc]

theorem avg_const (hT : T.Nonempty) (c : ℝ) : avg T (fun _ => c) = c := by
  have : (#T : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  simp [avg]; field_simp

theorem exp_avg_le (hT : T.Nonempty) (f : ι → ℝ) : exp (avg T f) ≤ avg T (fun l => exp (f l)) := by
  have h0 : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  have h := convexOn_exp.map_sum_le (t := T) (w := fun _ => (1 : ℝ) / #T) (p := f)
    (fun _ _ => by positivity) (by simp; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at h
  calc exp (avg T f) = exp (1 / #T * ∑ l ∈ T, f l) := by rw [avg]; congr 1; ring
    _ ≤ _ := h
    _ = _ := by rw [avg]; ring

theorem rpow_step {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    x ^ t ≤ ((x + 1) ^ (1 + t) - x ^ (1 + t)) / (1 + t) := by
  have hx0 : 0 < x := by linarith
  have h := one_add_mul_self_le_rpow_one_add (s := 1 / x) (by
    have : 0 < 1 / x := by positivity
    linarith) (p := 1 + t) (by linarith)
  have e : (x + 1) ^ (1 + t) = x ^ (1 + t) * (1 + 1 / x) ^ (1 + t) := by
    rw [← mul_rpow hx0.le (by positivity)]; congr 1; field_simp
  have e2 : x ^ (1 + t) = x * x ^ t := by rw [rpow_add hx0, rpow_one]
  rw [le_div_iff₀ (by linarith), e]
  have h3 : x ^ (1 + t) * (1 + (1 + t) * (1 / x)) = x ^ (1 + t) + (1 + t) * x ^ t := by
    rw [e2]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (rpow_nonneg hx0.le (1 + t))]

theorem sum_rpow_le {t : ℝ} (ht : 0 ≤ t) (d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ range d, (max (j : ℝ) 1) ^ t ≤ (d : ℝ) ^ (1 + t) / (1 + t) + 1 := by
  induction d, hd using Nat.le_induction with
  | base => simp; positivity
  | succ d hd ih =>
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sum_range_succ, max_eq_left h1]
    have := rpow_step h1 ht
    push_cast
    rw [sub_div] at this
    linarith

theorem sum_score_le {t : ℝ} (ht : 0 ≤ t) (d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ range d, (max (j : ℝ) 1 / d) ^ t ≤ d / (1 + t) + 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have hp : 0 < (d : ℝ) ^ t := rpow_pos_of_pos h0 t
  have e : ∑ j ∈ range d, (max (j : ℝ) 1 / d) ^ t
      = (∑ j ∈ range d, (max (j : ℝ) 1) ^ t) / (d : ℝ) ^ t := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => div_rpow (by positivity) h0.le _
  rw [e, div_le_iff₀ hp]
  refine (sum_rpow_le ht d hd).trans ?_
  have : (d : ℝ) ^ (1 + t) = d * (d : ℝ) ^ t := by rw [rpow_add h0, rpow_one]
  have h2 : 1 ≤ (d : ℝ) ^ t := one_le_rpow h1 ht
  rw [this, add_mul, one_mul, div_mul_eq_mul_div]
  linarith

theorem sub_log_le {t : ℝ} (ht : 0 ≤ t) : t - log (1 + t) ≤ t ^ 2 / 2 := by
  have h := le_log_one_add_of_nonneg ht
  have : t - 2 * t / (t + 2) ≤ t ^ 2 / 2 := by
    rw [sub_le_iff_le_add, ← sub_nonneg]
    have : t ^ 2 / 2 + 2 * t / (t + 2) - t = t ^ 3 / (2 * (t + 2)) := by field_simp; ring
    rw [this]; positivity
  linarith

/-- The factor of one vertex. -/
theorem vertex_factor {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (d : ℕ) (hd : 1 ≤ d) :
    (∑ j ∈ range d, (max (j : ℝ) 1 / d) ^ t + (1 + log (1 + 2 * d))) / exp 1 * exp t ≤
      exp ((log d - 1) + t ^ 2 / 2 + 2 * (2 + log (1 + 2 * d)) / d) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have ht : 0 < 1 + t := by linarith
  set c := 2 + log (1 + 2 * (d : ℝ)) with hc
  have hc0 : 0 ≤ c := by
    have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 2 * d)
    linarith
  have hs := sum_score_le h0 d hd
  have key : ∑ j ∈ range d, (max (j : ℝ) 1 / d) ^ t + (1 + log (1 + 2 * d)) ≤
      exp (log d - log (1 + t) + 2 * c / d) := by
    rw [exp_add, exp_sub, exp_log hd0, exp_log ht]
    have h2 := add_one_le_exp (2 * c / d)
    calc _ ≤ d / (1 + t) + c := by linarith
      _ ≤ d / (1 + t) * (2 * c / d + 1) := by
          have : d / (1 + t) * (2 * c / d + 1) = d / (1 + t) + c * (2 / (1 + t)) := by
            field_simp; ring
          rw [this]
          have h3 : 1 ≤ 2 / (1 + t) := by rw [le_div_iff₀ ht]; linarith
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ exp (log d - log (1 + t) + 2 * c / d) / exp 1 * exp t := by gcongr
    _ = exp ((log d - 1) + (t - log (1 + t)) + 2 * c / d) := by
        rw [← exp_sub, ← exp_add]; congr 1; ring
    _ ≤ _ := by
        apply exp_le_exp.mpr
        linarith [sub_log_le h0]

end elementary

variable {G}

/-- The centred logarithmic score. -/
noncomputable def cent (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (l : List V) : ℝ :=
  ∑ y ∈ univ.erase o, (1 + log (max (rank G l y : ℝ) 1) - log (G.degree y))

theorem rank_start {o : V} {l : List V} (h : IsPathFrom G o l) : rank G l o = G.degree o := by
  obtain ⟨t, rfl⟩ := h.exists_tail
  rw [rank, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, List.idxOf_cons_self, and_iff_left_iff_imp]
  intro hz
  rw [List.idxOf_cons_ne _ hz.ne]; exact Nat.succ_pos _

theorem loss_eq {o : V} {l : List V} (h : IsPathFrom G o l) (hd : ∀ y, 1 ≤ G.degree y) :
    loss G l - (meanLogDeg G - 1) = (cent G o l + 1) / Fintype.card V := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  have ho : log (max (rank G l o : ℝ) 1) = log (G.degree o) := by
    rw [rank_start h, max_eq_left (by exact_mod_cast hd o)]
  have hc : ((#(univ.erase o) : ℕ) : ℝ) = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ o), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨o⟩)]
    simp
  have e1 := add_sum_erase univ (fun y => log (max (rank G l y : ℝ) 1)) (mem_univ o)
  have e2 := add_sum_erase univ (fun y => log (G.degree y : ℝ)) (mem_univ o)
  rw [loss, meanLogDeg, cent, ← e1, ← e2, ho, sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, hc]
  field_simp
  ring

theorem mgf {o : V} {T : Finset (List V)} (hT : ∀ l ∈ T, IsPathFrom G o l) (hne : T.Nonempty)
    (hd : ∀ y, 1 ≤ G.degree y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    avg T (fun l => exp (t * cent G o l)) ≤
      exp (Fintype.card V * (deficit G o T + t ^ 2 / 2)) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  have hT0 : (0 : ℝ) < #T := by exact_mod_cast hne.card_pos
  have hdeg : ∀ y, (1 : ℝ) ≤ G.degree y := fun y => by exact_mod_cast hd y
  have base := sum_prod_rank_le o T hT (fun y j => (max (j : ℝ) 1 / G.degree y) ^ t)
    (fun y j _ => by positivity)
    (fun y j hj => rpow_le_one (by positivity)
      ((div_le_one (by linarith [hdeg y])).mpr
        (max_le (by exact_mod_cast hj.le) (hdeg y))) h0)
  have hl : ∀ l : List V, exp (t * cent G o l) =
      (∏ y ∈ univ.erase o, (max (rank G l y : ℝ) 1 / G.degree y) ^ t)
        * ∏ _y ∈ univ.erase o, exp t := by
    intro l
    rw [cent, mul_sum, exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun y _ => ?_
    have hy : (0 : ℝ) < G.degree y := by linarith [hdeg y]
    rw [rpow_def_of_pos (by positivity), log_div (by positivity) hy.ne', ← exp_add]
    congr 1; ring
  have hs : ∑ l ∈ T, exp (t * cent G o l) ≤
      exp (∑ y ∈ univ.erase o, ((log (G.degree y) - 1) + t ^ 2 / 2
        + 2 * (2 + log (1 + 2 * G.degree y)) / G.degree y)) := by
    simp_rw [hl, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right base (by positivity)).trans ?_
    rw [← prod_mul_distrib, exp_sum]
    refine prod_le_prod₀ (fun y _ => ?_) (fun y _ => vertex_factor h0 h1 _ (hd y))
    have := log_nonneg (by linarith [hdeg y] : (1 : ℝ) ≤ 1 + 2 * G.degree y)
    positivity
  rw [avg, div_le_iff₀ hT0]
  refine hs.trans ?_
  rw [← exp_log hT0, ← exp_add]
  apply exp_le_exp.mpr
  have hc : ((#(univ.erase o) : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (card_le_univ _)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, deficit, degErr]
  set A := ∑ y ∈ univ.erase o, (log (G.degree y : ℝ) - 1)
  set B := ∑ y ∈ univ.erase o, 2 * (2 + log (1 + 2 * (G.degree y : ℝ))) / G.degree y
  have hm := le_max_left (A / Fintype.card V - log #T / Fintype.card V) 0
  have hm' : A - log #T ≤ Fintype.card V *
      max (A / Fintype.card V - log #T / Fintype.card V) 0 := by
    calc A - log #T = Fintype.card V * (A / Fintype.card V - log #T / Fintype.card V) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hN.le
  have hB : (Fintype.card V : ℝ) * (B / Fintype.card V) = B := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]

theorem cent_le {o : V} {l : List V} (h : IsPathFrom G o l) (hd : ∀ y, 1 ≤ G.degree y) :
    cent G o l ≤ Fintype.card V := by
  have : cent G o l ≤ ∑ _y ∈ univ.erase o, (1 : ℝ) := by
    refine sum_le_sum fun y hy => ?_
    have h1 : (1 : ℝ) ≤ G.degree y := by exact_mod_cast hd y
    have h2 : (rank G l y : ℝ) ≤ G.degree y := by
      exact_mod_cast (h.rank_lt (mem_erase.mp hy).1).le
    linarith [log_le_log (by positivity) (max_le h2 h1)]
  refine this.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_univ _

theorem avg_pos_part {o : V} {T : Finset (List V)} (hT : ∀ l ∈ T, IsPathFrom G o l)
    (hne : T.Nonempty) (hd : ∀ y, 1 ≤ G.degree y) :
    avg T (fun l => max (cent G o l) 0) ≤ Fintype.card V *
      √(2 * (deficit G o T + log 2 / Fintype.card V)) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ)
  have hδ : 0 ≤ deficit G o T := by
    refine add_nonneg (le_max_right _ _) (div_nonneg (sum_nonneg fun y _ => ?_) hN.le)
    have h1 : (1 : ℝ) ≤ G.degree y := by exact_mod_cast hd y
    have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 2 * G.degree y)
    positivity
  set η := deficit G o T + log 2 / N with hη
  have hη0 : 0 < η := add_pos_of_nonneg_of_pos hδ (div_pos (log_pos one_lt_two) hN)
  set t := √(2 * η) with ht
  have ht0 : 0 < t := sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = 2 * η := sq_sqrt (by linarith)
  by_cases h1 : t ≤ 1
  · have e1 : exp (t * avg T (fun l => max (cent G o l) 0)) ≤
        2 * exp (N * (deficit G o T + t ^ 2 / 2)) := by
      rw [← avg_mul]
      refine (exp_avg_le hne _).trans ?_
      have : avg T (fun l => exp (t * max (cent G o l) 0)) ≤
          avg T (fun l => 1 + exp (t * cent G o l)) := by
        refine avg_mono fun l _ => ?_
        rcases le_total (cent G o l) 0 with h | h
        · rw [max_eq_right h]; simp [(exp_pos _).le]
        · rw [max_eq_left h]; linarith
      refine this.trans ?_
      rw [avg_add, avg_const hne]
      have h2 := mgf hT hne hd ht0.le h1
      have h3 : 1 ≤ exp (N * (deficit G o T + t ^ 2 / 2)) := one_le_exp (by positivity)
      linarith
    have e0 : 2 * exp (N * (deficit G o T + t ^ 2 / 2)) =
        exp (log 2 + N * (deficit G o T + t ^ 2 / 2)) := by
      rw [exp_add, exp_log two_pos]
    rw [e0, exp_le_exp] at e1
    have e2 : log 2 + N * (deficit G o T + t ^ 2 / 2) = N * t ^ 2 := by
      have : N * (log 2 / N) = log 2 := by field_simp
      rw [ht2, ← this, hη]; ring
    rw [e2] at e1
    have : t * avg T (fun l => max (cent G o l) 0) ≤ t * (N * t) := by linarith [e1]
    exact le_of_mul_le_mul_left this ht0
  · have : avg T (fun l => max (cent G o l) 0) ≤ avg T (fun _ => N) :=
      avg_mono fun l hl => max_le (cent_le (hT l hl) hd) hN.le
    rw [avg_const hne] at this
    nlinarith

/-- The number of paths bounds the mean loss from below, since failed walks only lose mass. -/
theorem entropy_le_avg_loss {o : V} {T : Finset (List V)} (hT : ∀ l ∈ T, IsPathFrom G o l)
    (hne : T.Nonempty) : log #T / Fintype.card V ≤ avg T (loss G) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  have hT0 : (0 : ℝ) < #T := by exact_mod_cast hne.card_pos
  have h1 := sum_uniform_le_one o T hT
  have h2 : ∀ l ∈ T, ∏ y, (max (rank G l y : ℝ) 1)⁻¹ = exp (-(Fintype.card V) * loss G l) := by
    intro l _
    have : -(Fintype.card V : ℝ) * loss G l = ∑ y, -log (max (rank G l y : ℝ) 1) := by
      rw [loss, sum_neg_distrib]; field_simp
    rw [this, exp_sum]
    refine prod_congr rfl fun y _ => ?_
    rw [exp_neg, exp_log (by positivity)]
  rw [sum_congr rfl h2] at h1
  have h3 := exp_avg_le hne (fun l => -(Fintype.card V : ℝ) * loss G l)
  rw [avg_mul] at h3
  have h4 : exp (-(Fintype.card V : ℝ) * avg T (loss G)) ≤ exp (-log #T) := by
    refine h3.trans ?_
    rw [exp_neg, exp_log hT0, avg, inv_eq_one_div]
    exact div_le_div_of_nonneg_right h1 hT0.le
  rw [exp_le_exp] at h4
  rw [div_le_iff₀ hN]
  linarith

/-- **Mean absolute deviation of the loss.** -/
theorem avg_abs_loss_le {o : V} {T : Finset (List V)} (hT : ∀ l ∈ T, IsPathFrom G o l)
    (hne : T.Nonempty) (hd : ∀ y, 1 ≤ G.degree y) :
    avg T (fun l => |loss G l - (meanLogDeg G - 1)|) ≤
      2 * √(2 * (deficit G o T + log 2 / Fintype.card V)) + 2 / Fintype.card V
        + (meanLogDeg G - 1 - log #T / Fintype.card V) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  have h1 := avg_pos_part hT hne hd
  have h2 := entropy_le_avg_loss hT hne
  have h3 : avg T (fun l => |loss G l - (meanLogDeg G - 1)|) ≤
      avg T (fun l => (2 / Fintype.card V * max (cent G o l) 0 + (-1) * loss G l)
        + (2 / Fintype.card V + (meanLogDeg G - 1))) := by
    refine avg_mono fun l hl => ?_
    have e := loss_eq (hT l hl) hd
    have h5 : (cent G o l + 1) / Fintype.card V ≤
        1 / Fintype.card V * max (cent G o l) 0 + 1 / Fintype.card V := by
      rw [div_le_iff₀ hN]
      have : (1 / (Fintype.card V : ℝ) * max (cent G o l) 0 + 1 / Fintype.card V)
          * Fintype.card V = max (cent G o l) 0 + 1 := by field_simp
      rw [this]; linarith [le_max_left (cent G o l) 0]
    have h6 : 0 ≤ 1 / (Fintype.card V : ℝ) * max (cent G o l) 0 := by positivity
    have h7 : 0 < 1 / (Fintype.card V : ℝ) := by positivity
    have h8 : 2 / (Fintype.card V : ℝ) = 2 * (1 / Fintype.card V) := by ring
    rw [abs_le, h8]
    constructor <;> nlinarith
  refine h3.trans ?_
  rw [avg_add, avg_add, avg_mul, avg_mul, avg_const hne]
  have h9 : 2 / (Fintype.card V : ℝ) * avg T (fun l => max (cent G o l) 0) ≤
      2 * √(2 * (deficit G o T + log 2 / Fintype.card V)) := by
    calc _ ≤ 2 / (Fintype.card V : ℝ) * (Fintype.card V *
          √(2 * (deficit G o T + log 2 / Fintype.card V))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  linarith

#print axioms avg_abs_loss_le
end TourRank
