import CubeCount.PoissonLim

/-! # The numbers

For `μ = 9/5` and `y₀ = 11/45` the bound `Vp μ y₀` is at most `0.1533884`. The sums over `1 ≤ i, j ≤ 12` are
evaluated in rational arithmetic by the kernel, the rest is estimated by a tangent of the logarithm. -/

namespace CubeCount
open Finset

/-- Upper bounds for `log ((34 + 11 m) / 34)`, for products `m` of two numbers up to 12. -/
def qt (m : ℕ) : ℚ := (match m with
  | 1 => 280301967
  | 2 => 498991168
  | 3 => 678332096
  | 4 => 830348304
  | 5 => 962275847
  | 6 => 1078809663
  | 7 => 1183169678
  | 8 => 1277660522
  | 9 => 1363988605
  | 10 => 1443452776
  | 11 => 1517064594
  | 12 => 1585627265
  | 14 => 1710081440
  | 15 => 1766944302
  | 16 => 1820747008
  | 18 => 1920376849
  | 20 => 2010973744
  | 21 => 2053369303
  | 22 => 2094040343
  | 24 => 2170732963
  | 25 => 2206980754
  | 27 => 2275757852
  | 28 => 2308450214
  | 30 => 2370793345
  | 32 => 2429476846
  | 33 => 2457575758
  | 35 => 2511510397
  | 36 => 2537424686
  | 40 => 2634846799
  | 42 => 2680215404
  | 44 => 2723614719
  | 45 => 2744627909
  | 48 => 2805141327
  | 49 => 2824525194
  | 50 => 2843540460
  | 54 => 2916179643
  | 55 => 2933543931
  | 56 => 2950611840
  | 60 => 3016111437
  | 63 => 3062565954
  | 64 => 3077583301
  | 66 => 3106957910
  | 70 => 3163238746
  | 72 => 3190234250
  | 77 => 3254697103
  | 80 => 3291470048
  | 81 => 3303433214
  | 84 => 3338487255
  | 88 => 3383392759
  | 90 => 3405111282
  | 96 => 3467572452
  | 99 => 3497398432
  | 100 => 3507145961
  | 108 => 3581883617
  | 110 => 3599726750
  | 120 => 3684457930
  | 121 => 3692549185
  | 132 => 3777482702
  | 144 => 3862585575
  | _ => 0) / 10 ^ 9

/-- Poisson weights without the exponential factor. -/
def rq (i : ℕ) : ℚ := (9 / 5) ^ i / i.factorial

theorem table : ∀ i ∈ range 12, ∀ j ∈ range 12, ((34 + 11 * ((i + 1) * (j + 1)) : ℕ) : ℚ) / 34 ≤
    ∑ k ∈ range 26, qt ((i + 1) * (j + 1)) ^ k / (k.factorial : ℚ) := by decide +kernel

theorem sumR1 : (1330045037183 / 10 ^ 11 : ℚ) ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, rq (i + 1) * rq (j + 1) *
    (qt 20 + (11 * ((i + 1) * (j + 1) : ℕ) - 220) / 254 - qt ((i + 1) * (j + 1))) := by decide +kernel

theorem sumRf : (390273287291 / 10 ^ 10 : ℚ) ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, rq (i + 1) * rq (j + 1) *
      (45 * (((i + 1) * (j + 1) : ℕ) - 1) / (34 + 11 * ((i + 1) * (j + 1) : ℕ))) ∧
    ∑ i ∈ range 12, ∑ j ∈ range 12, rq (i + 1) * rq (j + 1) *
      (45 * (((i + 1) * (j + 1) : ℕ) - 1) / (34 + 11 * ((i + 1) * (j + 1) : ℕ))) ≤ (390273287292 / 10 ^ 10 : ℚ) := by
  decide +kernel

theorem sumRw : (254989356448 / 10 ^ 10 : ℚ) ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, rq (i + 1) * rq (j + 1) := by
  decide +kernel

/-! ## Values of the exponential function -/

theorem exp_neg_bounds : (0.1652988882 : ℝ) ≤ Real.exp (-(9 / 5)) ∧
    Real.exp (-(9 / 5)) ≤ 0.1652988883 := by
  have h1 : ∑ k ∈ range 20, (9 / 5 : ℝ) ^ k / k.factorial ≤ Real.exp (9 / 5) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 20
  have h2 := Real.exp_bound' (x := 9 / 10) (by norm_num) (by norm_num) (n := 16) (by norm_num)
  have h3 : Real.exp (9 / 5) = Real.exp (9 / 10) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num
  have e0 := Real.exp_pos (9 / 5 : ℝ)
  rw [Real.exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num) e0, h3]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le h2 2).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [inv_le_comm₀ e0 (by norm_num)]
    refine le_trans ?_ h1
    norm_num [sum_range_succ, Nat.factorial]

/-- Upper bounds for the exponential function give lower bounds for logarithms. -/
theorem le_log_of {q v : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hv : 0 < v)
    (h : ∑ m ∈ range 14, q ^ m / m.factorial + q ^ 14 * (14 + 1) / (Nat.factorial 14 * 14) ≤ v) :
    q ≤ Real.log v := by
  rw [Real.le_log_iff_exp_le hv]
  have := Real.exp_bound' h0 h1 (n := 14) (by norm_num)
  push_cast at this
  exact this.trans h

theorem log_y : Real.log (34 / 45) ≤ -0.280301964 := by
  have : (0.280301964 : ℝ) ≤ Real.log (45 / 34) := by
    refine le_log_of (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  rw [show (34 / 45 : ℝ) = (45 / 34)⁻¹ by norm_num, Real.log_inv]
  linarith

theorem log_table {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 12) (hb : 1 ≤ b) (hb' : b ≤ 12) :
    Real.log ((34 + 11 * (a * b)) / 34) ≤ (qt (a * b) : ℝ) := by
  have h := table (a - 1) (mem_range.mpr (by omega)) (b - 1) (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h
  have h1 : (((34 + 11 * (a * b) : ℕ) : ℚ) / 34 : ℝ) ≤
      ((∑ k ∈ range 26, qt (a * b) ^ k / (k.factorial : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
  have q0 : (0 : ℝ) ≤ (qt (a * b) : ℝ) := by
    have : ∀ m, (0 : ℚ) ≤ qt m := fun m => by
      unfold qt
      refine div_nonneg ?_ (by positivity)
      split <;> norm_num
    exact_mod_cast this _
  have h2 := Real.sum_le_exp_of_nonneg q0 26
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ h2
  push_cast at h1
  exact h1

/-! ## Sums over pairs -/

/-- `HS μ g v`: the mean of `g` for two independent Poisson variables is `v`. -/
def HS (μ : ℝ) (g : ℕ → ℕ → ℝ) (v : ℝ) : Prop :=
  HasSum (fun x : ℕ × ℕ => po μ x.1 * po μ x.2 * g x.1 x.2) v

theorem HS.PP {μ : ℝ} {g : ℕ → ℕ → ℝ} {v : ℝ} (h : HS μ g v) : PP μ g = v := h.tsum_eq

theorem HS.add {μ : ℝ} {g g' : ℕ → ℕ → ℝ} {v v' : ℝ} (h : HS μ g v) (h' : HS μ g' v') :
    HS μ (fun a b => g a b + g' a b) (v + v') := by
  refine (HasSum.add h h').congr_fun ?_
  intro x; ring

theorem HS.smul {μ : ℝ} {g : ℕ → ℕ → ℝ} {v : ℝ} (c : ℝ) (h : HS μ g v) :
    HS μ (fun a b => c * g a b) (c * v) := by
  refine (HasSum.mul_left c h).congr_fun ?_
  intro x; ring

theorem HS.mono {μ : ℝ} (hμ : 0 ≤ μ) {g g' : ℕ → ℕ → ℝ} {v v' : ℝ} (h : HS μ g v) (h' : HS μ g' v')
    (hle : ∀ a b, g a b ≤ g' a b) : v ≤ v' := by
  have key : ∀ x : ℕ × ℕ, po μ x.1 * po μ x.2 * g x.1 x.2 ≤ po μ x.1 * po μ x.2 * g' x.1 x.2 := ?_
  · have e1 : ∑' x : ℕ × ℕ, po μ x.1 * po μ x.2 * g x.1 x.2 = v := HasSum.tsum_eq h
    have e2 : ∑' x : ℕ × ℕ, po μ x.1 * po μ x.2 * g' x.1 x.2 = v' := HasSum.tsum_eq h'
    rw [← e1, ← e2]
    exact Summable.tsum_le_tsum key (HasSum.summable h) (HasSum.summable h')
  intro x
  have h1 := po_nonneg hμ x.1
  have h2 := po_nonneg hμ x.2
  exact mul_le_mul_of_nonneg_left (hle x.1 x.2) (mul_nonneg h1 h2)

theorem HS_of_growth {μ : ℝ} (hμ : 0 ≤ μ) {g : ℕ → ℕ → ℝ} {B : ℝ} (hg : Growth g B) :
    HS μ g (CubeCount.PP μ g) := by
  have key : ∀ x : ℕ × ℕ, ‖po μ x.1 * po μ x.2 * g x.1 x.2‖ ≤ dom μ x.1 * dom μ x.2 * B := fun x =>
    term_le (X := μ) (u := po μ x.1) (v := po μ x.2) (a := x.1) (b := x.2) hg hμ (po_nonneg hμ x.1)
      (po_nonneg hμ x.2) (po_le hμ (le_refl μ) x.1) (po_le hμ (le_refl μ) x.2)
  exact Summable.hasSum (Summable.of_norm_bounded (dom2_summable hμ B) key)

theorem hasSum_prod_pos {f g : ℕ → ℝ} {s t : ℝ} (n1 : ∀ i, 0 ≤ f i) (n2 : ∀ i, 0 ≤ g i)
    (h : HasSum f s) (h' : HasSum g t) : HasSum (fun x : ℕ × ℕ => f x.1 * g x.2) (s * t) :=
  h.mul h' (Summable.mul_of_nonneg h.summable h'.summable n1 n2)

theorem HS_mul {μ : ℝ} (hμ : 0 ≤ μ) {u v : ℕ → ℝ} {s t : ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : HasSum (fun i => po μ i * u i) s) (h' : HasSum (fun i => po μ i * v i) t) :
    HS μ (fun a b => u a * v b) (s * t) := by
  have h3 := hasSum_prod_pos (fun i => mul_nonneg (po_nonneg hμ i) (hu i))
    (fun i => mul_nonneg (po_nonneg hμ i) (hv i)) h h'
  have e : (fun x : ℕ × ℕ => po μ x.1 * po μ x.2 * (u x.1 * v x.2)) =
      fun x : ℕ × ℕ => (po μ x.1 * u x.1) * (po μ x.2 * v x.2) := by funext x; ring
  unfold HS
  rw [e]
  exact h3

/-- The indicator of the positive numbers. -/
def i1 (a : ℕ) : ℝ := if 1 ≤ a then 1 else 0

theorem i1_nonneg (a : ℕ) : 0 ≤ i1 a := by unfold i1; split_ifs <;> simp

theorem hasSum_po (μ : ℝ) : HasSum (po μ) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (Real.exp (-μ))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun fun i => ?_
  unfold po; ring

theorem hasSum_i1 (μ : ℝ) : HasSum (fun i => po μ i * i1 i) (1 - Real.exp (-μ)) := by
  have h := (hasSum_po μ).sub (hasSum_ite_eq 0 (Real.exp (-μ)))
  refine h.congr_fun fun i => ?_
  cases i with
  | zero => simp [po, i1]
  | succ i => simp [i1]

theorem hasSum_id (μ : ℝ) : HasSum (fun i : ℕ => po μ i * (i : ℝ)) μ := by
  have h := (hasSum_po μ).mul_left μ
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  refine h.congr_fun fun i => ?_
  unfold po
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- A function on the box. -/
def bx (f : ℕ → ℝ) (a b : ℕ) : ℝ := if (1 ≤ a ∧ a ≤ 12) ∧ 1 ≤ b ∧ b ≤ 12 then f (a * b) else 0

theorem HS_box (f : ℕ → ℝ) : HS (9 / 5) (bx f) (Real.exp (-(9 / 5)) ^ 2 * ∑ i ∈ range 12, ∑ j ∈ range 12,
    ((rq (i + 1) : ℚ) : ℝ) * ((rq (j + 1) : ℚ) : ℝ) * f ((i + 1) * (j + 1))) := by
  have h : HasSum (fun x : ℕ × ℕ => po (9 / 5) x.1 * po (9 / 5) x.2 * bx f x.1 x.2)
      (∑ x ∈ (range 13) ×ˢ (range 13), po (9 / 5) x.1 * po (9 / 5) x.2 * bx f x.1 x.2) :=
    hasSum_sum_of_ne_finset_zero (fun x hx => by
      rw [mem_product, mem_range, mem_range] at hx
      rw [bx, ite_eq_right (by omega), mul_zero])
  unfold HS
  convert h using 1
  rw [sum_product, sum_range_succ' _ 12, mul_sum]
  have z : ∑ j ∈ range 13, po (9 / 5) 0 * po (9 / 5) j * bx f 0 j = 0 :=
    sum_eq_zero fun j _ => by simp [bx]
  rw [z, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [sum_range_succ' _ 12, mul_sum]
  have z : po (9 / 5) (i + 1) * po (9 / 5) 0 * bx f (i + 1) 0 = 0 := by simp [bx]
  rw [z, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [bx, ite_eq_left (by omega)]
  unfold po rq
  push_cast
  ring

/-! ## The three means -/

theorem ph_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : ph (11 / 45) a b =
    ((a : ℝ) + b) / 2 * Real.log (34 / 45) + Real.log ((34 + 11 * (a * b)) / 34) := by
  rw [ph, ite_eq_left ⟨ha, hb⟩]
  have e1 : (1 : ℝ) - 11 / 45 = 34 / 45 := by norm_num
  have e2 : 1 + 11 / 45 * ((a : ℝ) * b - 1) = 34 / 45 * ((34 + 11 * (a * b)) / 34) := by ring
  rw [e1, e2, Real.log_mul (by norm_num) (by positivity)]
  ring

theorem mean_ph : PP (9 / 5) (ph (11 / 45)) ≤ 0.1533883 := by
  have μ0 : (0 : ℝ) ≤ 9 / 5 := by norm_num
  have g := HS_of_growth μ0 (growth_all (y₀ := 11 / 45) (by norm_num) (by norm_num)).1
  have hi := hasSum_i1 (9 / 5)
  have hd := hasSum_id (9 / 5)
  have id0 : ∀ i : ℕ, (0 : ℝ) ≤ i := fun i => Nat.cast_nonneg i
  set E := Real.exp (-(9 / 5)) with hE
  obtain ⟨E1, E2⟩ := exp_neg_bounds
  set Q := (qt 20 : ℝ) with hQ
  -- the majorant
  have m1 := (HS_mul μ0 id0 i1_nonneg hd hi).smul (-(0.280301964 / 2))
  have m2 := (HS_mul μ0 i1_nonneg id0 hi hd).smul (-(0.280301964 / 2))
  have m3 := (HS_mul μ0 i1_nonneg i1_nonneg hi hi).smul (Q - 220 / 254)
  have m4 := (HS_mul μ0 id0 id0 hd hd).smul (11 / 254)
  have m5 := (HS_box fun m => Q + (11 * m - 220) / 254 - (qt m : ℝ)).smul (-1)
  have m := (((m1.add m2).add m3).add m4).add m5
  have h := g.mono μ0 m fun a b => by
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · obtain ⟨ha, hb⟩ := hab
      have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      rw [ph_eq ha hb]
      simp only [i1, ha, hb, ite_true, mul_one, one_mul]
      have l1 := mul_le_mul_of_nonneg_left log_y (by positivity : 0 ≤ ((a : ℝ) + b) / 2)
      by_cases hbox : a ≤ 12 ∧ b ≤ 12
      · have l2 := log_table ha hbox.1 hb hbox.2
        rw [bx, ite_eq_left ⟨⟨ha, hbox.1⟩, hb, hbox.2⟩]
        push_cast
        linarith
      · rw [bx, ite_eq_right (by tauto)]
        have l3 : Real.log (254 / 34) ≤ Q := by
          have := log_table (a := 4) (b := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          norm_num at this ⊢
          exact this
        have l4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (34 + 11 * (a * b)) / 254)
        have l5 : Real.log ((34 + 11 * ((a : ℝ) * b)) / 34) =
            Real.log ((34 + 11 * (a * b)) / 254) + Real.log (254 / 34) := by
          rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
        rw [l5]
        linarith
    · rw [ph, ite_eq_right hab, bx, ite_eq_right (by tauto)]
      rcases not_and_or.mp hab with h0 | h0
      · have : a = 0 := by omega
        subst this; simp [i1]
      · have : b = 0 := by omega
        subst this; simp [i1]
  refine h.trans ?_
  have R : (1330045037183 / 10 ^ 11 : ℝ) ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * (Q + (11 * (((i + 1) * (j + 1) : ℕ) : ℝ) - 220) / 254 -
        (qt ((i + 1) * (j + 1)) : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr sumR1
    rw [hQ]
    push_cast at this ⊢
    exact this
  set R1 := ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * (Q + (11 * (((i + 1) * (j + 1) : ℕ) : ℝ) - 220) / 254 -
        (qt ((i + 1) * (j + 1)) : ℝ)) with hR1
  have Qv : Q = 2010973744 / 10 ^ 9 := by rw [hQ]; norm_num [qt]
  have E0 : (0 : ℝ) ≤ E := by linarith
  have E3 : (0.1652988882 : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by norm_num) E1 2
  have E4 : E ^ 2 ≤ (0.1652988883 : ℝ) ^ 2 := pow_le_pow_left₀ E0 E2 2
  have E5 : (0.1652988882 : ℝ) ^ 2 * (1330045037183 / 10 ^ 11) ≤ E ^ 2 * R1 :=
    mul_le_mul E3 R (by norm_num) (by positivity)
  rw [Qv]
  have e : (1 - E) * (1 - E) = 1 - 2 * E + E ^ 2 := by ring
  rw [e]
  norm_num at E3 E4 E5 E1 E2 ⊢
  linarith

theorem mean_pm : PP (9 / 5) pm = 9 / 5 * (1 - Real.exp (-(9 / 5))) - (1 - Real.exp (-(9 / 5))) ^ 2 := by
  have μ0 : (0 : ℝ) ≤ 9 / 5 := by norm_num
  have hi := hasSum_i1 (9 / 5)
  have hd := hasSum_id (9 / 5)
  have id0 : ∀ i : ℕ, (0 : ℝ) ≤ i := fun i => Nat.cast_nonneg i
  have m := (((HS_mul μ0 id0 i1_nonneg hd hi).smul (1 / 2)).add
    ((HS_mul μ0 i1_nonneg id0 hi hd).smul (1 / 2))).add ((HS_mul μ0 i1_nonneg i1_nonneg hi hi).smul (-1))
  have e : pm = fun a b : ℕ => 1 / 2 * ((a : ℝ) * i1 b) + 1 / 2 * (i1 a * (b : ℝ)) + -1 * (i1 a * i1 b) := by
    funext a b
    unfold pm
    by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b
    · simp only [i1, ha, hb, and_self, ite_true]; ring
    · have : b = 0 := by omega
      subst this; simp [i1]
    · have : a = 0 := by omega
      subst this; simp [i1]
    · have : a = 0 := by omega
      subst this; simp [i1]
  rw [e, m.PP]; ring

theorem mean_ph' : |PP (9 / 5) (ph' (11 / 45))| ≤ 0.0001 := by
  have μ0 : (0 : ℝ) ≤ 9 / 5 := by norm_num
  have g := HS_of_growth μ0 (growth_all (y₀ := 11 / 45) (by norm_num) (by norm_num)).2.1
  have gp := HS_of_growth μ0 (growth_all (y₀ := 11 / 45) (by norm_num) (by norm_num)).2.2
  rw [mean_pm] at gp
  have hi := hasSum_i1 (9 / 5)
  set E := Real.exp (-(9 / 5)) with hE
  obtain ⟨E1, E2⟩ := exp_neg_bounds
  let f : ℕ → ℝ := fun m => 45 * ((m : ℝ) - 1) / (34 + 11 * m)
  have ph'_eq : ∀ a b, 1 ≤ a → 1 ≤ b → ph' (11 / 45) a b = f (a * b) - 45 / 34 * pm a b := by
    intro a b ha hb
    rw [ph', pm, ite_eq_left ⟨ha, hb⟩, ite_eq_left ⟨ha, hb⟩]
    simp only [f]
    push_cast
    have : (0 : ℝ) < 34 + 11 * (a * b) := by positivity
    have e2 : 1 + 11 / 45 * ((a : ℝ) * b - 1) = (34 + 11 * (a * b)) / 45 := by ring
    rw [e2]
    field_simp
    ring
  have fb : ∀ m, 1 ≤ m → 0 ≤ f m ∧ f m ≤ 45 / 11 := by
    intro m hm
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) < 34 + 11 * m := by positivity
    simp only [f]
    constructor
    · exact div_nonneg (by linarith) this.le
    · rw [div_le_div_iff₀ this (by norm_num)]; linarith
  -- minorant and majorant
  have lo := ((HS_box f).smul 1).add (gp.smul (-(45 / 34)))
  have up := (((HS_mul μ0 i1_nonneg i1_nonneg hi hi).smul (45 / 11)).add
    (((HS_box fun _ => 1).smul (-(45 / 11))).add ((HS_box f).smul 1))).add (gp.smul (-(45 / 34)))
  have h1 := lo.mono μ0 g fun a b => by
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · rw [ph'_eq a b hab.1 hab.2, bx]
      have := (fb (a * b) (Nat.mul_pos hab.1 hab.2)).1
      split_ifs <;> linarith
    · rw [ph', ite_eq_right hab, pm, ite_eq_right hab, bx, ite_eq_right (by tauto)]; simp
  have h2 := g.mono μ0 up fun a b => by
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · rw [ph'_eq a b hab.1 hab.2, bx, bx]
      have := (fb (a * b) (Nat.mul_pos hab.1 hab.2)).2
      simp only [i1, hab.1, hab.2, ite_true]
      split_ifs <;> linarith
    · rw [ph', ite_eq_right hab, pm, ite_eq_right hab, bx, ite_eq_right (by tauto), bx,
        ite_eq_right (by tauto)]
      rcases not_and_or.mp hab with h0 | h0 <;> simp [i1, h0]
  have Rf1 : (390273287291 / 10 ^ 10 : ℝ) ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * f ((i + 1) * (j + 1)) := by
    have := (Rat.cast_le (K := ℝ)).mpr sumRf.1
    simp only [f]
    push_cast at this ⊢
    exact this
  have Rf2 : ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * f ((i + 1) * (j + 1)) ≤ 390273287292 / 10 ^ 10 := by
    have := (Rat.cast_le (K := ℝ)).mpr sumRf.2
    simp only [f]
    push_cast at this ⊢
    exact this
  have Rw1 : (254989356448 / 10 ^ 10 : ℝ) ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr sumRw
    simp only [mul_one]
    push_cast at this ⊢
    exact this
  set F := ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * f ((i + 1) * (j + 1)) with hF
  set W := ∑ i ∈ range 12, ∑ j ∈ range 12, ((rq (i + 1) : ℚ) : ℝ) *
      ((rq (j + 1) : ℚ) : ℝ) * 1 with hW
  have E0 : (0 : ℝ) ≤ E := by linarith
  have E3 : (0.1652988882 : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by norm_num) E1 2
  have E4 : E ^ 2 ≤ (0.1652988883 : ℝ) ^ 2 := pow_le_pow_left₀ E0 E2 2
  have E5 : (0.1652988882 : ℝ) ^ 2 * (390273287291 / 10 ^ 10) ≤ E ^ 2 * F :=
    mul_le_mul E3 Rf1 (by norm_num) (by positivity)
  have E6 : E ^ 2 * F ≤ (0.1652988883 : ℝ) ^ 2 * (390273287292 / 10 ^ 10) :=
    mul_le_mul E4 Rf2 (by linarith) (by norm_num)
  have E7 : (0.1652988882 : ℝ) ^ 2 * (254989356448 / 10 ^ 10) ≤ E ^ 2 * W :=
    mul_le_mul E3 Rw1 (by norm_num) (by positivity)
  have e : (1 - E) * (1 - E) = 1 - 2 * E + E ^ 2 := by ring
  have e' : (1 - E) ^ 2 = 1 - 2 * E + E ^ 2 := by ring
  rw [e'] at h1 h2
  rw [e] at h2
  rw [abs_le]
  norm_num at E1 E2 E3 E4 E5 E6 E7 h1 h2 ⊢
  constructor <;> linarith

/-- **The value of the bound.** -/
theorem Vp_le : Vp (9 / 5) (11 / 45) ≤ 0.1533884 ∧ 0 < PP (9 / 5) pm := by
  obtain ⟨E1, E2⟩ := exp_neg_bounds
  set E := Real.exp (-(9 / 5)) with hE
  have C : (0.8 : ℝ) ≤ PP (9 / 5) pm := by
    rw [mean_pm, ← hE]
    norm_num at E1 E2 ⊢
    nlinarith
  refine ⟨?_, by linarith⟩
  have A := mean_ph
  have B := mean_ph'
  have B2 : PP (9 / 5) (ph' (11 / 45)) ^ 2 ≤ 0.0001 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) B 2
  have : PP (9 / 5) (ph' (11 / 45)) ^ 2 / (2 * PP (9 / 5) pm) ≤ 0.0000001 := by
    rw [div_le_iff₀ (by linarith)]
    norm_num at B2 C ⊢
    linarith
  rw [Vp]
  norm_num at A this ⊢
  linarith

/-- **The constant.** -/
theorem beta_lt : (2 - 9 / 5 / (1 - Real.exp (-(9 / 5))) / 2 *
    (1 + Real.log (2 / (9 / 5 / (1 - Real.exp (-(9 / 5))) / 2)) - 0.1533885)) / 2 < 0.2105 := by
  obtain ⟨E1, E2⟩ := exp_neg_bounds
  set E := Real.exp (-(9 / 5)) with hE
  have s0 : 0 < 1 - E := by norm_num at E2 ⊢; linarith
  have e1 : 2 / (9 / 5 / (1 - E) / 2) = 20 / 9 * (1 - E) := by field_simp; norm_num
  have e2 : 9 / 5 / (1 - E) / 2 = 9 / 10 / (1 - E) := by field_simp; norm_num
  rw [e1, e2]
  have l : (0.617826125 : ℝ) ≤ Real.log (20 / 9 * (1 - E)) := by
    refine le_log_of (by norm_num) (by norm_num) (by positivity) ?_
    have : (20 / 9 * (1 - 0.1652988883) : ℝ) ≤ 20 / 9 * (1 - E) := by
      norm_num at E2 ⊢; linarith
    refine le_trans ?_ this
    norm_num [sum_range_succ, Nat.factorial]
  have h : 1.579 * (1 - E) < 9 / 10 * (1 + Real.log (20 / 9 * (1 - E)) - 0.1533885) := by
    norm_num at E1 E2 l ⊢
    linarith
  have h2 : (1.579 : ℝ) < 9 / 10 / (1 - E) * (1 + Real.log (20 / 9 * (1 - E)) - 0.1533885) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ s0]; exact h
  norm_num at h2 ⊢
  linarith

end CubeCount
