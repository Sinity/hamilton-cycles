import Products30.Basic
import Products30.SmallTreeCut

/-!
# Lemma `tree`: spanning tree of maximum degree at most `n m - 2`
-/

namespace ProductCycles
open Finset SimpleGraph
open scoped Classical

lemma h_ge_four {m : ℕ} (hm : 2 ^ 128 ≤ m) : 4 ≤ h m := by
  unfold h
  have h1 : (128 : ℝ) ≤ Real.logb 2 m := by
    have hpow : ((2 : ℝ) ^ (128 : ℕ)) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (128 : ℝ) = ((128 : ℕ) : ℝ) * Real.logb 2 2 := by
          rw [Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      _ = Real.logb 2 ((2 : ℝ) ^ (128 : ℕ)) := (Real.logb_pow 2 2 128).symm
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have h2 : (4 : ℝ) ≤ √(Real.logb 2 m / 8) := by
    rw [show (4 : ℝ) = √16 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  exact Nat.le_floor h2

lemma n_ge_sixteen {m : ℕ} (hm : 2 ^ 128 ≤ m) : 16 ≤ n m := by
  unfold n
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ h m := Nat.pow_le_pow_right (by norm_num) (h_ge_four hm)

lemma eight_h_sq_le_logb {m : ℕ} (hm : 2 ^ 128 ≤ m) : 8 * ((h m : ℝ) ^ 2) ≤ Real.logb 2 m := by
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have hlog : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by
    have : 1 ≤ m := le_trans (by norm_num) hm
    exact_mod_cast this)
  have hle : (h m : ℝ) ≤ √(Real.logb 2 m / 8) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsq : (h m : ℝ) ^ 2 ≤ Real.logb 2 m / 8 := by
    have := mul_self_le_mul_self (Nat.cast_nonneg _) hle
    rwa [← sq, Real.mul_self_sqrt (by linarith)] at this
  linarith

lemma n_pow_32_le {m : ℕ} (hm : 2 ^ 128 ≤ m) : (n m) ^ 32 ≤ m := by
  have h4 := h_ge_four hm
  have h32 : (32 * h m : ℝ) ≤ Real.logb 2 m := by
    have h4' : (4 : ℝ) ≤ h m := by exact_mod_cast h4
    have h8 := eight_h_sq_le_logb hm
    nlinarith
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have hpow : ((n m ^ 32 : ℕ) : ℝ) ≤ (m : ℝ) := by
    unfold n
    rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ (h m * 32) = (2 : ℝ) ^ ((h m * 32 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    rw [h2, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hm_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  exact_mod_cast hpow

private lemma linear_le_pow_half' : ∀ q : ℕ, 64 ≤ q → 2 * (12 * (2 * q + 1) + 16) ≤ 2 ^ q := by
  intro q hq
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 64 := ⟨q - 64, by omega⟩
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [show d + 1 + 64 = (d + 64) + 1 by omega, pow_succ]
    omega

lemma linear_bound_log {k : ℕ} (hk : 128 ≤ k) : 2 * (12 * k + 16) ≤ 2 ^ (k / 2) := by
  have h1 := linear_le_pow_half' (k / 2) (by omega)
  have h2 : k ≤ 2 * (k / 2) + 1 := by omega
  omega

/-- Degree of a vertex in `boxPi T` is the sum of its degrees in each factor. -/
private lemma card_nb_boxPi {s : ℕ} {V : Fin s → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (T : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    #(Win.nb (boxPi T) x) = ∑ i : Fin s, #(Win.nb (T i) (x i)) := by
  let S (i : Fin s) : Finset (∀ j, V j) :=
    (Win.nb (T i) (x i)).map ⟨fun u => Function.update x i u, fun u1 u2 h => by
      simpa using congrFun h i⟩
  have heq : Win.nb (boxPi T) x = Finset.univ.biUnion S := by
    ext y
    simp only [Win.mem_nb, mem_biUnion, mem_univ, true_and, S, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, hrest⟩
      refine ⟨i, y i, hi, ?_⟩
      ext j; by_cases hji : j = i
      · subst hji; exact Function.update_self j (y j) x
      · exact (Function.update_of_ne hji (y i) x).trans (hrest j hji)
    · rintro ⟨i, u, hu, rfl⟩
      refine ⟨i, ?_, fun j hji => (Function.update_of_ne hji u x).symm⟩
      change (T i).Adj (x i) (Function.update x i u i)
      rw [Function.update_self]; exact hu
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s))) S := by
    intro i _ j _ hij
    exact Finset.disjoint_left.2 fun y hyi hyj => by
      simp only [S, mem_map, Win.mem_nb] at hyi hyj
      obtain ⟨u, hu, rfl⟩ := hyi
      obtain ⟨v, hv, heq'⟩ := hyj
      have h1 := congrFun heq' i
      change Function.update x j v i = Function.update x i u i at h1
      rw [Function.update_self, Function.update_of_ne hij] at h1
      exact hu.ne h1
  rw [heq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => card_map _

/-- **Lemma `tree`.** For `m ≥ 2 ^ 128` and `s = ⌈m / (n m - 5)⌉₊`, a product of `s` connected
graphs each with `2 ≤ |V i| ≤ m` has a spanning tree of maximum degree at most `n m - 2`, and at
least `m ^ 8` vertices. -/
theorem small_tree {m : ℕ} (hm : 2 ^ 128 ≤ m)
    {s : ℕ} (hs : s = ⌈(m : ℝ) / (n m - 5)⌉₊)
    {V : Fin s → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (hG : ∀ i, (G i).Connected ∧ 2 ≤ Fintype.card (V i) ∧ Fintype.card (V i) ≤ m) :
    ∃ T ≤ boxPi G, T.Connected ∧ (∀ v, #(Win.nb T v) ≤ n m - 2) ∧
      m ^ 8 ≤ Fintype.card (∀ i, V i) := by
  have hn16 : 16 ≤ n m := n_ge_sixteen hm
  have hn16' : (16 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hn16
  have hn32 : (n m) ^ 32 ≤ m := n_pow_32_le hm
  have hk_ge : 128 ≤ Nat.log 2 m := by
    calc 128 = Nat.log 2 (2 ^ 128) := (Nat.log_pow (by norm_num) 128).symm
      _ ≤ Nat.log 2 m := Nat.log_mono_right hm
  set k := Nat.log 2 m
  have h2k_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h32h : 32 * h m ≤ k := by
    have : 2 ^ (32 * h m) ≤ m := by rw [mul_comm, pow_mul]; exact hn32
    have hlt : 2 ^ (32 * h m) < 2 ^ (k + 1) := lt_of_le_of_lt this hm_lt
    have : 32 * h m < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
    omega
  have hn_sq_le : (n m) ^ 2 ≤ 2 ^ (k / 16) := by
    unfold n; rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs_ge_div : (m : ℝ) / ((n m : ℝ) - 5) ≤ (s : ℝ) := by
    rw [hs]; exact Nat.le_ceil _
  have hs_ge_mn : (m : ℝ) / (n m : ℝ) ≤ (s : ℝ) := by
    refine le_trans ?_ hs_ge_div
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by linarith) (by linarith)
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge_mn
    exact_mod_cast this
  have hs_pos' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_le_m : s ≤ m := by
    rw [hs]
    refine Nat.ceil_le.2 ((div_le_iff₀ (by linarith : (0 : ℝ) < (n m : ℝ) - 5)).2 ?_)
    nlinarith
  have hm8_le_card : m ^ 8 ≤ Fintype.card (∀ i, V i) := by
    have hcard_ge : 2 ^ s ≤ Fintype.card (∀ i, V i) := by
      rw [Fintype.card_pi]
      calc 2 ^ s = ∏ _i : Fin s, 2 := by simp
        _ ≤ ∏ i : Fin s, Fintype.card (V i) := Finset.prod_le_prod' fun i _ => (hG i).2.1
    have h8k_le_s : 8 * (k + 1) ≤ s := by
      have hlin := linear_bound_log hk_ge
      have h1 : 8 * (k + 1) * n m ≤ 2 ^ (k / 2) * 2 ^ (k / 16) := by
        refine Nat.mul_le_mul (by omega) ?_
        calc n m ≤ (n m) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ 2 ^ (k / 16) := hn_sq_le
      have h2 : 2 ^ (k / 2) * 2 ^ (k / 16) ≤ m := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2k_le
      have h3 : (8 * (k + 1) : ℝ) ≤ (m : ℝ) / (n m : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast h1.trans h2
      exact_mod_cast h3.trans hs_ge_mn
    calc m ^ 8 ≤ (2 ^ (k + 1)) ^ 8 := Nat.pow_le_pow_left hm_lt.le 8
      _ = 2 ^ (8 * (k + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h8k_le_s
      _ ≤ Fintype.card (∀ i, V i) := hcard_ge
  -- Replace each factor G i by a spanning tree T i
  choose T hTG hT using fun i => (hG i).1.exists_isTree_le
  let P : SimpleGraph (∀ i, V i) := boxPi T
  have hPG : P ≤ boxPi G := boxPi_mono hTG
  haveI : Nonempty (∀ i, V i) := Fintype.card_pos_iff.1 (by
    have : 0 < m ^ 8 := by positivity
    omega)
  let N := Fintype.card (∀ i, V i)
  let deg (x : ∀ i, V i) : ℕ := #(Win.nb P x)
  have hdeg_ge : ∀ x, s ≤ deg x := fun x => by
    show s ≤ #(Win.nb P x)
    rw [card_nb_boxPi]
    calc s = ∑ _i : Fin s, 1 := by simp
      _ ≤ ∑ i : Fin s, #(Win.nb (T i) (x i)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by have := (hG i).2.1; omega) (x i)
        obtain ⟨w⟩ := (hT i).1 (x i) y
        cases w with
        | nil => exact absurd rfl hy
        | @cons _ z _ e _ => exact Finset.card_pos.2 ⟨z, Win.mem_nb.2 e⟩
  have hdeg_le : ∀ x, deg x ≤ s * m := fun x => by
    show #(Win.nb P x) ≤ s * m
    rw [card_nb_boxPi]
    calc ∑ i : Fin s, #(Win.nb (T i) (x i))
        ≤ ∑ _i : Fin s, m := Finset.sum_le_sum fun i _ => (card_le_univ _).trans (hG i).2.2
      _ = s * m := by simp
  have hdeg_diff : ∀ x y, P.Adj x y → deg y ≤ deg x + m := fun x y hxy => by
    obtain ⟨i₀, hi₀, hrest⟩ := hxy
    show #(Win.nb P y) ≤ #(Win.nb P x) + m
    rw [card_nb_boxPi, card_nb_boxPi]
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀), ← Finset.add_sum_erase _ _ (mem_univ i₀)]
    have heq : ∑ i ∈ univ.erase i₀, #(Win.nb (T i) (y i)) =
        ∑ i ∈ univ.erase i₀, #(Win.nb (T i) (x i)) :=
      Finset.sum_congr rfl fun i hi => by rw [hrest i (mem_erase.1 hi).1]
    rw [heq]
    have h1 : #(Win.nb (T i₀) (y i₀)) ≤ m := (card_le_univ _).trans (hG i₀).2.2
    omega
  -- Edge capacity cap x y = 1 / max(deg x, deg y)
  let cap (x y : ∀ i, V i) : ℝ := if P.Adj x y then 1 / (max (deg x) (deg y) : ℝ) else 0
  let α : ℝ := (s : ℝ) / ((s : ℝ) + (m : ℝ))
  have hα_pos : 0 < α := by positivity
  have hcap_nonneg : ∀ x y, 0 ≤ cap x y := fun x y => by unfold cap; split_ifs <;> positivity
  have hcap_symm : ∀ x y, cap x y = cap y x := fun x y => by
    unfold cap; simp only [adj_comm, max_comm]
  have hdeg_ge' : ∀ x, (s : ℝ) ≤ (deg x : ℝ) := fun x => by exact_mod_cast hdeg_ge x
  have hcap_le_s : ∀ x y, cap x y ≤ 1 / (s : ℝ) := fun x y => by
    unfold cap; split_ifs
    · have hle : (s : ℝ) ≤ max (deg x : ℝ) (deg y : ℝ) := le_trans (hdeg_ge' x) (le_max_left _ _)
      exact one_div_le_one_div_of_le hs_pos' hle
    · positivity
  have hcap_ge_sm : ∀ x y, P.Adj x y → 1 / ((s * m : ℕ) : ℝ) ≤ cap x y := fun x y hxy => by
    unfold cap; simp only [hxy, ↓reduceIte]
    have h1 : max (deg x : ℝ) (deg y : ℝ) ≤ ((s * m : ℕ) : ℝ) :=
      max_le (by exact_mod_cast hdeg_le x) (by exact_mod_cast hdeg_le y)
    have h2 : (0 : ℝ) < max (deg x : ℝ) (deg y : ℝ) :=
      lt_of_lt_of_le hs_pos' (le_trans (hdeg_ge' x) (le_max_left _ _))
    exact one_div_le_one_div_of_le h2 h1
  have hrow_le_one : ∀ x, ∑ y, cap x y ≤ 1 := fun x => by
    have h1 : ∑ y, cap x y ≤ ∑ y ∈ Win.nb P x, (1 / (deg x : ℝ)) := by
      rw [← Finset.sum_subset (subset_univ (Win.nb P x)) (fun y _ hy => by
        unfold cap; simp [Win.mem_nb.not.1 hy])]
      refine Finset.sum_le_sum fun y hy => ?_
      unfold cap; simp only [Win.mem_nb.1 hy, ↓reduceIte]
      have hx_pos : (0 : ℝ) < (deg x : ℝ) := lt_of_lt_of_le hs_pos' (hdeg_ge' x)
      exact one_div_le_one_div_of_le hx_pos (le_max_left _ _)
    calc ∑ y, cap x y ≤ #(Win.nb P x) * (1 / (deg x : ℝ)) := by simpa [Finset.sum_const] using h1
      _ = 1 := by
        have hx_pos : (deg x : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le hs_pos' (hdeg_ge' x))
        show (deg x : ℝ) * (1 / (deg x : ℝ)) = 1
        field_simp
  have hrow_ge_α : ∀ x, α ≤ ∑ y, cap x y := fun x => by
    have h1 : ∑ y ∈ Win.nb P x, (1 / ((deg x : ℝ) + m)) ≤ ∑ y, cap x y := by
      rw [← Finset.sum_subset (subset_univ (Win.nb P x)) (fun y _ hy => by
        unfold cap; simp [Win.mem_nb.not.1 hy])]
      refine Finset.sum_le_sum fun y hy => ?_
      unfold cap; simp only [Win.mem_nb.1 hy, ↓reduceIte]
      have hmax : max (deg x : ℝ) (deg y : ℝ) ≤ (deg x : ℝ) + m :=
        max_le (by linarith) (by exact_mod_cast hdeg_diff x y (Win.mem_nb.1 hy))
      have hpos : (0 : ℝ) < max (deg x : ℝ) (deg y : ℝ) :=
        lt_of_lt_of_le hs_pos' (le_trans (hdeg_ge' x) (le_max_left _ _))
      exact one_div_le_one_div_of_le hpos hmax
    have h2 : α ≤ (deg x : ℝ) / ((deg x : ℝ) + m) := by
      unfold α
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (s : ℝ) ≤ deg x := by exact_mod_cast hdeg_ge x
      nlinarith
    calc α ≤ (deg x : ℝ) / ((deg x : ℝ) + m) := h2
      _ = #(Win.nb P x) * (1 / ((deg x : ℝ) + m)) := by show (deg x : ℝ) / _ = (deg x : ℝ) * _; ring
      _ ≤ ∑ y, cap x y := by simpa [Finset.sum_const] using h1
  -- Main cut capacity bound: every S with 1 ≤ #S and 2 * #S ≤ N has out-capacity ≥ α
  have hout_ge : ∀ S : Finset (∀ i, V i), 1 ≤ #S → 2 * #S ≤ N →
      α ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, cap x y := by
    intro S hS1 hS2
    by_cases h1 : #S = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      simp only [sum_singleton]
      have : ∑ y ∈ ({x} : Finset _)ᶜ, cap x y = ∑ y, cap x y := by
        rw [← Finset.sum_compl_add_sum {x} (fun y => cap x y)]
        simp [cap, P.loopless]
      rw [this]; exact hrow_ge_α x
    · by_cases hsmall : #S ≤ 2 * s * m ^ 2
      · -- Small set: use boxPi_tree_internal
        have htot : (#S : ℝ) * α ≤ ∑ x ∈ S, ∑ y, cap x y := by
          calc (#S : ℝ) * α = ∑ _x ∈ S, α := by simp
            _ ≤ ∑ x ∈ S, ∑ y, cap x y := Finset.sum_le_sum fun x _ => hrow_ge_α x
        have hint : ∑ x ∈ S, ∑ y ∈ S, cap x y ≤ (2 / (s : ℝ)) * xlog2 (#S : ℝ) := by
          calc ∑ x ∈ S, ∑ y ∈ S, cap x y
              ≤ ∑ x ∈ S, ∑ y ∈ S, (if P.Adj x y then (1 / (s : ℝ)) else 0) := by
                refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
                by_cases hxy : P.Adj x y
                · simp only [hxy, ↓reduceIte]; exact hcap_le_s x y
                · unfold cap; simp [hxy]
            _ = (1 / (s : ℝ)) * ∑ x ∈ S, ∑ y ∈ S, (if P.Adj x y then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            _ ≤ (1 / (s : ℝ)) * (2 * xlog2 (#S : ℝ)) :=
                mul_le_mul_of_nonneg_left (boxPi_tree_internal hT S) (by positivity)
            _ = (2 / (s : ℝ)) * xlog2 (#S : ℝ) := by ring
        have hlog_le : 4 * Real.logb 2 (#S : ℝ) ≤ (s : ℝ) * α := by
          have hS_le_pow : (#S : ℝ) ≤ (2 : ℝ) ^ (3 * k + 4) := by
            have h1' : #S ≤ 2 * m ^ 3 := by
              calc #S ≤ 2 * s * m ^ 2 := hsmall
                _ ≤ 2 * m * m ^ 2 := by nlinarith
                _ = 2 * m ^ 3 := by ring
            have h2' : 2 * m ^ 3 ≤ 2 ^ (3 * k + 4) := by
              calc 2 * m ^ 3 ≤ 2 * (2 ^ (k + 1)) ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm_lt.le 3)
                _ = 2 ^ (3 * k + 4) := by rw [← pow_mul, ← pow_succ']; ring_nf
            exact_mod_cast h1'.trans h2'
          have hlog_S : Real.logb 2 (#S : ℝ) ≤ (3 * k + 4 : ℕ) := by
            calc Real.logb 2 (#S : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (3 * k + 4)) :=
                  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hS1) hS_le_pow
              _ = (3 * k + 4 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          have hsa : (m : ℝ) / (2 * (n m : ℝ) ^ 2) ≤ (s : ℝ) * α := by
            unfold α
            have h1' : (s : ℝ) + m ≤ 2 * m := by
              have : (s : ℝ) ≤ m := by exact_mod_cast hs_le_m
              linarith
            have h2' : (m : ℝ) ^ 2 / (n m : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
              rw [← div_pow]
              exact pow_le_pow_left₀ (by positivity) hs_ge_mn 2
            calc (m : ℝ) / (2 * (n m : ℝ) ^ 2) = ((m : ℝ) ^ 2 / (n m : ℝ) ^ 2) / (2 * m) := by field_simp
              _ ≤ (s : ℝ) ^ 2 / ((s : ℝ) + m) := div_le_div₀ (by positivity) h2' (by positivity) h1'
              _ = (s : ℝ) * ((s : ℝ) / ((s : ℝ) + m)) := by ring
          have hlin := linear_bound_log hk_ge
          have hnum : (4 * (3 * k + 4 : ℕ) : ℝ) ≤ (m : ℝ) / (2 * (n m : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have hprod : 2 * (12 * k + 16) * (n m) ^ 2 ≤ m := by
              calc 2 * (12 * k + 16) * (n m) ^ 2 ≤ 2 ^ (k / 2) * 2 ^ (k / 16) :=
                    Nat.mul_le_mul hlin hn_sq_le
                _ = 2 ^ (k / 2 + k / 16) := (pow_add _ _ _).symm
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
                _ ≤ m := h2k_le
            have hprod' : (2 * (12 * k + 16) * (n m) ^ 2 : ℝ) ≤ m := by exact_mod_cast hprod
            push_cast at hprod' ⊢
            linarith
          linarith
        have hsplit : (∑ x ∈ S, ∑ y, cap x y) =
            (∑ x ∈ S, ∑ y ∈ S, cap x y) + (∑ x ∈ S, ∑ y ∈ Sᶜ, cap x y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_add_sum_compl S (cap x)).symm
        have hS2' : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (show 2 ≤ #S by omega)
        have hhalf : (2 / (s : ℝ)) * xlog2 (#S : ℝ) ≤ (#S : ℝ) * (α / 2) := by
          unfold xlog2
          have : 4 * Real.logb 2 (#S : ℝ) / (s : ℝ) ≤ α := (div_le_iff₀ hs_pos').2 (by linarith)
          have h1' : (2 / (s : ℝ)) * ((#S : ℝ) * Real.logb 2 (#S : ℝ)) =
              (#S : ℝ) * (4 * Real.logb 2 (#S : ℝ) / (s : ℝ) / 2) := by ring
          rw [h1']; nlinarith
        nlinarith
      · -- Large set: #S > 2 * s * m^2, use boxPi_large_cut
        push Not at hsmall
        let bdy := (S ×ˢ Sᶜ).filter fun p => P.Adj p.1 p.2
        have hcut := boxPi_large_cut (fun i => (hT i).1) (fun i => (hG i).2.2) S
        have hSc : N ≤ 2 * #Sᶜ := by
          have : #S + #Sᶜ = N := Finset.card_add_card_compl S
          omega
        have hcut_gt : s * m < #bdy := by
          have h1' : 2 * s * m ^ 2 * N < #S * (2 * #Sᶜ) := by
            calc 2 * s * m ^ 2 * N < #S * N := Nat.mul_lt_mul_of_pos_right hsmall (by omega)
              _ ≤ #S * (2 * #Sᶜ) := Nat.mul_le_mul_left _ hSc
          have h2' : #S * (2 * #Sᶜ) ≤ 2 * (#bdy * N * m) := by
            calc #S * (2 * #Sᶜ) = 2 * (#S * #Sᶜ) := by ring
              _ ≤ 2 * (#bdy * N * m) := Nat.mul_le_mul_left 2 hcut
          have h3' : 2 * (s * m) * (N * m) < 2 * #bdy * (N * m) := by linarith
          have h2lt : 2 * (s * m) < 2 * #bdy := Nat.lt_of_mul_lt_mul_right h3'
          exact Nat.lt_of_mul_lt_mul_left h2lt
        have hout_eq : (∑ x ∈ S, ∑ y ∈ Sᶜ, cap x y) = ∑ p ∈ bdy, cap p.1 p.2 := by
          rw [← Finset.sum_product']
          symm
          exact Finset.sum_subset (filter_subset _ _) fun p hp hnot => by
            have hnot' : ¬ P.Adj p.1 p.2 := fun h => hnot (mem_filter.2 ⟨hp, h⟩)
            unfold cap; simp [hnot']
        rw [hout_eq]
        have hge1 : (1 : ℝ) ≤ ∑ p ∈ bdy, cap p.1 p.2 := by
          calc (1 : ℝ) = ((s * m : ℕ) : ℝ) * (1 / ((s * m : ℕ) : ℝ)) := by
                have : ((s * m : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp
            _ ≤ (#bdy : ℝ) * (1 / ((s * m : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcut_gt.le) (by positivity)
            _ = ∑ _p ∈ bdy, (1 / ((s * m : ℕ) : ℝ)) := by simp
            _ ≤ ∑ p ∈ bdy, cap p.1 p.2 :=
                Finset.sum_le_sum fun p hp => hcap_ge_sm p.1 p.2 (mem_filter.1 hp).2
        have hα1 : α ≤ 1 := by unfold α; rw [div_le_one (by positivity)]; linarith
        exact hα1.trans hge1
  -- Apply Win.spanning with k = n m - 2
  have hwin : ∃ T' ≤ P, T'.Connected ∧ ∀ v, #(Win.nb T' v) ≤ n m - 2 := by
    refine Win.spanning (G := P) (k := n m - 2) (by omega) fun U f hf => ?_
    let C := Uᶜ.image f
    let fib (c : ∀ i, V i) : Finset (∀ i, V i) := Uᶜ.filter fun x => f x = c
    have hfib_ne : ∀ c ∈ C, 1 ≤ #(fib c) := fun c hc => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      exact Finset.card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    have hfib_disj : Set.PairwiseDisjoint (↑C : Set (∀ i, V i)) fib := by
      intro c1 _ c2 _ hne
      exact Finset.disjoint_left.2 fun x hx1 hx2 =>
        hne ((mem_filter.1 hx1).2.symm.trans (mem_filter.1 hx2).2)
    -- At most one fiber has 2 * #fib > N
    let big := C.filter fun c => N < 2 * #(fib c)
    have hbig_le : #big ≤ 1 := by
      by_contra! h2
      obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.1 h2
      have h1' : N < 2 * #(fib c1) := (mem_filter.1 hc1).2
      have h2' : N < 2 * #(fib c2) := (mem_filter.1 hc2).2
      have hdisj := hfib_disj (mem_filter.1 hc1).1 (mem_filter.1 hc2).1 hne
      have hsum : #(fib c1 ∪ fib c2) = #(fib c1) + #(fib c2) := card_union_of_disjoint hdisj
      have hle : #(fib c1 ∪ fib c2) ≤ N := card_le_univ _
      omega
    let small := C.filter fun c => 2 * #(fib c) ≤ N
    have hsmall_card : #C ≤ #small + 1 := by
      have : C = small ∪ big := by
        ext c; simp only [small, big, mem_union, mem_filter]
        constructor
        · intro hc; rcases le_or_gt (2 * #(fib c)) N with h | h
          · exact Or.inl ⟨hc, h⟩
          · exact Or.inr ⟨hc, h⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      rw [this]
      exact (card_union_le _ _).trans (Nat.add_le_add_left hbig_le _)
    -- Every edge leaving fib c lands in U
    have hbound : (#small : ℝ) * α ≤ (#U : ℝ) := by
      have h1' : (#small : ℝ) * α ≤ ∑ c ∈ small, ∑ x ∈ fib c, ∑ y ∈ (fib c)ᶜ, cap x y := by
        calc (#small : ℝ) * α = ∑ _c ∈ small, α := by simp
          _ ≤ ∑ c ∈ small, ∑ x ∈ fib c, ∑ y ∈ (fib c)ᶜ, cap x y :=
              Finset.sum_le_sum fun c hc => hout_ge (fib c) (hfib_ne c (mem_filter.1 hc).1) (mem_filter.1 hc).2
      have h2' : ∀ c ∈ small, ∑ x ∈ fib c, ∑ y ∈ (fib c)ᶜ, cap x y ≤ ∑ x ∈ fib c, ∑ y ∈ U, cap x y := by
        intro c _
        refine Finset.sum_le_sum fun x hx => ?_
        have hsub : ((fib c)ᶜ.filter fun y => P.Adj x y) ⊆ U := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          by_contra hyU
          have hxU : x ∉ U := mem_compl.1 (mem_filter.1 hx).1
          have hfx : f x = c := (mem_filter.1 hx).2
          have hfy : f y = c := (hf x y hxU hyU hy2).symm.trans hfx
          exact mem_compl.1 hy1 (mem_filter.2 ⟨mem_compl.2 hyU, hfy⟩)
        calc ∑ y ∈ (fib c)ᶜ, cap x y
            = ∑ y ∈ (fib c)ᶜ.filter fun y => P.Adj x y, cap x y := by
              symm; exact Finset.sum_subset (filter_subset _ _) fun y hy hnot => by
                have hnot' : ¬ P.Adj x y := fun h => hnot (mem_filter.2 ⟨hy, h⟩)
                unfold cap; simp [hnot']
          _ ≤ ∑ y ∈ U, cap x y := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hcap_nonneg x y
      have h3' : (∑ c ∈ small, ∑ x ∈ fib c, ∑ y ∈ U, cap x y) ≤ ∑ y ∈ U, ∑ x, cap y x := by
        rw [← Finset.sum_biUnion (hfib_disj.subset (filter_subset _ _))]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun y _ => ?_
        calc ∑ x ∈ small.biUnion fib, cap x y
            = ∑ x ∈ small.biUnion fib, cap y x := Finset.sum_congr rfl fun x _ => hcap_symm x y
          _ ≤ ∑ x, cap y x := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hcap_nonneg y x
      have h4' : ∑ y ∈ U, ∑ x, cap y x ≤ (#U : ℝ) := by
        calc ∑ y ∈ U, ∑ x, cap y x ≤ ∑ _y ∈ U, (1 : ℝ) := Finset.sum_le_sum fun y _ => hrow_le_one y
          _ = (#U : ℝ) := by simp
      exact h1'.trans ((Finset.sum_le_sum h2').trans (h3'.trans h4'))
    -- Convert (#small : ℝ) * α ≤ #U to #small ≤ (n m - 4) * #U
    have hsmall_le : #small ≤ (n m - 4) * #U := by
      have hdiv : (#small : ℝ) ≤ ((n m : ℝ) - 4) * (#U : ℝ) := by
        have h1' : (#small : ℝ) ≤ (#U : ℝ) / α := (le_div_iff₀ hα_pos).2 hbound
        have h2' : 1 / α = 1 + (m : ℝ) / (s : ℝ) := by unfold α; field_simp
        have h3' : (m : ℝ) / (s : ℝ) ≤ (n m : ℝ) - 5 := by
          have h4' : (m : ℝ) ≤ (s : ℝ) * ((n m : ℝ) - 5) :=
            (div_le_iff₀ (by linarith : (0 : ℝ) < (n m : ℝ) - 5)).1 hs_ge_div
          exact (div_le_iff₀ hs_pos').2 (by linarith)
        calc (#small : ℝ) ≤ (#U : ℝ) * (1 / α) := by rwa [mul_one_div]
          _ = (#U : ℝ) * (1 + (m : ℝ) / (s : ℝ)) := by rw [h2']
          _ ≤ (#U : ℝ) * ((n m : ℝ) - 4) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = ((n m : ℝ) - 4) * (#U : ℝ) := by ring
      have hcast : ((n m - 4 : ℕ) : ℝ) = (n m : ℝ) - 4 := Nat.cast_sub (by omega)
      rw [← hcast] at hdiv
      exact_mod_cast hdiv
    have hsub4 : n m - 4 = n m - 2 - 2 := by omega
    rw [← hsub4]
    convert hsmall_card.trans (Nat.add_le_add_right hsmall_le 1)
  obtain ⟨T', hT'P, hT'conn, hT'deg⟩ := hwin
  exact ⟨T', hT'P.trans hPG, hT'conn, hT'deg, hm8_le_card⟩

end ProductCycles
