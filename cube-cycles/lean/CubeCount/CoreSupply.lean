import CubeCount.Subsets
import CubeCount.Numbers
import CubeCount.HalfDensity

/-! # Supply of matchings above density one half

`supplies_core`: the mean number of rematchings of a random set of density `c / p` bounds the number of
rematchings for almost all `k`-sets, `k = c₁ 2 ^ p / p`, `c₁ < c`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix Filter Topology

/-- The density. -/
noncomputable def cc : ℝ := 9 / 5 / (1 - Real.exp (-(9 / 5))) / 2

theorem cc_bounds : 1 < cc ∧ cc < 1.1 := by
  obtain ⟨E1, E2⟩ := exp_neg_bounds
  have s0 : 0 < 1 - Real.exp (-(9 / 5)) := by linarith
  rw [cc]
  norm_num at E1 E2
  constructor
  · rw [lt_div_iff₀ two_pos, lt_div_iff₀ s0]; linarith
  · rw [div_lt_iff₀ two_pos, div_lt_iff₀ s0]; linarith

/-- The mean number of rematchings at this density. -/
theorem core_value : ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℕ in atTop,
    ∀ σ ∈ covers₂ (cube p), (oppA σ : ℝ) ≤ η * (p * 2 ^ p) →
      Ex (cc / p) (fun M => Real.log (Theta (arc (cube p) odd σ) M).card) ≤
        cc * (2 ^ p / p) * 0.15338845 := by
  obtain ⟨v1, v2⟩ := Vp_le
  have hμ2 : (9 / 5 : ℝ) < Real.exp (9 / 5) - 1 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := 9 / 5) (by norm_num) 4
    norm_num [sum_range_succ, Nat.factorial] at h1
    linarith
  obtain ⟨h, hV⟩ := Vb_lim (y₀ := 11 / 45) (ε := 0.00000002) (by norm_num) hμ2 (by norm_num)
    (by norm_num) v2 (by norm_num)
  have c0 : 0 < cc := by linarith [cc_bounds.1]
  obtain ⟨η, η0, hc⟩ := core_mean (c := cc) (y₀ := 11 / 45) (ε := 0.00000002) h c0 (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨η, η0, ?_⟩
  filter_upwards [hV, hc, eventually_ge_atTop 1] with p h1 h2 hp σ hσ hopp
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine (h2 h1.1 σ hσ hopp).trans ?_
  have h3 : Vb (2 * p - 1) (pip cc h p) (11 / 45) < Vp (9 / 5) (11 / 45) + 0.00000002 := h1.2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  norm_num at h3 v1 ⊢
  linarith

theorem Theta_mono {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [∀ v w, Decidable (A v w)] {I M : Finset V} (h : I ⊆ M) : Theta A I ⊆ Theta A M := fun _ hθ =>
  mem_Theta.mpr fun v hv => ⟨h (mem_Theta.mp hθ v hv).1, (mem_Theta.mp hθ v hv).2⟩

/-- The points of a random set without conflicts. -/
def Vfree {V : Type*} [DecidableEq V] (T : Finset V) (σ : Perm V) (M : Finset V) : Finset V :=
  M.filter fun v => v ∉ T ∧ σ v ∉ M ∧ σ⁻¹ v ∉ M

theorem free_sub {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (σ : Perm V) (M : Finset V)
    {k : ℕ} {I : Finset V} (hI : I ∈ powersetCard k (Vfree T σ M)) : I ∈ VS T (conf σ) k := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hI
  refine mem_VS.mpr ⟨h2, fun v hv => (mem_filter.mp (h1 hv)).2.1, fun v hv w hw hne hc => ?_⟩
  obtain ⟨_, _, h3, h4⟩ := mem_filter.mp (h1 hv)
  have hwM := (mem_filter.mp (h1 hw)).1
  simp only [conf, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact hne rfl
  · exact h3 hwM
  · exact h4 hwM

/-- Few points have conflicts. -/
theorem conflicts_mean {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) {σ : Perm V}
    (hg : ∀ v, σ v ≠ v) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Ex ρ (fun M => ((M.card : ℝ) - (Vfree T σ M).card)) ≤
      T.card * ρ + 2 * Fintype.card V * ρ ^ 2 := by
  have e1 : ∀ M : Finset V, (M.card : ℝ) - (Vfree T σ M).card ≤
      (∑ v ∈ T, if v ∈ M then (1 : ℝ) else 0) +
        ((∑ v : V, if ({v, σ v} : Finset V) ⊆ M then (1 : ℝ) else 0) +
          ∑ v : V, if ({v, σ⁻¹ v} : Finset V) ⊆ M then (1 : ℝ) else 0) := by
    intro M
    have h2 : (M.card : ℝ) = ∑ v : V, if v ∈ M then (1 : ℝ) else 0 := by simp
    have h3 : ((Vfree T σ M).card : ℝ) = ∑ v : V, if v ∈ M ∧ v ∉ T ∧ σ v ∉ M ∧ σ⁻¹ v ∉ M then
        (1 : ℝ) else 0 := by
      rw [Vfree, card_filter, Nat.cast_sum, ← sum_ite_mem_eq M]
      refine sum_congr rfl fun v _ => ?_
      by_cases a : v ∈ M <;> simp [a]
    have h4 : (∑ v ∈ T, if v ∈ M then (1 : ℝ) else 0) = ∑ v : V, if v ∈ T ∧ v ∈ M then (1 : ℝ) else 0 := by
      rw [← sum_ite_mem_eq T]
      refine sum_congr rfl fun v _ => ?_
      by_cases a : v ∈ T <;> simp [a]
    rw [h2, h3, h4, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases a : v ∈ M <;> by_cases b : v ∈ T <;> by_cases c : σ v ∈ M <;> by_cases d : σ⁻¹ v ∈ M <;>
      simp only [insert_subset_iff, singleton_subset_iff, a, b, c, d, not_true, not_false_eq_true,
        and_true, and_false, and_self, ite_true, ite_false] <;> norm_num
  refine (Ex_mono h0 h1 e1).trans ?_
  rw [Ex_add, Ex_add, Ex_sum, Ex_sum, Ex_sum]
  have a1 : ∑ v ∈ T, Ex ρ (fun M : Finset V => if v ∈ M then (1 : ℝ) else 0) = T.card * ρ := by
    rw [sum_congr rfl fun v _ => Ex_mem ρ v, sum_const, nsmul_eq_mul]
  have a2 : ∀ τ : Perm V, (∀ v, τ v ≠ v) →
      ∑ v : V, Ex ρ (fun M : Finset V => if ({v, τ v} : Finset V) ⊆ M then (1 : ℝ) else 0) =
        Fintype.card V * ρ ^ 2 := by
    intro τ hτ
    rw [sum_congr rfl fun v _ => by rw [Ex_set, card_pair (hτ v).symm], sum_const, card_univ,
      nsmul_eq_mul]
  rw [a1, a2 σ hg, a2 σ⁻¹ fun v h => hg v (by
    have := congrArg σ h
    rw [ap_inv] at this; exact this.symm)]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Supply.** -/
theorem supplies_core {c₁ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < cc) : Supplies c₁ (cc * 0.1533885 / c₁) := by
  classical
  intro ε hε
  obtain ⟨cc1, cc2⟩ := cc_bounds
  have cc0 : 0 < cc := by linarith
  obtain ⟨η₀, hη₀, core⟩ := core_value
  set η := min η₀ 1 with hη
  have η0 : 0 < η := lt_min hη₀ one_pos
  have η1 : η ≤ 1 := min_le_right _ _
  refine ⟨η, η0, ?_⟩
  -- the parameters
  set g := (cc - c₁) / 2 with hg'
  have g0 : 0 < g := by rw [hg']; linarith
  set x := min (1 / 2) (ε / (16 * c₁)) with hx
  have x0 : 0 < x := lt_min (by norm_num) (by positivity)
  have x1 : x ≤ 1 / 2 := min_le_left _ _
  have x2 : x * c₁ ≤ ε / 16 := by
    calc x * c₁ ≤ ε / (16 * c₁) * c₁ := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set δ := x * g with hδ
  have δ0 : 0 < δ := by positivity
  -- a good set has probability at least `10 ^ (-7)`
  have big := fun C : ℝ => (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  filter_upwards [core, eventually_ge_atTop 4, big (2 * cc), big (64 * cc / δ * 10 ^ 8),
    big (cc / g ^ 2 * 10 ^ 8), big (8 * c₁ ^ 2 / ε), big (10 ^ 9 / ε)]
    with p hcore hp4 b1 b2 b3 b4 b5 σ hσ hopp S hS
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hnp : (p : ℝ) ^ 2 ≤ 2 ^ p := by exact_mod_cast sq_le_two_pow hp4
  have adj : ∀ v, (cube p).Adj v (σ v) := fun v => (mem_covers₂.mp hσ v).1
  have hg : Good σ := fun v => (mem_covers₂.mp hσ v).2
  have hpar : ∀ u v, (cube p).Adj u v → odd v = !odd u := fun u v h => by
    obtain ⟨i, rfl⟩ := cube_adj.mp h; exact odd_flip i u
  set n : ℝ := (2 : ℝ) ^ p with hn
  have hn0 : 0 < n := by positivity
  set K : ℝ := n / p with hK
  have hK0 : 0 < K := by positivity
  have hnK : n = K * p := by rw [hK]; field_simp
  have hKp : (p : ℝ) ≤ K := by rw [hK, le_div_iff₀ hp0]; linarith
  set ρ := cc / p with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hp0]; linarith
  have cV : (Fintype.card (Fin p → Bool) : ℝ) = n := by rw [card_cube]; push_cast; rfl
  have nρ : n * ρ = cc * K := by rw [hρ, hK]; ring
  set k := ⌊c₁ * K⌋₊ with hk
  have kK : (k : ℝ) ≤ c₁ * K := Nat.floor_le (by positivity)
  set T : Finset (Fin p → Bool) :=
    univ.filter fun v => v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S ∨ σ (σ v) ∈ S with hT
  have cT : T.card ≤ 4 * S.card := by
    have : T ⊆ S ∪ ((S.image fun v => σ⁻¹ v) ∪ (S.image σ ∪ S.image fun v => σ⁻¹ (σ⁻¹ v))) := by
      intro v hv
      simp only [mem_union, mem_image]
      rcases (mem_filter.mp hv).2 with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨_, h1, inv_ap σ v⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h1, ap_inv σ v⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, h1, by rw [inv_ap, inv_ap]⟩))
    have h1 := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
    have h2 := card_image_le (s := S) (f := fun v => σ⁻¹ v)
    have h3 := card_image_le (s := S) (f := σ)
    have h4 := card_image_le (s := S) (f := fun v => σ⁻¹ (σ⁻¹ v))
    omega
  have cT' : (T.card : ℝ) ≤ 4 * K := by
    have h1 : (T.card : ℝ) ≤ 4 * S.card := by exact_mod_cast cT
    have h2 : (S.card : ℝ) ≤ 1 * K := hS.trans (by gcongr)
    linarith
  -- the good sets
  set b := cc * 0.1533885 * K with hb
  have b0 : 0 < b := by positivity
  let B₁ : Finset (Fin p → Bool) → Prop := fun M => b ≤ Real.log (Theta (arc (cube p) odd σ) M).card
  let B₂ : Finset (Fin p → Bool) → Prop := fun M => (g * K) ^ 2 ≤ ((M.card : ℝ) - cc * K) ^ 2
  let B₃ : Finset (Fin p → Bool) → Prop := fun M => δ * K ≤ (M.card : ℝ) - (Vfree T σ M).card
  have P1 : Ex ρ (fun M => if B₁ M then 1 else 0) ≤ 0.15338845 / 0.1533885 := by
    refine (Ex_markov ρ0.le ρ1 b0 (f := fun M => Real.log (Theta (arc (cube p) odd σ) M).card)
      (fun M => Real.log_natCast_nonneg _) B₁ fun M h => h).trans ?_
    rw [div_le_div_iff₀ b0 (by norm_num)]
    have h1 := hcore σ hσ (hopp.trans (by gcongr; exact min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 0.1533885)
    refine h2.trans (le_of_eq ?_)
    rw [hb]; ring
  have P2 : Ex ρ (fun M => if B₂ M then 1 else 0) ≤ 1 / 10 ^ 8 := by
    refine (Ex_markov ρ0.le ρ1 (by positivity : 0 < (g * K) ^ 2)
      (f := fun M => ((M.card : ℝ) - cc * K) ^ 2) (fun M => sq_nonneg _) B₂ fun M h => h).trans ?_
    have h1 := card_var (V := Fin p → Bool) ρ
    rw [cV, nρ] at h1
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : cc * 10 ^ 8 ≤ g ^ 2 * K := by
      have h3 : cc / g ^ 2 * 10 ^ 8 ≤ K := b3.trans hKp
      calc cc * 10 ^ 8 = g ^ 2 * (cc / g ^ 2 * 10 ^ 8) := by field_simp
        _ ≤ _ := by gcongr
    have h4 := mul_le_mul_of_nonneg_right h2 hK0.le
    calc cc * K = (cc * 10 ^ 8 * K) / 10 ^ 8 := by ring
      _ ≤ (g ^ 2 * K * K) / 10 ^ 8 := by gcongr
      _ = _ := by ring
  have P3 : Ex ρ (fun M => if B₃ M then 1 else 0) ≤ 1 / 10 ^ 8 := by
    refine (Ex_markov ρ0.le ρ1 (by positivity : 0 < δ * K)
      (f := fun M => (M.card : ℝ) - (Vfree T σ M).card) (fun M => sub_nonneg.mpr
        (by exact_mod_cast card_filter_le _ _)) B₃ fun M h => h).trans ?_
    have h1 := conflicts_mean T (σ := σ) hg.ne ρ0.le ρ1
    rw [cV] at h1
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : 2 * n * ρ ^ 2 = 2 * cc * (cc / p) * K := by
      rw [show 2 * n * ρ ^ 2 = 2 * ρ * (n * ρ) by ring, nρ, hρ]; ring
    rw [h2]
    have h3 : (T.card : ℝ) * ρ ≤ 4 * K * (cc / p) := by rw [hρ]; gcongr
    have h4 : 4 * K * (cc / p) + 2 * cc * (cc / p) * K ≤ 64 * (cc / p) * K := by
      have : 0 ≤ cc / p * K := by positivity
      nlinarith
    have h5 : 64 * (cc / p) ≤ δ / 10 ^ 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ δ0] at b2
      rw [mul_div_assoc', div_le_div_iff₀ hp0 (by positivity)]
      linarith
    calc _ ≤ 64 * (cc / p) * K := by linarith
      _ ≤ δ / 10 ^ 8 * K := by gcongr
      _ = _ := by ring
  let Go : Finset (Fin p → Bool) → Prop := fun M => ¬B₁ M ∧ ¬B₂ M ∧ ¬B₃ M
  have PG : 1 / 10 ^ 7 ≤ Ex ρ (fun M => if Go M then 1 else 0) := by
    have h1 : Ex ρ (fun _ : Finset (Fin p → Bool) => (1 : ℝ)) ≤ Ex ρ (fun M => (if Go M then 1 else 0) +
        ((if B₁ M then 1 else 0) + ((if B₂ M then 1 else 0) + if B₃ M then 1 else 0))) := by
      refine Ex_mono ρ0.le ρ1 fun M => ?_
      by_cases h1 : B₁ M <;> by_cases h2 : B₂ M <;> by_cases h3 : B₃ M <;> simp [Go, h1, h2, h3]
    rw [Ex_const, Ex_add, Ex_add, Ex_add] at h1
    norm_num at P1 P2 P3 ⊢
    linarith
  -- the family
  set R := Real.exp b with hR
  set 𝒱 := (VS T (conf σ) k).filter fun I => ((Theta (arc (cube p) odd σ) I).card : ℝ) ≤ R with h𝒱
  have cnt := subset_count ρ0.le ρ1 (q := (1 - x) ^ k) k 𝒱
    (fun I hI => (mem_VS.mp (mem_filter.mp hI).1).1) Go (fun M hM => by
      obtain ⟨h1, h2, h3⟩ := hM
      have h1 : Real.log (Theta (arc (cube p) odd σ) M).card < b := not_le.mp h1
      have h2 : ((M.card : ℝ) - cc * K) ^ 2 < (g * K) ^ 2 := not_le.mp h2
      have h3 : (M.card : ℝ) - (Vfree T σ M).card < δ * K := not_le.mp h3
      have h4 := (abs_lt_of_sq_lt_sq h2 (by positivity))
      have h5 := (abs_lt.mp h4).1
      have cM : g * K + k ≤ M.card := by
        have : cc = c₁ + 2 * g := by rw [hg']; ring
        rw [this] at h5
        nlinarith
      have h6 : (M.card : ℝ) - (Vfree T σ M).card ≤ x * ((M.card : ℝ) - k) := by
        calc _ ≤ δ * K := h3.le
          _ = x * (g * K) := by rw [hδ]; ring
          _ ≤ _ := by gcongr; linarith
      have cM0 : 0 < g * K := by positivity
      have hkV : k ≤ (Vfree T σ M).card := by
        have : (k : ℝ) ≤ (Vfree T σ M).card := by
          have : x * ((M.card : ℝ) - k) ≤ 1 * ((M.card : ℝ) - k) := by gcongr <;> linarith
          linarith
        exact_mod_cast this
      have hVM : (Vfree T σ M).card ≤ M.card := card_filter_le _ _
      refine ⟨hkV.trans hVM, ?_⟩
      refine (choose_ratio x0.le (by linarith) hVM hkV h6).trans ?_
      rw [← card_powersetCard]
      refine Nat.cast_le.mpr (card_le_card fun I hI => ?_)
      have hIM : I ⊆ M := (mem_powersetCard.mp hI).1.trans (filter_subset _ _)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨free_sub T σ M hI, ?_⟩, hIM⟩
      have c0 : (0 : ℝ) < (Theta (arc (cube p) odd σ) M).card := by
        exact_mod_cast card_pos.mpr ⟨1, mem_Theta.mpr fun v hv => absurd rfl hv⟩
      calc ((Theta (arc (cube p) odd σ) I).card : ℝ) ≤ (Theta (arc (cube p) odd σ) M).card := by
            exact_mod_cast card_le_card (Theta_mono hIM)
        _ = Real.exp (Real.log (Theta (arc (cube p) odd σ) M).card) := (Real.exp_log c0).symm
        _ ≤ R := Real.exp_le_exp.mpr h1.le)
  have mem : ∀ M ∈ 𝒱.image (eset σ), ∃ I ∈ VS T (conf σ) k,
      ((Theta (arc (cube p) odd σ) I).card : ℝ) ≤ R ∧ eset σ I = M := by
    intro M hM
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hM
    exact ⟨I, (mem_filter.mp hI).1, (mem_filter.mp hI).2, rfl⟩
  refine ⟨𝒱.image (eset σ), ?_, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨I, hI, _, rfl⟩ := mem M hM
    exact eset_mem_mat adj hg hI
  · intro M hM e he v hv
    obtain ⟨I, hI, _, rfl⟩ := mem M hM
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have h7 := (mem_VS.mp hI).2.1 w hw
    simp only [hT, mem_filter, mem_univ, true_and, not_or] at h7
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · tauto
    · rw [inv_ap]; tauto
  · intro M hM
    obtain ⟨I, hI, h7, rfl⟩ := mem M hM
    refine (Nat.cast_le.mpr (rematch_le hpar adj hI)).trans (h7.trans (Real.exp_le_exp.mpr ?_))
    have : (c₁ * (cc * 0.1533885 / c₁) + ε) * (2 ^ p / p) = b + ε * K := by
      rw [hb, hK, ← hn]; field_simp
    rw [this]
    have := mul_pos hε hK0
    linarith
  · have h7 : (𝒱.image (eset σ)).card = 𝒱.card :=
      card_image_of_injective _ (Finset.image_injective hg.edge_inj)
    rw [h7]
    have kf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    -- the three factors
    have f1 : Real.exp (-(ε / 8 * K)) ≤ (1 - x) ^ k := by
      have h1 : Real.exp (-(2 * x)) ≤ 1 - x := by
        have h3 := Real.add_one_le_exp (2 * x)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ h3
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      calc Real.exp (-(ε / 8 * K)) ≤ Real.exp (k * -(2 * x)) := by
            rw [Real.exp_le_exp]
            have : (k : ℝ) * (2 * x) ≤ c₁ * K * (2 * x) := by gcongr
            have h2 := mul_le_mul_of_nonneg_right x2 hK0.le
            linarith
        _ = Real.exp (-(2 * x)) ^ k := Real.exp_natCast_mul _ _
        _ ≤ _ := by gcongr
    have f2 : Real.exp (-(ε / 4 * K)) * n ^ k / k.factorial ≤
        ((Fintype.card (Fin p → Bool)).choose k : ℝ) := by
      rw [card_cube, div_le_iff₀ kf]
      have h1 := Nat.pow_sub_le_descFactorial (2 ^ p) k
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
      have h2 : k ≤ 2 ^ p := by
        have : (k : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
          push_cast
          rw [← hn, hnK, mul_comm K]
          refine kK.trans ?_
          gcongr; linarith
        exact_mod_cast this
      have h3 : (n - k) ^ k ≤ ((2 ^ p + 1 - k : ℕ) : ℝ) ^ k := by
        have h4 : (k : ℝ) ≤ n := by
          have : ((k : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at this; exact this
        refine pow_le_pow_left₀ (by linarith) ?_ k
        rw [Nat.cast_sub (by omega)]
        push_cast
        rw [← hn]; linarith
      have h4 : Real.exp (-(ε / 4 * K)) * n ^ k ≤ (n - k) ^ k := by
        have h5 : (k : ℝ) / n ≤ c₁ / p := by
          rw [div_le_div_iff₀ hn0 hp0]
          calc (k : ℝ) * p ≤ c₁ * K * p := by gcongr
            _ = c₁ * n := by rw [hnK]; ring
        have h6 : c₁ / p ≤ 1 / 2 := by rw [div_le_iff₀ hp0]; linarith
        have h7 : Real.exp (-(2 * (c₁ / p))) ≤ 1 - c₁ / p := by
          have y0 : 0 < c₁ / p := by positivity
          have h3 := Real.add_one_le_exp (2 * (c₁ / p))
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
          refine le_trans ?_ h3
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        have h8 : Real.exp (-(ε / 4 * K)) ≤ (1 - c₁ / p) ^ k := by
          calc Real.exp (-(ε / 4 * K)) ≤ Real.exp (k * -(2 * (c₁ / p))) := by
                rw [Real.exp_le_exp]
                have h9 : (k : ℝ) * (2 * (c₁ / p)) ≤ c₁ * K * (2 * (c₁ / p)) := by gcongr
                have h10 : c₁ * (2 * (c₁ / p)) ≤ ε / 4 := by
                  rw [div_le_iff₀ hε] at b4
                  rw [show c₁ * (2 * (c₁ / p)) = 2 * c₁ ^ 2 / p by ring, div_le_iff₀ hp0]
                  linarith
                have h11 := mul_le_mul_of_nonneg_right h10 hK0.le
                linarith
            _ = Real.exp (-(2 * (c₁ / p))) ^ k := Real.exp_natCast_mul _ _
            _ ≤ _ := by gcongr
        calc _ ≤ (1 - c₁ / p) ^ k * n ^ k := by gcongr
          _ = ((1 - c₁ / p) * n) ^ k := (mul_pow _ _ _).symm
          _ ≤ (n - k) ^ k := by
              refine pow_le_pow_left₀ (mul_nonneg (by linarith) hn0.le) ?_ k
              rw [div_le_iff₀ hn0] at h5
              linarith
      refine h4.trans (h3.trans ?_)
      rw [mul_comm]
      exact_mod_cast h1
    have f3 : Real.exp (-(ε / 2 * K)) ≤ 1 / 10 ^ 7 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h1 := Real.add_one_le_exp (ε / 2 * K)
      have h2 : 10 ^ 9 ≤ ε * K := by
        rw [div_le_iff₀ hε] at b5
        calc (10 : ℝ) ^ 9 ≤ p * ε := b5
          _ ≤ K * ε := by gcongr
          _ = _ := mul_comm _ _
      norm_num at h2 ⊢
      linarith
    calc Real.exp (-(ε * (2 ^ p / p))) * (2 ^ p) ^ k / k.factorial =
          Real.exp (-(ε / 8 * K)) * Real.exp (-(ε / 2 * K)) *
            (Real.exp (-(ε / 4 * K)) * n ^ k / k.factorial) * Real.exp (-(ε / 8 * K)) := by
          have : Real.exp (-(ε * (2 ^ p / p))) = Real.exp (-(ε / 8 * K)) * Real.exp (-(ε / 2 * K)) *
              Real.exp (-(ε / 4 * K)) * Real.exp (-(ε / 8 * K)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hn, ← hK]; congr 1; ring
          rw [this, ← hn]; ring
      _ ≤ (1 - x) ^ k * Ex ρ (fun M => if Go M then 1 else 0) *
            ((Fintype.card (Fin p → Bool)).choose k : ℝ) * 1 := by
          have e1 : Real.exp (-(ε / 8 * K)) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have : 0 < ε / 8 * K := by positivity
            linarith)
          have e2 := f3.trans PG
          have e3 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
          gcongr
      _ ≤ 𝒱.card := by rw [mul_one]; exact cnt

end CubeCount
