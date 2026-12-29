import CubeCount.Ports

/-! # The local law of a random subset of a regular digraph

`Ex ρ f` is the mean of `f M` if every vertex belongs to `M` with probability `ρ`, independently.
`law_le`: the law of the subtree `U` of the walks in `M` differs from the law `w` in the tree by at
most twice the mean number of coincidences. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-! ## Random subsets -/

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mean over random subsets. -/
noncomputable def Ex (ρ : ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ M : Finset V, ρ ^ M.card * (1 - ρ) ^ (Fintype.card V - M.card) * f M

theorem Ex_add (ρ : ℝ) (f g : Finset V → ℝ) : Ex ρ (fun M => f M + g M) = Ex ρ f + Ex ρ g := by
  simp only [Ex, mul_add, sum_add_distrib]

theorem Ex_sub (ρ : ℝ) (f g : Finset V → ℝ) : Ex ρ (fun M => f M - g M) = Ex ρ f - Ex ρ g := by
  simp only [Ex, mul_sub, sum_sub_distrib]

theorem Ex_mul (ρ a : ℝ) (f : Finset V → ℝ) : Ex ρ (fun M => a * f M) = a * Ex ρ f := by
  simp only [Ex, mul_sum]
  exact sum_congr rfl fun M _ => by ring

theorem Ex_sum {ι : Type*} (ρ : ℝ) (s : Finset ι) (f : ι → Finset V → ℝ) :
    Ex ρ (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, Ex ρ (f i) := by
  simp only [Ex, mul_sum]
  exact sum_comm

theorem Ex_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f g : Finset V → ℝ} (h : ∀ M, f M ≤ g M) :
    Ex ρ f ≤ Ex ρ g :=
  sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (h M)
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))

theorem Ex_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f : Finset V → ℝ} (h : ∀ M, 0 ≤ f M) :
    0 ≤ Ex ρ f :=
  sum_nonneg fun M _ => mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)) (h M)

theorem Ex_abs {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : Finset V → ℝ) :
    |Ex ρ f| ≤ Ex ρ fun M => |f M| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun M _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))]

/-- Products over the vertices. -/
theorem Ex_prod (ρ : ℝ) (f g : V → ℝ) :
    Ex ρ (fun M => (∏ v ∈ M, f v) * ∏ v ∈ Mᶜ, g v) = ∏ v, (ρ * f v + (1 - ρ) * g v) := by
  rw [prod_add, powerset_univ, Ex]
  refine sum_congr rfl fun M _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, ← compl_eq_univ_sdiff, card_compl]
  ring

theorem Ex_const (ρ a : ℝ) : Ex ρ (fun _ : Finset V => a) = a := by
  have h := Ex_prod (V := V) ρ (fun _ => 1) (fun _ => 1)
  simp only [prod_const_one, mul_one, add_sub_cancel] at h
  have h2 := Ex_mul (V := V) ρ a fun _ => 1
  simp only [mul_one] at h2
  rw [h2, h, mul_one]

/-- The probability that `P` is present and `A` is absent. -/
theorem Ex_cyl (ρ : ℝ) {P A : Finset V} (h : Disjoint P A) :
    Ex ρ (fun M => if P ⊆ M ∧ Disjoint A M then 1 else 0) = ρ ^ P.card * (1 - ρ) ^ A.card := by
  have h1 : ∀ M : Finset V, (if P ⊆ M ∧ Disjoint A M then (1 : ℝ) else 0) =
      (∏ v ∈ M, if v ∈ A then (0 : ℝ) else 1) * ∏ v ∈ Mᶜ, if v ∈ P then (0 : ℝ) else 1 := by
    intro M
    by_cases h2 : Disjoint A M
    · rw [prod_eq_one fun v hv => ite_eq_right fun hA => Finset.disjoint_left.mp h2 hA hv, one_mul]
      by_cases h3 : P ⊆ M
      · rw [ite_eq_left ⟨h3, h2⟩, prod_eq_one fun v hv => ite_eq_right fun hP =>
          (mem_compl.mp hv) (h3 hP)]
      · rw [ite_eq_right fun h => h3 h.1]
        obtain ⟨v, hv, hvM⟩ := not_subset.mp h3
        rw [Finset.prod_eq_zero (i := v) (mem_compl.mpr hvM) (by simp [hv])]
    · rw [ite_eq_right fun h => h2 h.2]
      obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.mp h2
      rw [Finset.prod_eq_zero (i := v) hvM (by simp [hv]), zero_mul]
  rw [show (fun M => if P ⊆ M ∧ Disjoint A M then (1 : ℝ) else 0) = _ from funext h1, Ex_prod]
  have h2 : ∀ v, (ρ * (if v ∈ A then (0 : ℝ) else 1) + (1 - ρ) * if v ∈ P then (0 : ℝ) else 1) =
      (if v ∈ P then ρ else 1) * if v ∈ A then 1 - ρ else 1 := by
    intro v
    by_cases hP : v ∈ P
    · have hA : v ∉ A := Finset.disjoint_left.mp h hP
      simp [hP, hA]
    · by_cases hA : v ∈ A <;> simp [hP, hA]
  rw [prod_congr rfl fun v _ => h2 v, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter,
    univ_inter, prod_const, prod_const]

end

/-! ## Unfolding -/

section
variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- A state: how the vertex was reached, the vertex (for `two` a pair of vertices) and the stub by
which it was reached. -/
abbrev St (V : Type*) (d : ℕ) := Kind × V × V × Fin (d + 1)

/-- One step of a walk without backtracking. -/
def nx (σ : Perm (V × Fin (d + 1))) : St V d → Port d → St V d
  | (.one, v, _, _), _ => (.root, v, v, 0)
  | (.two, v, _, _), .inl _ => (.root, v, v, 0)
  | (.two, _, v, _), .inr _ => (.root, v, v, 0)
  | (.root, v, _, _), .inl i => (.inn, (σ (v, i)).1, (σ (v, i)).1, (σ (v, i)).2)
  | (.root, v, _, _), .inr i => (.out, (σ⁻¹ (v, i)).1, (σ⁻¹ (v, i)).1, (σ⁻¹ (v, i)).2)
  | (.inn, v, _, _), .inl i => (.inn, (σ (v, i)).1, (σ (v, i)).1, (σ (v, i)).2)
  | (.inn, v, _, j), .inr i => (.out, (σ⁻¹ (v, swap (Fin.last d) j i)).1,
      (σ⁻¹ (v, swap (Fin.last d) j i)).1, (σ⁻¹ (v, swap (Fin.last d) j i)).2)
  | (.out, v, _, j), .inl i => (.inn, (σ (v, swap (Fin.last d) j i)).1,
      (σ (v, swap (Fin.last d) j i)).1, (σ (v, swap (Fin.last d) j i)).2)
  | (.out, v, _, _), .inr i => (.out, (σ⁻¹ (v, i)).1, (σ⁻¹ (v, i)).1, (σ⁻¹ (v, i)).2)

omit [DecidableEq V] in
theorem nx_kind (σ : Perm (V × Fin (d + 1))) (x : St V d) (c : Port d) :
    (nx σ x c).1 = kd x.1 c := by
  obtain ⟨k, v, v', j⟩ := x
  cases k <;> cases c <;> rfl

/-- The vertex of a state. -/
def vx (x : St V d) : V := x.2.1

/-- The subtree of the walks that stay in `M`. -/
def U (σ : Perm (V × Fin (d + 1))) (M : Finset V) : ∀ r : ℕ, St V d → T d r
  | 0, _ => ()
  | r + 1, x => fun c => if ¬dummy x.1 c ∧ vx (nx σ x c) ∈ M then some (U σ M r (nx σ x c)) else none

/-- The vertex at a position. -/
def endv (σ : Perm (V × Fin (d + 1))) (x : St V d) (l : List (Port d)) : V :=
  vx (l.foldl (nx σ) x)

theorem U_eq_iff (σ : Perm (V × Fin (d + 1))) (M : Finset V) : ∀ (r : ℕ) (x : St V d) (s : T d r),
    U σ M r x = s ↔ valid r x.1 s ∧ (∀ l ∈ pos r s, endv σ x l ∈ M) ∧
      ∀ l ∈ abs' r x.1 s, endv σ x l ∉ M
  | 0, _, _ => by simp [valid, pos, abs']; rfl
  | r + 1, x, s => by
    have ih := fun c => U_eq_iff σ M r (nx σ x c)
    have h1 : U σ M (r + 1) x = s ↔ ∀ c, (if ¬dummy x.1 c ∧ vx (nx σ x c) ∈ M then
        some (U σ M r (nx σ x c)) else none) = s c := funext_iff
    rw [h1]
    constructor
    · intro h
      refine ⟨fun c => ?_, fun l hl => ?_, fun l hl => ?_⟩
      · split
        · trivial
        · rename_i s' hs
          have h2 := h c
          rw [hs] at h2
          split_ifs at h2 with h3
          have h4 := ((ih c s').mp (Option.some.inj h2)).1
          rw [nx_kind] at h4
          exact ⟨h3.1, h4⟩
      · cases l with
        | nil => exact absurd hl (nil_notMem_pos _ _)
        | cons c l =>
          obtain ⟨s', hs, hl⟩ := mem_pos_cons.mp hl
          have h2 := h c
          rw [hs] at h2
          split_ifs at h2 with h3
          rcases hl with rfl | hl
          · exact h3.2
          · exact ((ih c s').mp (Option.some.inj h2)).2.1 l hl
      · cases l with
        | nil => exact absurd hl (nil_notMem_abs _ _ _)
        | cons c l =>
          have h2 := h c
          rcases mem_abs_cons.mp hl with ⟨hs, hd, rfl⟩ | ⟨s', hs, hl⟩
          · rw [hs] at h2
            split_ifs at h2 with h3
            exact fun h4 => h3 ⟨hd, h4⟩
          · rw [hs] at h2
            split_ifs at h2 with h3
            have h4 := ((ih c s').mp (Option.some.inj h2)).2.2
            rw [nx_kind] at h4
            exact h4 l hl
    · rintro ⟨h2, h3, h4⟩ c
      cases hs : s c with
      | none =>
        refine ite_eq_right fun h5 => ?_
        exact h4 [c] (mem_abs_cons.mpr (Or.inl ⟨hs, h5.1, rfl⟩)) h5.2
      | some s' =>
        have h5 := h2 c
        rw [hs] at h5
        have h6 := h3 [c] (mem_pos_cons.mpr ⟨s', hs, Or.inl rfl⟩)
        rw [ite_eq_left ⟨h5.1, h6⟩]
        congr 1
        refine (ih c s').mpr ⟨?_, fun l hl => ?_, fun l hl => ?_⟩
        · rw [nx_kind]; exact h5.2
        · exact h3 (c :: l) (mem_pos_cons.mpr ⟨s', hs, Or.inr hl⟩)
        · rw [nx_kind] at hl
          exact h4 (c :: l) (mem_abs_cons.mpr (Or.inr ⟨s', hs, hl⟩))

variable [Fintype V]

/-- The number of coincidences in an unfolding: twice the present ones and `ρ` times the absent
ones. -/
noncomputable def coin (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) (x : St V d) (M : Finset V) : ℝ :=
  if Set.InjOn (endv σ x) (pos r (U σ M r x)) then
    ρ * ((abs' r x.1 (U σ M r x)).card - ((abs' r x.1 (U σ M r x)).image (endv σ x)).card)
  else 1

theorem coin_nonneg {σ : Perm (V × Fin (d + 1))} {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) (x : St V d)
    (M : Finset V) : 0 ≤ coin σ ρ r x M := by
  rw [coin]
  split_ifs
  · refine mul_nonneg h0 (sub_nonneg.mpr ?_)
    exact_mod_cast card_image_le
  · exact zero_le_one

/-- The probability of a subtree. -/
theorem prob_U (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) (x : St V d) (s : T d r)
    (hv : valid r x.1 s) (hd : Disjoint ((pos r s).image (endv σ x)) ((abs' r x.1 s).image (endv σ x))) :
    Ex ρ (fun M => if U σ M r x = s then 1 else 0) =
      ρ ^ ((pos r s).image (endv σ x)).card * (1 - ρ) ^ ((abs' r x.1 s).image (endv σ x)).card := by
  rw [← Ex_cyl ρ hd]
  congr 1
  funext M
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [U_eq_iff, image_subset_iff, Finset.disjoint_left]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
    exact h2 l hl
  · rintro ⟨h1, h2⟩
    exact ⟨hv, h1, fun l hl => h2 (mem_image_of_mem _ hl)⟩

/-- **Local law.** -/
theorem law_le (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ) (x : St V d) :
    ∑ s : T d r, |Ex ρ (fun M => if U σ M r x = s then 1 else 0) - w ρ r x.1 s| ≤
      2 * Ex ρ (coin σ ρ r x) := by
  classical
  set P : T d r → ℝ := fun s => Ex ρ (fun M => if U σ M r x = s then 1 else 0) with hP
  have hPs : ∀ s, P s = Ex ρ (fun M => if U σ M r x = s then 1 else 0) := fun _ => rfl
  have P0 : ∀ s, 0 ≤ P s := fun s => Ex_nonneg h0 h1 fun M => by split_ifs <;> simp
  have h1' : 0 ≤ 1 - ρ := by linarith
  -- both are probability measures
  have sP : ∑ s, P s = 1 := by
    rw [hP, ← Ex_sum]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact Ex_const ρ 1
  have sw := sum_w ρ r x.1 (d := d)
  have e1 : ∑ s, |P s - w ρ r x.1 s| = 2 * ∑ s, max (w ρ r x.1 s - P s) 0 := by
    have h2 : ∀ s, |P s - w ρ r x.1 s| = 2 * max (w ρ r x.1 s - P s) 0 + (P s - w ρ r x.1 s) := by
      intro s
      rcases le_total (w ρ r x.1 s) (P s) with h | h
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    rw [sum_congr rfl fun s _ => h2 s, sum_add_distrib, sum_sub_distrib, sP, sw, ← mul_sum]
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- the good subtrees
  let good : T d r → Prop := fun s => valid r x.1 s ∧ Set.InjOn (endv σ x) (pos r s) ∧
    Disjoint ((pos r s).image (endv σ x)) ((abs' r x.1 s).image (endv σ x))
  let δ : T d r → ℝ := fun s => (abs' r x.1 s).card - ((abs' r x.1 s).image (endv σ x)).card
  have δ0 : ∀ s, 0 ≤ δ s := fun s => sub_nonneg.mpr (by exact_mod_cast card_image_le)
  have g1 : ∀ s, good s → w ρ r x.1 s ≤ P s := by
    rintro s ⟨a, b, c⟩
    rw [hPs, prob_U σ ρ r x s a c, w_eq, ite_eq_left a, card_image_of_injOn b]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 _)
    exact pow_le_pow_of_le_one h1' (by linarith) card_image_le
  have g2 : ∀ s, good s → P s * (1 - ρ * δ s) ≤ w ρ r x.1 s := by
    rintro s ⟨a, b, c⟩
    rw [hPs, prob_U σ ρ r x s a c, w_eq, ite_eq_left a, card_image_of_injOn b]
    have h2 : (abs' r x.1 s).card = ((abs' r x.1 s).image (endv σ x)).card +
        ((abs' r x.1 s).card - ((abs' r x.1 s).image (endv σ x)).card) := by
      have := card_image_le (s := abs' r x.1 s) (f := endv σ x); omega
    have h3 : (1 - ρ * δ s) ≤ (1 - ρ) ^ ((abs' r x.1 s).card -
        ((abs' r x.1 s).image (endv σ x)).card) := by
      have := one_add_mul_le_pow (show -2 ≤ -ρ by linarith) ((abs' r x.1 s).card -
        ((abs' r x.1 s).image (endv σ x)).card)
      rw [Nat.cast_sub card_image_le] at this
      refine le_trans (le_of_eq ?_) (this.trans_eq (by rw [← sub_eq_add_neg]))
      simp only [δ]; ring
    conv_rhs => rw [h2, pow_add]
    calc _ ≤ ρ ^ (pos r s).card * (1 - ρ) ^ ((abs' r x.1 s).image (endv σ x)).card *
          (1 - ρ) ^ ((abs' r x.1 s).card - ((abs' r x.1 s).image (endv σ x)).card) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h1' _))
      _ = _ := by ring
  calc ∑ s, max (w ρ r x.1 s - P s) 0 ≤ ∑ s, if good s then 0 else w ρ r x.1 s := by
        refine sum_le_sum fun s _ => ?_
        by_cases h : good s
        · rw [ite_eq_left h, max_eq_right]; linarith [g1 s h]
        · rw [ite_eq_right h]
          exact max_le (by linarith [P0 s]) (w_nonneg ρ h0 h1 _ _ _)
    _ = ∑ s, (w ρ r x.1 s - if good s then w ρ r x.1 s else 0) := by
        refine sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
    _ = 1 - ∑ s, if good s then w ρ r x.1 s else 0 := by rw [sum_sub_distrib, sw]
    _ ≤ 1 - ∑ s, if good s then P s * (1 - ρ * δ s) else 0 := by
        refine sub_le_sub_left (sum_le_sum fun s _ => ?_) _
        by_cases h : good s
        · rw [ite_eq_left h, ite_eq_left h]; exact g2 s h
        · rw [ite_eq_right h, ite_eq_right h]
    _ = ∑ s, P s * (if good s then ρ * δ s else 1) := by
        have h2 : ∀ X : ℝ, 1 - X = ∑ s, P s - X := fun X => by rw [sP]
        rw [h2, ← sum_sub_distrib]
        refine sum_congr rfl fun s _ => ?_
        by_cases h : good s
        · simp only [h, ite_true]; ring
        · simp only [h, ite_false]; ring
    _ ≤ Ex ρ (coin σ ρ r x) := by
        have h2 : ∀ s, P s * (if good s then ρ * δ s else 1) =
            Ex ρ (fun M => if U σ M r x = s then (if good s then ρ * δ s else 1) else 0) := by
          intro s
          rw [mul_comm, hPs, ← Ex_mul]
          congr 1; funext M; split_ifs <;> ring
        rw [sum_congr rfl fun s _ => h2 s, ← Ex_sum]
        refine Ex_mono h0 h1 fun M => ?_
        rw [sum_ite_eq, ite_eq_left (mem_univ _), coin]
        obtain ⟨a, b, c⟩ := (U_eq_iff σ M r x _).mp rfl
        by_cases h : Set.InjOn (endv σ x) (pos r (U σ M r x))
        · have hg : good (U σ M r x) := by
            refine ⟨a, h, Finset.disjoint_left.mpr fun v hv hv' => ?_⟩
            obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
            obtain ⟨l', hl', e⟩ := mem_image.mp hv'
            exact c l' hl' (e ▸ b l hl)
          rw [ite_eq_left h, ite_eq_left hg]
        · rw [ite_eq_right h]
          refine le_of_eq (ite_eq_right fun hg => h hg.2.1)

/-- Local functions have nearly the same mean as in the tree. -/
theorem local_mean (σ : Perm (V × Fin (d + 1))) {ρ B : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ)
    (x : St V d) (F : Finset V → ℝ) (G : T d r → ℝ) (hF : ∀ M, |F M| ≤ B) (hG : ∀ s, |G s| ≤ B)
    (h : ∀ M, Set.InjOn (endv σ x) (pos r (U σ M r x)) → F M = G (U σ M r x)) :
    |Ex ρ F - ∑ s, w ρ r x.1 s * G s| ≤ 4 * B * Ex ρ (coin σ ρ r x) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF ∅)
  have e1 : Ex ρ (fun M => G (U σ M r x)) =
      ∑ s, Ex ρ (fun M => if U σ M r x = s then 1 else 0) * G s := by
    have : ∀ s, Ex ρ (fun M => if U σ M r x = s then 1 else 0) * G s =
        Ex ρ (fun M => if U σ M r x = s then G s else 0) := fun s => by
      rw [mul_comm, ← Ex_mul]; congr 1; funext M; split_ifs <;> simp
    rw [sum_congr rfl fun s _ => this s, ← Ex_sum]
    simp
  have a1 : |Ex ρ F - Ex ρ (fun M => G (U σ M r x))| ≤ 2 * B * Ex ρ (coin σ ρ r x) := by
    rw [← Ex_sub, ← Ex_mul]
    refine (Ex_abs h0 h1 _).trans (Ex_mono h0 h1 fun M => ?_)
    by_cases h2 : Set.InjOn (endv σ x) (pos r (U σ M r x))
    · rw [h M h2, sub_self, abs_zero]
      exact mul_nonneg (by linarith) (coin_nonneg h0 _ _ _)
    · rw [coin, ite_eq_right h2]
      have := abs_sub (F M) (G (U σ M r x))
      linarith [hF M, hG (U σ M r x)]
  have a2 : |Ex ρ (fun M => G (U σ M r x)) - ∑ s, w ρ r x.1 s * G s| ≤
      2 * B * Ex ρ (coin σ ρ r x) := by
    rw [e1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s, |Ex ρ (fun M => if U σ M r x = s then 1 else 0) * G s - w ρ r x.1 s * G s|
        ≤ ∑ s, |Ex ρ (fun M => if U σ M r x = s then 1 else 0) - w ρ r x.1 s| * B := by
          refine sum_le_sum fun s _ => ?_
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hG s) (abs_nonneg _)
      _ ≤ 2 * Ex ρ (coin σ ρ r x) * B := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (law_le σ h0 h1 r x) hB
      _ = _ := by ring
  calc _ = |(Ex ρ F - Ex ρ (fun M => G (U σ M r x))) +
      (Ex ρ (fun M => G (U σ M r x)) - ∑ s, w ρ r x.1 s * G s)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end
end CubeCount
