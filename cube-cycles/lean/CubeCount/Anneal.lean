import CubeCount.Shuffle

/-! # Averaging over the ends of the heavy arcs

Permuting the ends of the heavy arcs changes neither the walks that define them nor the set of heavy
stubs. The mean of the number of matchings over these permutations is bounded by a product over the
vertices (`anneal`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The ends of the heavy arcs. -/
def Hi (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) : Finset (V × Fin (d + 1)) :=
  (Ho σ M h).image σ

theorem mem_Hi {σ : Perm (V × Fin (d + 1))} {M : Finset V} {h : ℕ} {s : V × Fin (d + 1)} :
    σ s ∈ Hi σ M h ↔ s ∈ Ho σ M h := by
  rw [Hi, mem_image]
  constructor
  · rintro ⟨s', h1, h2⟩; rwa [← σ.injective h2]
  · exact fun h1 => ⟨s, h1, rfl⟩

theorem mem_Hi' {σ : Perm (V × Fin (d + 1))} {M : Finset V} {h : ℕ} {s : V × Fin (d + 1)} :
    s ∈ Hi σ M h ↔ σ⁻¹ s ∈ Ho σ M h := by
  rw [← mem_Hi, ap_inv]

theorem Fl_mul (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {π : Perm (V × Fin (d + 1))}
    (hπ : π ∈ Kp (Hi σ M h)) (b : Bool) : ∀ k ≤ h, Fl (π * σ) M b k = Fl σ M b k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := Fl_mul σ M h hπ b k (by omega)
    ext v
    rw [Fl, Fl, mem_filter, mem_filter, ih]
    refine and_congr_right fun _ => exists_congr fun i => ?_
    cases b with
    | false =>
      change ((π * σ) (v, i)).1 ∈ M ∧ ((π * σ) (v, i)).1 ∈ Fl σ M false k ↔
        (σ (v, i)).1 ∈ M ∧ (σ (v, i)).1 ∈ Fl σ M false k
      rw [Perm.mul_apply]
      by_cases hs : σ (v, i) ∈ Hi σ M h
      · have key : ∀ s ∈ Hi σ M h, s.1 ∈ M ∧ s.1 ∈ Fl σ M false k := by
          intro s hs
          have := (mem_filter.mp (mem_Hi'.mp hs)).2
          rw [ap_inv] at this
          exact ⟨this.2.1, Fl_anti σ M false (by omega) this.2.2.2⟩
        exact iff_of_true (key _ ((Kp_map hπ).mpr hs)) (key _ hs)
      · rw [mem_Kp.mp hπ _ hs]
    | true =>
      change ((π * σ)⁻¹ (v, i)).1 ∈ M ∧ ((π * σ)⁻¹ (v, i)).1 ∈ Fl σ M true k ↔
        (σ⁻¹ (v, i)).1 ∈ M ∧ (σ⁻¹ (v, i)).1 ∈ Fl σ M true k
      rw [mul_inv_rev, Perm.mul_apply]
      by_cases hs : (v, i) ∈ Hi σ M h
      · have key : ∀ s ∈ Hi σ M h, (σ⁻¹ s).1 ∈ M ∧ (σ⁻¹ s).1 ∈ Fl σ M true k := by
          intro s hs
          have := (mem_filter.mp (mem_Hi'.mp hs)).2
          exact ⟨this.1, Fl_anti σ M true (by omega) this.2.2.1⟩
        exact iff_of_true (key _ ((Kp_map (Kp_inv hπ)).mpr hs)) (key _ hs)
      · rw [mem_Kp.mp (Kp_inv hπ) _ hs]

theorem Ho_mul (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {π : Perm (V × Fin (d + 1))}
    (hπ : π ∈ Kp (Hi σ M h)) : Ho (π * σ) M h = Ho σ M h := by
  ext s
  rw [Ho, Ho, mem_filter, mem_filter, Fl_mul σ M h hπ true h le_rfl, Fl_mul σ M h hπ false h le_rfl,
    Perm.mul_apply]
  by_cases hs : σ s ∈ Hi σ M h
  · have key : ∀ s ∈ Hi σ M h, s.1 ∈ M ∧ s.1 ∈ Fl σ M false h := by
      intro s hs
      have := (mem_filter.mp (mem_Hi'.mp hs)).2
      rw [ap_inv] at this
      exact ⟨this.2.1, this.2.2.2⟩
    have h1 := key _ hs
    have h2 := key _ ((Kp_map hπ).mpr hs)
    simp only [h1.1, h1.2, h2.1, h2.2]
  · rw [mem_Kp.mp hπ _ hs]

theorem Hi_mul (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {π : Perm (V × Fin (d + 1))}
    (hπ : π ∈ Kp (Hi σ M h)) : Hi (π * σ) M h = Hi σ M h := by
  ext s
  rw [mem_Hi', Ho_mul σ M h hπ, mul_inv_rev, Perm.mul_apply, ← mem_Hi', Kp_map (Kp_inv hπ)]

/-- The weight of a state. -/
def om (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (θ : ℝ) (v : V) : Cs d → ℝ
  | none => if v ∈ M then θ else 1
  | some none => if v ∈ M then 1 else 0
  | some (some i) => if v ∈ M ∧ (σ (v, i)).1 ∈ M then (if (v, i) ∈ Ho σ M h then 1 else θ) else 0

theorem om_nonneg (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (v : V)
    (c : Cs d) : 0 ≤ om σ M h θ v c := by
  unfold om
  split <;> split_ifs <;> first | exact hθ | exact zero_le_one | exact le_rfl

theorem om_mul (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (θ : ℝ)
    {π : Perm (V × Fin (d + 1))} (hπ : π ∈ Kp (Hi σ M h)) (v : V) (c : Cs d) :
    om (π * σ) M h θ v c = om σ M h θ v c := by
  unfold om
  split
  · rfl
  · rfl
  · rename_i i
    rw [Ho_mul σ M h hπ, Perm.mul_apply]
    by_cases hs : σ (v, i) ∈ Hi σ M h
    · have key : ∀ s ∈ Hi σ M h, s.1 ∈ M := by
        intro s hs
        have := (mem_filter.mp (mem_Hi'.mp hs)).2
        rw [ap_inv] at this
        exact this.2.1
      simp only [key _ hs, key _ ((Kp_map hπ).mpr hs)]
    · rw [mem_Kp.mp hπ _ hs]

open Classical in
/-- The sum over the states. -/
noncomputable def Wh (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (θ : ℝ) : ℝ :=
  ∑ φ : V → Cs d, if Val σ M φ then ∏ v, om σ M h θ v (φ v) else 0

/-- Few unmatched vertices, or few heavy arcs. -/
theorem Z_le_Wh (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {t θ : ℝ} (ht : 0 < t)
    (h0 : 0 < θ) (h1 : θ ≤ 1) (hθ : (t ^ 2)⁻¹ = θ ^ (2 * h + 1)) :
    Z (Bg σ M) t ∅ ≤ t ^ (2 * M.card) * Wh σ M h θ := by
  classical
  refine (Z_le_states σ M ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum fun φ _ => ?_
  by_cases hφ : Val σ M φ
  · rw [ite_eq_left hφ, ite_eq_left hφ, hθ, ← pow_mul]
    have e : ∏ v, om σ M h θ v (φ v) = θ ^ ((unm M φ).card + (light σ M h φ).card) := by
      have h2 : ∀ v, om σ M h θ v (φ v) =
          (if v ∈ unm M φ then θ else 1) * if v ∈ light σ M h φ then θ else 1 := by
        intro v
        obtain ⟨v1, v2, _, _⟩ := hφ
        cases hc : φ v with
        | none =>
          have a : v ∉ light σ M h φ := fun hh => by
            obtain ⟨_, i, hi, _⟩ := mem_filter.mp hh
            rw [hc] at hi; cases hi
          simp only [om, a, ite_false, mul_one, unm, mem_filter, hc, and_true]
        | some c => cases c with
          | none =>
            have a : v ∉ light σ M h φ := fun hh => by
              obtain ⟨_, i, hi, _⟩ := mem_filter.mp hh
              rw [hc] at hi; cases hi
            have b : v ∉ unm M φ := fun hh => by
              have := (mem_filter.mp hh).2
              rw [hc] at this; cases this
            simp only [om, a, b, ite_false, mul_one, v2 v hc, ite_true]
          | some i =>
            have b : v ∉ unm M φ := fun hh => by
              have := (mem_filter.mp hh).2
              rw [hc] at this; cases this
            have a : v ∈ light σ M h φ ↔ (v, i) ∉ Ho σ M h := by
              rw [light, mem_filter]
              constructor
              · rintro ⟨_, j, hj, h3⟩
                rw [hc] at hj
                obtain rfl := Option.some.inj (Option.some.inj hj)
                exact h3
              · exact fun h3 => ⟨mem_univ _, i, hc, h3⟩
            simp only [om, a, b, ite_false, one_mul, v1 v i hc, and_self, ite_true]
            split_ifs <;> simp_all
      rw [prod_congr rfl fun v _ => h2 v, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter,
        univ_inter, prod_const, prod_const, pow_add]
    rw [e]
    refine pow_le_pow_of_le_one h0.le h1 ?_
    have := light_le σ M h hφ
    calc _ ≤ (unm M φ).card + 2 * h * (unm M φ).card := Nat.add_le_add_left this _
      _ = _ := by ring
  · rw [ite_eq_right hφ, ite_eq_right hφ]

theorem Wh_pos (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ : ℝ} (h0 : 0 < θ) :
    0 < Wh σ M h θ := by
  classical
  rw [Wh]
  refine sum_pos' (fun φ _ => ?_) ⟨fun _ => none, mem_univ _, ?_⟩
  · split_ifs
    · exact prod_nonneg fun v _ => om_nonneg σ M h h0.le v _
    · exact le_rfl
  · rw [ite_eq_left]
    · refine prod_pos fun v _ => ?_
      simp only [om]
      split_ifs
      · exact h0
      · exact one_pos
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all

/-! ## The average -/

/-- The heavy stubs used by a state. -/
def Aφ (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (φ : V → Cs d) :
    Finset (V × Fin (d + 1)) := (Ho σ M h).filter fun s => φ s.1 = some (some s.2)

/-- The stubs given by a function. -/
def Bβ (β : V → Option (Fin (d + 1))) : Finset (V × Fin (d + 1)) :=
  univ.filter fun s => β s.1 = some s.2

/-- The ends of the heavy arcs that fit to a state. -/
def Fit (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (φ : V → Cs d)
    (β : V → Option (Fin (d + 1))) : Prop :=
  (∀ v j, β v = some j → (v, j) ∈ Hi σ M h) ∧ ∀ v, φ v = some none → β v = none

open Classical in
theorem count_Val (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (φ : V → Cs d) :
    ((Kp (Hi σ M h)).filter fun π => Val (π * σ) M φ).card ≤
      ∑ β : V → Option (Fin (d + 1)), if Fit σ M h φ β ∧ (Bβ β).card = (Aφ σ M h φ).card then
        (Aφ σ M h φ).card.factorial * ((Hi σ M h).card - (Aφ σ M h φ).card).factorial else 0 := by
  set C := (Aφ σ M h φ).image σ with hC
  have cC : C.card = (Aφ σ M h φ).card := card_image_of_injective _ σ.injective
  have CH : C ⊆ Hi σ M h := image_subset_image (filter_subset _ _)
  rw [← sum_filter]
  have h1 : ((Kp (Hi σ M h)).filter fun π => Val (π * σ) M φ) ⊆
      (univ.filter fun β : V → Option (Fin (d + 1)) =>
        Fit σ M h φ β ∧ (Bβ β).card = (Aφ σ M h φ).card).biUnion
        fun β => (Kp (Hi σ M h)).filter fun π : Perm (V × Fin (d + 1)) => C.image π = Bβ β := by
    intro π hπ
    obtain ⟨hK, hV⟩ := mem_filter.mp hπ
    obtain ⟨_, _, v3, v4⟩ := hV
    -- at most one end at every vertex
    have one : ∀ v, ∃ o : Option (Fin (d + 1)), ∀ j, (v, j) ∈ C.image π ↔ o = some j := by
      intro v
      by_cases hv : ∃ j, (v, j) ∈ C.image π
      · obtain ⟨j, hj⟩ := hv
        refine ⟨some j, fun j' => ⟨fun hj' => ?_, fun e => ?_⟩⟩
        · obtain ⟨c, hc, ec⟩ := mem_image.mp hj
          obtain ⟨c', hc', ec'⟩ := mem_image.mp hj'
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
          obtain ⟨s', hs', rfl⟩ := mem_image.mp hc'
          have p1 := (mem_filter.mp hs).2
          have p1' := (mem_filter.mp hs').2
          have : s.1 = s'.1 := v3 s.1 s'.1 s.2 s'.2 p1 p1' (by
            change (π (σ s)).1 = (π (σ s')).1
            rw [ec, ec'])
          rw [← this, p1] at p1'
          have : s = s' := Prod.ext ‹_› (Option.some.inj (Option.some.inj p1'))
          rw [this, ec'] at ec
          rw [(Prod.mk.inj ec).2]
        · rw [← Option.some.inj e]; exact hj
      · push Not at hv
        exact ⟨none, fun j => iff_of_false (hv j) (by simp)⟩
    choose β hβ using one
    have eB : C.image π = Bβ β := by
      ext ⟨v, j⟩
      rw [hβ, Bβ, mem_filter]
      simp
    refine mem_biUnion.mpr ⟨β, mem_filter.mpr ⟨mem_univ _, ⟨fun v j hj => ?_, fun v hv => ?_⟩, ?_⟩,
      mem_filter.mpr ⟨hK, eB⟩⟩
    · obtain ⟨c, hc, ec⟩ := mem_image.mp ((hβ v j).mpr hj)
      rw [← ec]; exact (Kp_map hK).mpr (CH hc)
    · cases ho : β v with
      | none => rfl
      | some j =>
        obtain ⟨c, hc, ec⟩ := mem_image.mp ((hβ v j).mpr ho)
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
        exact absurd (show ((π * σ) (s.1, s.2)).1 = v by
          rw [Prod.mk.eta, Perm.mul_apply, ec]) (v4 s.1 v s.2 (mem_filter.mp hs).2 hv)
    · rw [← eB, card_image_of_injective _ π.injective, cC]
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun β hβ => ?_))
  obtain ⟨_, ⟨f1, _⟩, f2⟩ := mem_filter.mp hβ
  have := card_Kp_image (Hi σ M h) C (Bβ β) CH (fun s hs => f1 s.1 s.2 (mem_filter.mp hs).2)
    (f2.trans cC.symm)
  rwa [cC] at this

/-- The number of heavy arcs out of `v`. -/
def aH (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (v : V) : ℕ :=
  #{i : Fin (d + 1) | (v, i) ∈ Ho σ M h}

/-- The number of heavy arcs into `v`. -/
def bH (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (v : V) : ℕ :=
  #{j : Fin (d + 1) | (v, j) ∈ Hi σ M h}

/-- The number of other arcs out of `v` in `M`. -/
def cH (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (v : V) : ℕ :=
  #{i : Fin (d + 1) | (σ (v, i)).1 ∈ M ∧ (v, i) ∉ Ho σ M h}

/-- The factor of a vertex. -/
noncomputable def Lv (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (θ y : ℝ) (v : V) : ℝ :=
  1 + (θ * (1 + cH σ M h v) + √(y / (1 - y)) * √θ * aH σ M h v) *
    (1 + √(y / (1 - y)) / √θ * bH σ M h v)

/-- The factor of a pair of local states. -/
noncomputable def fv (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (θ P Q : ℝ) (v : V)
    (c : Cs d) (o : Option (Fin (d + 1))) : ℝ :=
  om σ M h θ v c * (match c with
    | some (some i) => if (v, i) ∈ Ho σ M h then P else 1
    | _ => 1) * (match o with
    | none => 1
    | some j => if (v, j) ∈ Hi σ M h ∧ c ≠ some none then Q else 0)

theorem fv_nonneg (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ P Q : ℝ} (hθ : 0 ≤ θ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (v : V) (c : Cs d) (o : Option (Fin (d + 1))) :
    0 ≤ fv σ M h θ P Q v c o := by
  unfold fv
  refine mul_nonneg (mul_nonneg (om_nonneg σ M h hθ v c) ?_) ?_
  · split
    · split_ifs
      · exact hP
      · exact zero_le_one
    · exact zero_le_one
  · split
    · exact zero_le_one
    · split_ifs
      · exact hQ
      · exact le_rfl

theorem sum_fv (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (θ P Q : ℝ) (v : V) :
    ∑ c, ∑ o, fv σ M h θ P Q v c o = if v ∈ M then
      1 + (θ * (1 + cH σ M h v) + P * aH σ M h v) * (1 + Q * bH σ M h v) else 1 := by
  have cnt : ∀ (p : Fin (d + 1) → Prop) [DecidablePred p] (x : ℝ),
      ∑ i, (if p i then x else 0) = x * #{i | p i} := by
    intro p _ x
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  by_cases hv : v ∈ M
  · rw [ite_eq_left hv]
    have s1 : ∀ c : Cs d, ∑ o : Option (Fin (d + 1)), fv σ M h θ P Q v c o =
        om σ M h θ v c * (match c with
          | some (some i) => if (v, i) ∈ Ho σ M h then P else 1
          | _ => 1) * if c = some none then 1 else 1 + Q * bH σ M h v := by
      intro c
      unfold fv
      rw [← mul_sum]
      congr 1
      rw [Fintype.sum_option]
      by_cases hc : c = some none
      · simp [hc]
      · simp only [hc, ne_eq, not_false_eq_true, and_true, ite_false]
        rw [cnt fun j => (v, j) ∈ Hi σ M h, bH]
    rw [sum_congr rfl fun c _ => s1 c, Fintype.sum_option, Fintype.sum_option]
    simp only [ite_true, reduceCtorEq, ite_false, Option.some.injEq, mul_one]
    rw [← sum_mul]
    have s3 : ∑ i : Fin (d + 1), om σ M h θ v (some (some i)) *
        (if (v, i) ∈ Ho σ M h then P else 1) = P * aH σ M h v + θ * cH σ M h v := by
      have : ∀ i : Fin (d + 1), om σ M h θ v (some (some i)) *
          (if (v, i) ∈ Ho σ M h then P else 1) = (if (v, i) ∈ Ho σ M h then P else 0) +
          if (σ (v, i)).1 ∈ M ∧ (v, i) ∉ Ho σ M h then θ else 0 := by
        intro i
        by_cases h1 : (v, i) ∈ Ho σ M h
        · have h2 := (mem_filter.mp h1).2
          simp only [om, h1, hv, h2.2.1, and_self, ite_true, not_true, and_false, ite_false]; ring
        · by_cases h2 : (σ (v, i)).1 ∈ M <;> simp [om, h1, hv, h2]
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, cnt fun i => (v, i) ∈ Ho σ M h,
        cnt fun i => (σ (v, i)).1 ∈ M ∧ (v, i) ∉ Ho σ M h, aH, cH]
    rw [s3]
    simp only [om, hv, ite_true]
    ring
  · rw [ite_eq_right hv]
    have hb : ∀ j, (v, j) ∉ Hi σ M h := fun j hj => hv (by
      have := (mem_filter.mp (mem_Hi'.mp hj)).2.2.1
      rwa [ap_inv] at this)
    rw [Fintype.sum_eq_single none, Fintype.sum_eq_single none]
    · simp [fv, om, hv]
    · intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some j => simp [fv, hb j]
    · intro c hc
      cases c with
      | none => exact absurd rfl hc
      | some c => cases c <;> simp [fv, om, hv]

open Classical in
/-- **The average over the ends of the heavy arcs.** -/
theorem anneal (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ E : ℝ} (h0 : 0 < θ)
    (hE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, (1 - y) ^ (Hi σ M h).card * ∏ v ∈ M, Lv σ M h θ y v ≤ E) :
    ∑ π ∈ Kp (Hi σ M h), Wh (π * σ) M h θ ≤
      (Kp (Hi σ M h)).card * (((Hi σ M h).card + 1) * E) := by
  set L := (Hi σ M h).card with hL
  let D : (V → Cs d) → (V → Option (Fin (d + 1))) → Prop := fun φ β =>
    Fit σ M h φ β ∧ (Bβ β).card = (Aφ σ M h φ).card
  let O : (V → Cs d) → ℝ := fun φ => ∏ v, om σ M h θ v (φ v)
  have O0 : ∀ φ, 0 ≤ O φ := fun φ => prod_nonneg fun v _ => om_nonneg σ M h h0.le v _
  have AL : ∀ φ, (Aφ σ M h φ).card ≤ L := fun φ => by
    rw [hL, Hi, card_image_of_injective _ σ.injective]; exact card_filter_le _ _
  -- counting the permutations
  have e1 : ∑ π ∈ Kp (Hi σ M h), Wh (π * σ) M h θ ≤ ∑ φ, ∑ β, if D φ β then
      O φ * ((Aφ σ M h φ).card.factorial * (L - (Aφ σ M h φ).card).factorial) else 0 := by
    have a1 : ∀ π ∈ Kp (Hi σ M h), Wh (π * σ) M h θ =
        ∑ φ, if Val (π * σ) M φ then O φ else 0 := by
      intro π hπ
      rw [Wh]
      refine sum_congr rfl fun φ _ => ?_
      rw [prod_congr rfl fun v _ => om_mul σ M h θ hπ v (φ v)]
    rw [sum_congr rfl a1, sum_comm]
    refine sum_le_sum fun φ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have a2 := (Nat.cast_le (α := ℝ)).mpr (count_Val σ M h φ)
    refine (mul_le_mul_of_nonneg_right a2 (O0 φ)).trans (le_of_eq ?_)
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun β _ => ?_
    by_cases hD : D φ β
    · rw [ite_eq_left hD, ite_eq_left (show Fit σ M h φ β ∧ (Bβ β).card = (Aφ σ M h φ).card from hD)]
      push_cast; ring
    · rw [ite_eq_right hD, ite_eq_right (show ¬(Fit σ M h φ β ∧ (Bβ β).card = (Aφ σ M h φ).card) from hD)]
      simp
  -- the beta integral
  let F : ℝ → ℝ := fun y => ∑ φ, ∑ β, if D φ β then
    O φ * (y ^ (Aφ σ M h φ).card * (1 - y) ^ (L - (Aφ σ M h φ).card)) else 0
  have Fc : Continuous F := by
    refine continuous_finsetSum _ fun φ _ => continuous_finsetSum _ fun β _ => ?_
    split_ifs
    · fun_prop
    · exact continuous_const
  have e2 : ∑ φ, ∑ β, (if D φ β then
      O φ * ((Aφ σ M h φ).card.factorial * (L - (Aφ σ M h φ).card).factorial) else 0) =
      (L + 1).factorial * ∫ y in (0 : ℝ)..1, F y := by
    have ii : ∀ (φ : V → Cs d) (β : V → Option (Fin (d + 1))), IntervalIntegrable
        (fun y : ℝ => if D φ β then O φ * (y ^ (Aφ σ M h φ).card *
          (1 - y) ^ (L - (Aφ σ M h φ).card)) else 0) MeasureTheory.volume 0 1 := by
      intro φ β
      refine Continuous.intervalIntegrable ?_ _ _
      split_ifs
      · fun_prop
      · exact continuous_const
    have a1 : ∫ y in (0 : ℝ)..1, F y = ∑ φ, ∑ β, ∫ y in (0 : ℝ)..1, (if D φ β then
        O φ * (y ^ (Aφ σ M h φ).card * (1 - y) ^ (L - (Aφ σ M h φ).card)) else 0) := by
      simp only [F]
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun φ _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        exact fun β _ => ii φ β
      · intro φ _
        refine Continuous.intervalIntegrable (continuous_finsetSum _ fun β _ => ?_) _ _
        split_ifs
        · fun_prop
        · exact continuous_const
    rw [a1, mul_sum]
    refine sum_congr rfl fun φ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    by_cases hD : D φ β
    · simp only [hD, ite_true]
      rw [intervalIntegral.integral_const_mul, beta_nat]
      rw [show (Aφ σ M h φ).card + (L - (Aφ σ M h φ).card) + 1 = L + 1 by have := AL φ; omega]
      have : ((L + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · simp [hD]
  -- the integrand
  have e3 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, F y ≤ E := by
    intro y hy
    refine le_trans ?_ (hE y hy)
    have y1 : 0 < 1 - y := by linarith [hy.2]
    set X := √(y / (1 - y)) with hX
    have X2 : X ^ 2 = y / (1 - y) := Real.sq_sqrt (div_nonneg hy.1.le y1.le)
    have X0 : 0 ≤ X := Real.sqrt_nonneg _
    have s0 : 0 < √θ := Real.sqrt_pos.mpr h0
    have b1 : ∏ v ∈ M, Lv σ M h θ y v =
        ∏ v, ∑ p : Cs d × Option (Fin (d + 1)), fv σ M h θ (X * √θ) (X / √θ) v p.1 p.2 := by
      rw [← prod_ite_mem_eq M]
      refine prod_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type, sum_fv]
      rfl
    rw [b1, Finset.prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    have b2 : F y = ∑ p : (V → Cs d) × (V → Option (Fin (d + 1))), if D p.1 p.2 then
        O p.1 * (y ^ (Aφ σ M h p.1).card * (1 - y) ^ (L - (Aφ σ M h p.1).card)) else 0 := by
      rw [Fintype.sum_prod_type]
    rw [b2, ← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Cs d)
      (fun _ => Option (Fin (d + 1)))) _ _ fun p => rfl]
    refine sum_le_sum fun p _ => ?_
    set φ : V → Cs d := fun v => (p v).1 with hφ
    set β : V → Option (Fin (d + 1)) := fun v => (p v).2 with hβ
    change (if D φ β then O φ * (y ^ (Aφ σ M h φ).card * (1 - y) ^ (L - (Aφ σ M h φ).card)) else 0) ≤
      (1 - y) ^ L * ∏ v, fv σ M h θ (X * √θ) (X / √θ) v (φ v) (β v)
    have nn : 0 ≤ (1 - y) ^ L * ∏ v, fv σ M h θ (X * √θ) (X / √θ) v (φ v) (β v) :=
      mul_nonneg (pow_nonneg y1.le _) (prod_nonneg fun v _ =>
        fv_nonneg σ M h h0.le (by positivity) (by positivity) v _ _)
    by_cases hD : D φ β
    · rw [ite_eq_left hD]
      obtain ⟨⟨f1, f2⟩, f3⟩ := hD
      have c1 : ∀ v, fv σ M h θ (X * √θ) (X / √θ) v (φ v) (β v) = om σ M h θ v (φ v) *
          (if v ∈ (Aφ σ M h φ).image Prod.fst then X * √θ else 1) *
          (if v ∈ (Bβ β).image Prod.fst then X / √θ else 1) := by
        intro v
        have d1 : (match φ v with
            | some (some i) => if (v, i) ∈ Ho σ M h then X * √θ else 1
            | _ => 1) = if v ∈ (Aφ σ M h φ).image Prod.fst then X * √θ else 1 := by
          have : v ∈ (Aφ σ M h φ).image Prod.fst ↔ ∃ i, φ v = some (some i) ∧ (v, i) ∈ Ho σ M h := by
            rw [mem_image]
            constructor
            · rintro ⟨s, hs, rfl⟩
              obtain ⟨h1, h2⟩ := mem_filter.mp hs
              exact ⟨s.2, h2, h1⟩
            · rintro ⟨i, h1, h2⟩
              exact ⟨(v, i), mem_filter.mpr ⟨h2, h1⟩, rfl⟩
          split
          · rename_i i hi
            refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
            rw [this]
            constructor
            · exact fun h1 => ⟨i, hi, h1⟩
            · rintro ⟨j, h1, h2⟩
              rw [hi] at h1
              rwa [Option.some.inj (Option.some.inj h1)]
          · rename_i hn
            rw [ite_eq_right]
            rw [this]
            rintro ⟨i, h1, _⟩
            exact hn i h1
        have d2 : (match β v with
            | none => (1 : ℝ)
            | some j => if (v, j) ∈ Hi σ M h ∧ φ v ≠ some none then X / √θ else 0) =
            if v ∈ (Bβ β).image Prod.fst then X / √θ else 1 := by
          have : v ∈ (Bβ β).image Prod.fst ↔ ∃ j, β v = some j := by
            rw [mem_image]
            constructor
            · rintro ⟨s, hs, rfl⟩
              exact ⟨s.2, (mem_filter.mp hs).2⟩
            · rintro ⟨j, h1⟩
              exact ⟨(v, j), mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩
          split
          · rename_i hn
            rw [ite_eq_right]
            rw [this, hn]; simp
          · rename_i j hj
            rw [ite_eq_left, ite_eq_left (this.mpr ⟨j, hj⟩)]
            exact ⟨f1 v j hj, fun h1 => by rw [f2 v h1] at hj; cases hj⟩
        rw [← d1, ← d2]
        rfl
      have i1 : ((Aφ σ M h φ).image Prod.fst).card = (Aφ σ M h φ).card := by
        refine card_image_of_injOn fun s hs s' hs' e => Prod.ext e ?_
        have h1 := (mem_filter.mp hs).2
        have h2 := (mem_filter.mp hs').2
        rw [← e, h1] at h2
        exact Option.some.inj (Option.some.inj h2)
      have i2 : ((Bβ β).image Prod.fst).card = (Bβ β).card := by
        refine card_image_of_injOn fun s hs s' hs' e => Prod.ext e ?_
        have h1 := (mem_filter.mp hs).2
        have h2 := (mem_filter.mp hs').2
        rw [← e, h1] at h2
        exact Option.some.inj h2
      rw [prod_congr rfl fun v _ => c1 v, prod_mul_distrib, prod_mul_distrib, prod_ite_mem,
        prod_ite_mem, univ_inter, univ_inter, prod_const, prod_const, i1, i2, f3]
      refine le_of_eq ?_
      set j := (Aφ σ M h φ).card with hj
      have jL : j ≤ L := AL φ
      have g1 : (X * √θ) ^ j * (X / √θ) ^ j = (y / (1 - y)) ^ j := by
        rw [← mul_pow, ← X2]; congr 1; field_simp
      have g2 : (1 - y) ^ L * (y / (1 - y)) ^ j = y ^ j * (1 - y) ^ (L - j) := by
        rw [div_pow]
        have : (1 - y) ^ L = (1 - y) ^ (L - j) * (1 - y) ^ j := by rw [← pow_add]; congr 1; omega
        rw [this]
        have : (1 - y) ^ j ≠ 0 := (pow_pos y1 j).ne'
        field_simp
      rw [mul_assoc (∏ v, om σ M h θ v (φ v)), g1, ← g2]
      ring
    · rw [ite_eq_right hD]; exact nn
  have e4 : ∫ y in (0 : ℝ)..1, F y ≤ E := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) zero_le_one
      (Fc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable (0 : ℝ) 1) e3
    simpa using this
  rw [e2] at e1
  refine e1.trans ?_
  rw [card_Kp, ← hL, Nat.factorial_succ]
  push_cast
  calc ((L : ℝ) + 1) * L.factorial * ∫ y in (0 : ℝ)..1, F y ≤ (L + 1) * L.factorial * E := by gcongr
    _ = _ := by ring

end
end CubeCount
