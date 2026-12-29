import CubeCount.Product
import CubeCount.Compare

/-! # The numbers of long arcs at the vertices

The numbers `al`, `be` are functions of the unfolding. In the tree they are independent binomial variables
(`root_law`). So sums over the vertices of `M` are close to their means (`stat_mean`, `stat_lln`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section tree
variable {d : ℕ}

/-- A directed path of full length in a subtree. -/
def tfl (b : Bool) : ∀ r : ℕ, T d r → Prop
  | 0, _ => True
  | r + 1, s => ∃ i, ∃ s', s (mk b i) = some s' ∧ tfl b r s'

/-- A present child with such a path. -/
def gd (b : Bool) (r : ℕ) (o : Option (T d r)) : Prop := ∃ s', o = some s' ∧ tfl b r s'

noncomputable instance (b : Bool) (r : ℕ) (o : Option (T d r)) : Decidable (gd b r o) :=
  Classical.propDecidable _

/-- The number of these children. -/
noncomputable def ca (b : Bool) {r : ℕ} (s : T d (r + 1)) : ℕ := #{i : Fin (d + 1) | gd b r (s (mk b i))}

/-- The probability of a long path. -/
noncomputable def oh (d : ℕ) (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => 1 - (1 - ρ * oh d ρ r) ^ (d + 1)

/-- The kind reached on a path. -/
def kb : Bool → Kind
  | false => .inn
  | true => .out

theorem kd_mk {k : Kind} (hk : k = .root ∨ k = .inn ∨ k = .out) (b : Bool) (i : Fin (d + 1)) :
    kd k (mk b i) = kb b := by
  rcases hk with rfl | rfl | rfl <;> cases b <;> rfl

theorem not_dummy_kb (b : Bool) (i : Fin (d + 1)) : ¬dummy (kb b) (mk b i) := by
  cases b <;> exact fun h => h

open Classical in
theorem sum_gd (ρ : ℝ) (b : Bool) (r : ℕ) (k : Kind)
    (h : ∑ s : T d r, w ρ r k s * (if tfl b r s then 1 else 0) = oh d ρ r) :
    (1 - ρ) * (if gd b r (none : Option (T d r)) then (1 : ℝ) else 0) +
      ρ * ∑ s' : T d r, w ρ r k s' * (if gd b r (some s') then 1 else 0) = ρ * oh d ρ r := by
  rw [← h]
  have h1 : ¬gd b r (none : Option (T d r)) := by rintro ⟨s, h, _⟩; cases h
  have h2 : ∀ s : T d r, gd b r (some s) ↔ tfl b r s := fun s =>
    ⟨fun ⟨s', h, h'⟩ => by rwa [Option.some.inj h], fun h => ⟨s, rfl, h⟩⟩
  rw [ite_eq_right h1, mul_zero, zero_add]
  congr 1
  exact sum_congr rfl fun s _ => by rw [ite_congr (propext (h2 s)) (fun _ => rfl) fun _ => rfl]

open Classical in
theorem sum_tfl (ρ : ℝ) (b : Bool) : ∀ r : ℕ,
    ∑ s : T d r, w ρ r (kb b) s * (if tfl b r s then 1 else 0) = oh d ρ r
  | 0 => by
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (sum_w (d := d) ρ 0 (kb b))
    rw [ite_eq_left (show tfl b 0 s from trivial), mul_one]
  | r + 1 => by
    have ih := sum_gd ρ b r (kb b) (sum_tfl ρ b r)
    have e : ∀ s : T d (r + 1), (if tfl b (r + 1) s then (1 : ℝ) else 0) =
        1 - ∏ c : Port d, (if ∃ i, c = mk b i then (if gd b r (s c) then 0 else 1) else 1) := by
      intro s
      by_cases h : tfl b (r + 1) s
      · obtain ⟨i, s', h1, h2⟩ := h
        rw [ite_eq_left ⟨i, s', h1, h2⟩, prod_eq_zero (mem_univ (mk b i)), sub_zero]
        rw [ite_eq_left ⟨i, rfl⟩, ite_eq_left ⟨s', h1, h2⟩]
      · rw [ite_eq_right h, prod_eq_one, sub_self]
        intro c _
        split_ifs with h1 h2
        · obtain ⟨i, rfl⟩ := h1
          obtain ⟨s', h3, h4⟩ := h2
          exact absurd ⟨i, s', h3, h4⟩ h
        · rfl
        · rfl
    have hk : kb b = .root ∨ kb b = .inn ∨ kb b = .out := by cases b <;> simp [kb]
    rw [sum_congr rfl fun s _ => by rw [e s, mul_sub, mul_one], sum_sub_distrib, sum_w,
      sum_w_prod ρ r (kb b) fun c o => if ∃ i, c = mk b i then (if gd b r o then 0 else 1) else 1, oh]
    congr 1
    -- the ports of the side
    have h1 : ∀ c : Port d, (if dummy (kb b) c then
        (if ∃ i, c = mk b i then (if gd b r (none : Option (T d r)) then (0 : ℝ) else 1) else 1) else
        (1 - ρ) * (if ∃ i, c = mk b i then (if gd b r (none : Option (T d r)) then 0 else 1) else 1) +
          ρ * ∑ s' : T d r, w ρ r (kd (kb b) c) s' *
            (if ∃ i, c = mk b i then (if gd b r (some s') then 0 else 1) else 1)) =
        if ∃ i, c = mk b i then 1 - ρ * oh d ρ r else 1 := by
      intro c
      by_cases hc : ∃ i, c = mk b i
      · obtain ⟨i, rfl⟩ := hc
        have hc : ∃ i', mk b i = mk b i' := ⟨i, rfl⟩
        rw [ite_eq_right (not_dummy_kb b i)]
        simp only [hc, ite_true]
        rw [kd_mk hk, ← ih]
        have neg : ∀ p : Prop, [Decidable p] → (if p then (0 : ℝ) else 1) = 1 - if p then 1 else 0 :=
          fun p _ => by split_ifs <;> simp
        rw [neg, sum_congr rfl fun s' _ => by rw [neg, mul_sub, mul_one], sum_sub_distrib, sum_w]
        ring
      · simp only [hc, ite_false, mul_one, sum_w]
        split_ifs <;> ring
    rw [prod_congr rfl fun c _ => h1 c, Fintype.prod_sum_type]
    cases b <;> simp [mk]

/-- The binomial law. -/
noncomputable def bin (D : ℕ) (π : ℝ) (i : ℕ) : ℝ := D.choose i * π ^ i * (1 - π) ^ (D - i)

/-- The mean of a function of two independent binomial variables. -/
noncomputable def Eb (D : ℕ) (π : ℝ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), bin D π i * bin D π j * g i j

open Classical in
/-- **The law at the root.** -/
theorem root_law (ρ : ℝ) (r : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ s : T d (r + 1), w ρ (r + 1) .root s * g (ca false s) (ca true s) =
      Eb (d + 1) (ρ * oh d ρ r) g := by
  set π := ρ * oh d ρ r with hπ
  -- the sets of good children
  have e1 : ∀ s : T d (r + 1), g (ca false s) (ca true s) = ∑ A₁ : Finset (Fin (d + 1)),
      ∑ A₂ : Finset (Fin (d + 1)), g A₁.card A₂.card * ∏ c : Port d, (match c with
        | .inl i => if (gd false r (s c) ↔ i ∈ A₁) then (1 : ℝ) else 0
        | .inr i => if (gd true r (s c) ↔ i ∈ A₂) then (1 : ℝ) else 0) := by
    intro s
    set J₁ : Finset (Fin (d + 1)) := univ.filter fun i => gd false r (s (mk false i)) with hJ₁
    set J₂ : Finset (Fin (d + 1)) := univ.filter fun i => gd true r (s (mk true i)) with hJ₂
    have pr : ∀ A₁ A₂ : Finset (Fin (d + 1)), (∏ c : Port d, (match c with
        | .inl i => if (gd false r (s c) ↔ i ∈ A₁) then (1 : ℝ) else 0
        | .inr i => if (gd true r (s c) ↔ i ∈ A₂) then (1 : ℝ) else 0)) =
        if A₁ = J₁ ∧ A₂ = J₂ then 1 else 0 := by
      intro A₁ A₂
      rw [Fintype.prod_sum_type]
      by_cases h : A₁ = J₁ ∧ A₂ = J₂
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left ⟨rfl, rfl⟩, prod_eq_one, prod_eq_one, one_mul]
        · intro i _; exact ite_eq_left (by rw [hJ₂, mem_filter]; simp [mk])
        · intro i _; exact ite_eq_left (by rw [hJ₁, mem_filter]; simp [mk])
      · rw [ite_eq_right h]
        rcases not_and_or.mp h with h | h
        · obtain ⟨i, hi⟩ : ∃ i, ¬(gd false r (s (.inl i)) ↔ i ∈ A₁) := by
            by_contra hc
            push Not at hc
            exact h (by ext i; rw [← hc i, hJ₁, mem_filter]; simp [mk])
          rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
        · obtain ⟨i, hi⟩ : ∃ i, ¬(gd true r (s (.inr i)) ↔ i ∈ A₂) := by
            by_contra hc
            push Not at hc
            exact h (by ext i; rw [← hc i, hJ₂, mem_filter]; simp [mk])
          rw [prod_eq_zero (s := univ) (f := fun i => if (gd true r (s (.inr i)) ↔ i ∈ A₂)
            then (1 : ℝ) else 0) (mem_univ i) (ite_eq_right hi), mul_zero]
    simp only [pr, ite_and, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single J₁ fun A hA => by simp [hA]]
    simp only [ite_true, sum_ite_eq', mem_univ]
    rfl
  have fac : ∀ (b : Bool) (A : Finset (Fin (d + 1))) (i : Fin (d + 1)),
      (1 - ρ) * (if (gd b r (none : Option (T d r)) ↔ i ∈ A) then (1 : ℝ) else 0) +
        ρ * ∑ s' : T d r, w ρ r (kd .root (mk b i)) s' * (if (gd b r (some s') ↔ i ∈ A) then 1 else 0) =
      if i ∈ A then π else 1 - π := by
    intro b A i
    have ih := sum_gd ρ b r (kb b) (sum_tfl (d := d) ρ b r)
    rw [kd_mk (Or.inl rfl)]
    by_cases hi : i ∈ A
    · simp only [hi, iff_true, ite_true]; exact ih
    · simp only [hi, iff_false, ite_false]
      have neg : ∀ p : Prop, [Decidable p] → (if ¬p then (1 : ℝ) else 0) = 1 - if p then 1 else 0 :=
        fun p _ => by split_ifs <;> simp
      rw [neg, sum_congr rfl fun s' _ => by rw [neg, mul_sub, mul_one], sum_sub_distrib, sum_w, hπ, ← ih]
      ring
  have e2 : ∀ A₁ A₂ : Finset (Fin (d + 1)), ∑ s : T d (r + 1), w ρ (r + 1) .root s *
      ∏ c : Port d, (match c with
        | .inl i => if (gd false r (s c) ↔ i ∈ A₁) then (1 : ℝ) else 0
        | .inr i => if (gd true r (s c) ↔ i ∈ A₂) then (1 : ℝ) else 0) =
      (π ^ A₁.card * (1 - π) ^ (d + 1 - A₁.card)) * (π ^ A₂.card * (1 - π) ^ (d + 1 - A₂.card)) := by
    intro A₁ A₂
    have h := sum_w_prod ρ r .root (fun (c : Port d) (o : Option (T d r)) => (match c with
        | .inl i => if (gd false r o ↔ i ∈ A₁) then (1 : ℝ) else 0
        | .inr i => if (gd true r o ↔ i ∈ A₂) then (1 : ℝ) else 0))
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    rw [Fintype.prod_sum_type]
    have pA : ∀ A : Finset (Fin (d + 1)), ∏ i, (if i ∈ A then π else 1 - π) =
        π ^ A.card * (1 - π) ^ (d + 1 - A.card) := by
      intro A
      rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
      congr 2
      have : (univ.filter fun i => i ∉ A) = Aᶜ := by ext i; simp
      rw [this, card_compl, Fintype.card_fin]
    rw [← pA A₁, ← pA A₂]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      rw [ite_eq_right (show ¬dummy Kind.root (Sum.inl i : Port d) from fun h => h)]
      exact fac false A₁ i
    · refine prod_congr rfl fun i _ => ?_
      rw [ite_eq_right (show ¬dummy Kind.root (Sum.inr i : Port d) from fun h => h)]
      exact fac true A₂ i
  have e3 : ∑ s : T d (r + 1), w ρ (r + 1) .root s * g (ca false s) (ca true s) =
      ∑ A₁ : Finset (Fin (d + 1)), ∑ A₂ : Finset (Fin (d + 1)), g A₁.card A₂.card *
        ((π ^ A₁.card * (1 - π) ^ (d + 1 - A₁.card)) * (π ^ A₂.card * (1 - π) ^ (d + 1 - A₂.card))) := by
    rw [sum_congr rfl fun s _ => by rw [e1 s, mul_sum], sum_comm]
    refine sum_congr rfl fun A₁ _ => ?_
    rw [sum_congr rfl fun s _ => by rw [mul_sum], sum_comm]
    refine sum_congr rfl fun A₂ _ => ?_
    rw [← e2, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [e3, Eb]
  have pw : ∀ f : ℕ → ℝ, ∑ A : Finset (Fin (d + 1)), f A.card =
      ∑ i ∈ range (d + 1 + 1), ((d + 1).choose i : ℝ) * f i := by
    intro f
    have := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin (d + 1)))) f
    rw [powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this]
    exact sum_congr rfl fun i _ => by rw [nsmul_eq_mul]
  rw [pw fun a => ∑ A₂ : Finset (Fin (d + 1)), g a A₂.card *
        ((π ^ a * (1 - π) ^ (d + 1 - a)) * (π ^ A₂.card * (1 - π) ^ (d + 1 - A₂.card)))]
  refine sum_congr rfl fun i _ => ?_
  rw [pw fun b => g i b * ((π ^ i * (1 - π) ^ (d + 1 - i)) * (π ^ b * (1 - π) ^ (d + 1 - b))), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [bin, bin]; ring

end tree

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem tfl_U (σ : Perm (V × Fin (d + 1))) (M : Finset V) (b : Bool) : ∀ (r : ℕ) (X : St V d),
    X.1 = kb b → (tfl b r (U σ M r X) ↔ vx X ∈ Fl σ M b r)
  | 0, X, _ => iff_of_true trivial (mem_univ _)
  | r + 1, X, hX => by
    have hr : Real' X := by cases b <;> simp [Real', hX, kb]
    rw [tfl, Fl, mem_filter]
    simp only [mem_univ, true_and]
    -- the ports of the side are not permuted
    have hrp : ∀ i, rp X (mk b i) = mk b i := by
      intro i
      obtain ⟨k, v, v', j⟩ := X
      simp only at hX
      subst hX
      cases b <;> rfl
    refine exists_congr fun i => ?_
    have hv : vx (nx σ X (mk b i)) = (io σ (vx X, mk b i)).1 := by rw [vx_nx σ hr, hrp]
    have hk : (nx σ X (mk b i)).1 = kb b := by
      rw [nx_kind, kd_mk hr]
    rw [← hv]
    constructor
    · rintro ⟨s', h1, h2⟩
      rw [U_succ] at h1
      split_ifs at h1 with hc
      obtain rfl := Option.some.inj h1
      exact ⟨hc.2, (tfl_U σ M b r _ hk).mp h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨_, ?_, (tfl_U σ M b r _ hk).mpr h2⟩
      rw [U_succ, ite_eq_left ⟨by rw [hX]; exact not_dummy_kb b i, h1⟩]

theorem ca_U (σ : Perm (V × Fin (d + 1))) (M : Finset V) (b : Bool) (r : ℕ) (v : V) :
    ca b (U σ M (r + 1) (.root, v, v, 0)) = #{i : Fin (d + 1) | (io σ (v, mk b i)).1 ∈ M ∧
      (io σ (v, mk b i)).1 ∈ Fl σ M b r} := by
  rw [ca]
  congr 1
  ext i
  rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  have hv : vx (nx σ (.root, v, v, 0) (mk b i)) = (io σ (v, mk b i)).1 := vx_nx_root σ v v 0 _
  have hk : (nx σ (.root, v, v, 0) (mk b i)).1 = kb b := by
    rw [nx_kind]; exact kd_mk (Or.inl rfl) b i
  rw [← hv]
  constructor
  · rintro ⟨s', h1, h2⟩
    rw [U_succ] at h1
    split_ifs at h1 with hc
    obtain rfl := Option.some.inj h1
    exact ⟨hc.2, (tfl_U σ M b r _ hk).mp h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, ?_, (tfl_U σ M b r _ hk).mpr h2⟩
    rw [U_succ, ite_eq_left ⟨fun h => h, h1⟩]

/-- A function of the numbers of long arcs at a vertex of `M`. -/
def Sv (σ : Perm (V × Fin (d + 1))) (g : ℕ → ℕ → ℝ) (h : ℕ) (v : V) (M : Finset V) : ℝ :=
  if v ∈ M then g (al σ M h v) (be σ M h v) else 0

/-- The same in the tree. -/
noncomputable def Gs (g : ℕ → ℕ → ℝ) (h : ℕ) (o : Option (T d (h + 1))) : ℝ := match o with
  | none => 0
  | some s' => g (ca false s') (ca true s')

/-- The state before two first vertices. -/
abbrev st2 (v v' : V) : St V d := (.two, v, v', 0)

theorem Sv_eq (σ : Perm (V × Fin (d + 1))) (g : ℕ → ℕ → ℝ) (h : ℕ) (v : V) (M : Finset V) :
    Sv σ g h v M = Gs g h (if v ∈ M then some (U σ M (h + 1) (.root, v, v, 0)) else none) := by
  rw [Sv]
  split_ifs
  · rw [Gs]; simp only [ca_U]; rfl
  · rfl

theorem ca_le (b : Bool) {r : ℕ} (s : T d (r + 1)) : ca b s ≤ d + 1 := by
  rw [ca]; exact (card_filter_le _ _).trans (by simp)

theorem Gs_le {g : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ a ≤ d + 1, ∀ b ≤ d + 1, |g a b| ≤ B) (h : ℕ)
    (o : Option (T d (h + 1))) : |Gs g h o| ≤ B := by
  cases o with
  | none => simpa [Gs] using hB
  | some s => exact hg _ (ca_le _ _) _ (ca_le _ _)

/-- The mean in the tree. -/
theorem tree_one (ρ : ℝ) (g : ℕ → ℕ → ℝ) (h : ℕ) :
    ∑ s : T d (h + 2), w ρ (h + 2) .one s * Gs g h (s (.inl 0)) = ρ * Eb (d + 1) (ρ * oh d ρ h) g := by
  have h1 := sum_w_prod (d := d) ρ (h + 1) .one (fun c o => if c = .inl 0 then Gs g h o else 1)
  have e : ∀ s : T d (h + 2), ∏ c : Port d, (if c = .inl 0 then Gs g h (s c) else 1) =
      Gs g h (s (.inl 0)) := fun s => by rw [Fintype.prod_ite_eq']
  rw [sum_congr rfl fun s _ => by rw [← e s], h1,
    Fintype.prod_eq_single (.inl 0 : Port d) fun c hc => by
      rw [ite_eq_left (show dummy Kind.one c from hc), ite_eq_right hc]]
  rw [ite_eq_right (show ¬dummy Kind.one (.inl 0 : Port d) from fun h => h rfl)]
  simp only [ite_true]
  rw [show Gs g h (none : Option (T d (h + 1))) = 0 from rfl, mul_zero, zero_add, ← root_law]
  rfl

theorem tree_two (ρ : ℝ) (g : ℕ → ℕ → ℝ) (h : ℕ) :
    ∑ s : T d (h + 2), w ρ (h + 2) .two s * (Gs g h (s (.inl 0)) * Gs g h (s (.inr 0))) =
      (ρ * Eb (d + 1) (ρ * oh d ρ h) g) ^ 2 := by
  have h1 := sum_w_prod (d := d) ρ (h + 1) .two
    (fun c o => if c = .inl 0 ∨ c = .inr 0 then Gs g h o else 1)
  have e : ∀ F : Port d → ℝ, (∀ c, c ≠ .inl 0 → c ≠ .inr 0 → F c = 1) →
      ∏ c, F c = F (.inl 0) * F (.inr 0) := by
    intro F hF
    rw [Fintype.prod_sum_type, Fintype.prod_eq_single 0 fun i hi => hF _ (by simpa using hi) (by simp),
      Fintype.prod_eq_single 0 fun i hi => hF _ (by simp) (by simpa using hi)]
  have e1 : ∀ s : T d (h + 2), ∏ c : Port d, (if c = .inl 0 ∨ c = .inr 0 then Gs g h (s c) else 1) =
      Gs g h (s (.inl 0)) * Gs g h (s (.inr 0)) := fun s => by
    rw [e _ fun c h1 h2 => by simp [h1, h2]]; simp
  have v0 : ∀ k : Kind, k = .root → (1 - ρ) * Gs g h (none : Option (T d (h + 1))) +
      ρ * ∑ s' : T d (h + 1), w ρ (h + 1) k s' * Gs g h (some s') = ρ * Eb (d + 1) (ρ * oh d ρ h) g := by
    rintro k rfl
    rw [show Gs g h (none : Option (T d (h + 1))) = 0 from rfl, mul_zero, zero_add, ← root_law]
    rfl
  rw [sum_congr rfl fun s _ => by rw [← e1 s], h1, e]
  · rw [ite_eq_right (show ¬dummy Kind.two (.inl 0 : Port d) from fun h => h.1 rfl),
      ite_eq_right (show ¬dummy Kind.two (.inr 0 : Port d) from fun h => h.2 rfl)]
    simp only [true_or, or_true, ite_true]
    rw [v0 (kd .two (.inl 0 : Port d)) rfl, v0 (kd .two (.inr 0 : Port d)) rfl, sq]
  · intro c h1 h2
    rw [ite_eq_left (show dummy Kind.two c from ⟨h1, h2⟩), ite_eq_right (by simp [h1, h2])]

/-- Coincidences of two unfoldings. -/
noncomputable def Co2 (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) : ℝ :=
  ∑ v : V, ∑ v' : V, Ex ρ (coin σ ρ r (st2 v v'))

theorem Sv_mean (σ : Perm (V × Fin (d + 1))) {ρ B : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hB : 0 ≤ B)
    {g : ℕ → ℕ → ℝ} (hg : ∀ a ≤ d + 1, ∀ b ≤ d + 1, |g a b| ≤ B) (h : ℕ) (v : V) :
    |Ex ρ (Sv σ g h v) - ρ * Eb (d + 1) (ρ * oh d ρ h) g| ≤
      4 * B * Ex ρ (coin σ ρ (h + 2) (st1 v)) := by
  have e : ∀ M, Sv σ g h v M = Gs g h (U σ M (h + 2) (st1 v) (.inl 0)) := fun M => by
    rw [Sv_eq, U_st1]
  rw [← tree_one]
  exact local_mean σ (B := B) h0 h1 (h + 2) (st1 v) (Sv σ g h v) (fun s => Gs g h (s (.inl 0)))
    (fun M => by rw [e]; exact Gs_le hB hg h _) (fun s => Gs_le hB hg h _) fun M _ => e M

theorem Sv_mean_two (σ : Perm (V × Fin (d + 1))) {ρ B : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hB : 0 ≤ B)
    {g : ℕ → ℕ → ℝ} (hg : ∀ a ≤ d + 1, ∀ b ≤ d + 1, |g a b| ≤ B) (h : ℕ) (v v' : V) :
    |Ex ρ (fun M => Sv σ g h v M * Sv σ g h v' M) - (ρ * Eb (d + 1) (ρ * oh d ρ h) g) ^ 2| ≤
      4 * B ^ 2 * Ex ρ (coin σ ρ (h + 2) (st2 v v')) := by
  have e : ∀ M, Sv σ g h v M * Sv σ g h v' M = Gs g h (U σ M (h + 2) (st2 v v') (.inl 0)) *
      Gs g h (U σ M (h + 2) (st2 v v') (.inr 0)) := fun M => by
    have a1 : U σ M (h + 2) (st2 v v') (.inl 0) =
        if v ∈ M then some (U σ M (h + 1) (.root, v, v, 0)) else none := by
      rw [U_succ]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      exact and_iff_right fun h => h.1 rfl
    have a2 : U σ M (h + 2) (st2 v v') (.inr 0) =
        if v' ∈ M then some (U σ M (h + 1) (.root, v', v', 0)) else none := by
      rw [U_succ]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      exact and_iff_right fun h => h.2 rfl
    rw [Sv_eq, Sv_eq, a1, a2]
  have bd : ∀ o o' : Option (T d (h + 1)), |Gs g h o * Gs g h o'| ≤ B ^ 2 := fun o o' => by
    rw [abs_mul, sq]
    exact mul_le_mul (Gs_le hB hg h o) (Gs_le hB hg h o') (abs_nonneg _) hB
  rw [← tree_two]
  exact local_mean σ (B := B ^ 2) h0 h1 (h + 2) (st2 v v') _
    (fun s => Gs g h (s (.inl 0)) * Gs g h (s (.inr 0)))
    (fun M => by rw [e]; exact bd _ _) (fun s => bd _ _) fun M _ => e M

theorem sum_Sv (σ : Perm (V × Fin (d + 1))) (g : ℕ → ℕ → ℝ) (h : ℕ) (M : Finset V) :
    ∑ v ∈ M, g (al σ M h v) (be σ M h v) = ∑ v, Sv σ g h v M := by
  simp only [Sv]
  rw [sum_ite_mem, univ_inter]

/-- **Mean of a sum over the vertices.** -/
theorem stat_mean (σ : Perm (V × Fin (d + 1))) {ρ B : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hB : 0 ≤ B)
    {g : ℕ → ℕ → ℝ} (hg : ∀ a ≤ d + 1, ∀ b ≤ d + 1, |g a b| ≤ B) (h : ℕ) :
    |Ex ρ (fun M => ∑ v ∈ M, g (al σ M h v) (be σ M h v)) -
      Fintype.card V * ρ * Eb (d + 1) (ρ * oh d ρ h) g| ≤ 4 * B * Co σ ρ (h + 2) := by
  simp only [sum_Sv]
  rw [Ex_sum]
  have : Fintype.card V * ρ * Eb (d + 1) (ρ * oh d ρ h) g =
      ∑ _v : V, ρ * Eb (d + 1) (ρ * oh d ρ h) g := by
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [this, ← sum_sub_distrib, Co, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => Sv_mean σ h0 h1 hB hg h v)

theorem Eb_le {D : ℕ} {π B : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (hB : 0 ≤ B) {g : ℕ → ℕ → ℝ}
    (hg : ∀ a ≤ D, ∀ b ≤ D, |g a b| ≤ B) : |Eb D π g| ≤ B := by
  have b0 : ∀ i, 0 ≤ bin D π i := fun i => by
    have : 0 ≤ 1 - π := by linarith
    rw [bin]; positivity
  have b1 : ∑ i ∈ range (D + 1), bin D π i = 1 := by
    have := (add_pow π (1 - π) D).symm
    rw [add_sub_cancel, one_pow] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [bin]; ring
  rw [Eb]
  calc _ ≤ ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), bin D π i * bin D π j * B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (b0 i) (b0 j))]
        exact mul_le_mul_of_nonneg_left (hg i (by have := mem_range.mp hi; omega) j
          (by have := mem_range.mp hj; omega)) (mul_nonneg (b0 i) (b0 j))
    _ = B := by
        simp only [← sum_mul, ← mul_sum]
        rw [b1]; ring

theorem oh_mem {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : ∀ r, 0 ≤ oh d ρ r ∧ oh d ρ r ≤ 1
  | 0 => ⟨zero_le_one, le_rfl⟩
  | r + 1 => by
    obtain ⟨a, b⟩ := oh_mem h0 h1 r
    have c : 0 ≤ 1 - ρ * oh d ρ r := by nlinarith
    have e : 1 - ρ * oh d ρ r ≤ 1 := by nlinarith [mul_nonneg h0 a]
    rw [oh]
    constructor
    · linarith [pow_le_one₀ (n := d + 1) c e]
    · linarith [pow_nonneg c (d + 1)]

/-- **Law of large numbers.** -/
theorem stat_lln (σ : Perm (V × Fin (d + 1))) {ρ B η : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hB : 0 ≤ B)
    (hη : 0 < η) {g : ℕ → ℕ → ℝ} (hg : ∀ a ≤ d + 1, ∀ b ≤ d + 1, |g a b| ≤ B) (h : ℕ) :
    Ex ρ (fun M => |∑ v ∈ M, g (al σ M h v) (be σ M h v) -
      Fintype.card V * ρ * Eb (d + 1) (ρ * oh d ρ h) g|) ≤
      η + (4 * B ^ 2 * Co2 σ ρ (h + 2) + 8 * B ^ 2 * (Fintype.card V * ρ) * Co σ ρ (h + 2)) / η := by
  set E := Eb (d + 1) (ρ * oh d ρ h) g with hE
  set N := (Fintype.card V : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have co0 : 0 ≤ Co σ ρ (h + 2) := sum_nonneg fun v _ =>
    Ex_nonneg h0 h1 fun M => coin_nonneg h0 _ _ _
  have oh1 := oh_mem (d := d) h0 h1 h
  have EB : |E| ≤ B := Eb_le (mul_nonneg h0 oh1.1) (by nlinarith [oh1.1, oh1.2]) hB hg
  -- the second moment
  have m2 : Ex ρ (fun M => (∑ v, Sv σ g h v M - N * ρ * E) ^ 2) ≤
      4 * B ^ 2 * Co2 σ ρ (h + 2) + 8 * B ^ 2 * (N * ρ) * Co σ ρ (h + 2) := by
    have e1 : (fun M => (∑ v, Sv σ g h v M - N * ρ * E) ^ 2) = fun M =>
        (∑ v, ∑ v', Sv σ g h v M * Sv σ g h v' M) + ((-(2 * (N * ρ * E))) * (∑ v, Sv σ g h v M) +
          (N * ρ * E) ^ 2) := by
      funext M
      rw [← sum_mul_sum]; ring
    rw [e1, Ex_add, Ex_add, Ex_mul, Ex_const, Ex_sum]
    have a1 : ∑ v, Ex ρ (fun M => ∑ v', Sv σ g h v M * Sv σ g h v' M) ≤
        (N * ρ * E) ^ 2 + 4 * B ^ 2 * Co2 σ ρ (h + 2) := by
      have e2 : (N * ρ * E) ^ 2 = ∑ _v : V, ∑ _v' : V, (ρ * E) ^ 2 := by
        simp only [sum_const, card_univ, nsmul_eq_mul]; ring
      rw [e2, Co2, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      rw [Ex_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun v' _ => ?_
      have := (abs_le.mp (Sv_mean_two σ h0 h1 hB hg h v v')).2
      linarith
    have a2 := stat_mean σ h0 h1 hB hg h
    simp only [sum_Sv] at a2
    rw [← hE, ← hN] at a2
    set m := Ex ρ (fun M => ∑ v, Sv σ g h v M)
    have a3 : -(2 * (N * ρ * E)) * (m - N * ρ * E) ≤ 2 * (N * ρ * B) * (4 * B * Co σ ρ (h + 2)) := by
      calc _ ≤ |-(2 * (N * ρ * E)) * (m - N * ρ * E)| := le_abs_self _
        _ = 2 * (N * ρ * |E|) * |m - N * ρ * E| := by
            rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_of_nonneg (mul_nonneg N0 h0)]
        _ ≤ _ := by gcongr
    nlinarith
  simp only [sum_Sv]
  have pt : ∀ x : ℝ, |x| ≤ η + 1 / η * x ^ 2 := by
    intro x
    have h3 : 0 ≤ (|x| - η) ^ 2 / η := by positivity
    have h4 : (|x| - η) ^ 2 / η = 1 / η * x ^ 2 + η - 2 * |x| := by
      rw [← sq_abs x]; field_simp; ring
    linarith [abs_nonneg x]
  refine (Ex_mono h0 h1 fun M => pt _).trans ?_
  rw [Ex_add, Ex_const, Ex_mul]
  have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ 1 / η)
  have e : 1 / η * (4 * B ^ 2 * Co2 σ ρ (h + 2) + 8 * B ^ 2 * (N * ρ) * Co σ ρ (h + 2)) =
      (4 * B ^ 2 * Co2 σ ρ (h + 2) + 8 * B ^ 2 * (N * ρ) * Co σ ρ (h + 2)) / η := by ring
  linarith

end
end CubeCount
