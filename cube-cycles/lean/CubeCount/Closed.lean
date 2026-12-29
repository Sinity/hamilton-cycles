import CubeCount.Coincide
import CubeCount.Trace

/-! # Counting coincidences by closed walks

`cR σ α β` is the number of pairs of walks of lengths `α`, `β` from a common vertex that start
differently, end at the same vertex and have no other vertex in common. `sum_redW_one`,
`sum_redW_two`: the mean number of coincidences, summed over the starting vertices. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} {d : ℕ}

/-- The other half of an edge. -/
def io (σ : Perm (V × Fin (d + 1))) (h : V × Port d) : V × Port d :=
  match h with
  | (v, .inl i) => ((σ (v, i)).1, .inr (σ (v, i)).2)
  | (v, .inr j) => ((σ⁻¹ (v, j)).1, .inl (σ⁻¹ (v, j)).2)

theorem io_io (σ : Perm (V × Fin (d + 1))) (h : V × Port d) : io σ (io σ h) = h := by
  obtain ⟨v, c⟩ := h
  cases c with
  | inl i =>
    have : σ⁻¹ ((σ (v, i)).1, (σ (v, i)).2) = (v, i) := inv_ap σ (v, i)
    simp only [io, this]
  | inr j =>
    have : σ ((σ⁻¹ (v, j)).1, (σ⁻¹ (v, j)).2) = (v, j) := ap_inv σ (v, j)
    simp only [io, this]

theorem io_injective (σ : Perm (V × Fin (d + 1))) : Function.Injective (io σ) := fun h h' e => by
  rw [← io_io σ h, e, io_io]

/-- The port that is really used. -/
def rp : St V d → Port d → Port d
  | (.inn, _, _, j), .inr i => .inr (swap (Fin.last d) j i)
  | (.out, _, _, j), .inl i => .inl (swap (Fin.last d) j i)
  | _, c => c

theorem rp_injective (x : St V d) : Function.Injective (rp x) := by
  obtain ⟨k, v, v', j⟩ := x
  intro c c' h
  cases k <;> cases c <;> cases c' <;> simp_all [rp]

/-- The states after at least one vertex. -/
def Real' (x : St V d) : Prop := x.1 = .root ∨ x.1 = .inn ∨ x.1 = .out

theorem nx_real (σ : Perm (V × Fin (d + 1))) (x : St V d) (c : Port d) : Real' (nx σ x c) := by
  obtain ⟨k, v, v', j⟩ := x
  cases k <;> cases c <;> simp [Real', nx]

/-- After the first step the kind of the start does not matter. -/
theorem nx_rp (σ : Perm (V × Fin (d + 1))) {x : St V d} (hx : Real' x) (c : Port d) :
    nx σ x c = nx σ (.root, vx x, vx x, 0) (rp x c) := by
  obtain ⟨k, v, v', j⟩ := x
  rcases hx with h | h | h <;> simp only at h <;> subst h <;> cases c <;> rfl

theorem vx_nx_root (σ : Perm (V × Fin (d + 1))) (v v' : V) (j : Fin (d + 1)) (c : Port d) :
    vx (nx σ (.root, v, v', j) c) = (io σ (v, c)).1 := by
  cases c <;> rfl

/-- The walk without its first restriction. -/
def fix (x : St V d) : List (Port d) → List (Port d)
  | [] => []
  | c :: l => rp x c :: l

theorem fix_injective (x : St V d) : Function.Injective (fix x) := by
  intro l l' h
  cases l <;> cases l' <;> simp_all [fix]
  exact rp_injective x h.1

theorem fix_length (x : St V d) (l : List (Port d)) : (fix x l).length = l.length := by
  cases l <;> rfl

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem endv_fix (σ : Perm (V × Fin (d + 1))) {x : St V d} (hx : Real' x) (l : List (Port d)) :
    endv σ (.root, vx x, vx x, 0) (fix x l) = endv σ x l := by
  cases l with
  | nil => rfl
  | cons c l => rw [fix, endv_cons, endv_cons, ← nx_rp σ hx]

theorem nd_fix (σ : Perm (V × Fin (d + 1))) {x : St V d} (hx : Real' x) {l : List (Port d)}
    (h : nd σ x l) : nd σ (.root, vx x, vx x, 0) (fix x l) := by
  cases l with
  | nil => trivial
  | cons c l => exact ⟨fun h => h, by rw [← nx_rp σ hx]; exact h.2⟩

/-- Number of edges between two vertices. -/
def Hm (σ : Perm (V × Fin (d + 1))) : Matrix V V ℝ :=
  Matrix.of fun v u => (#{c : Port d | (io σ (v, c)).1 = u} : ℝ)

theorem Hm_nonneg (σ : Perm (V × Fin (d + 1))) (v u : V) : 0 ≤ Hm σ v u := by
  rw [Hm, Matrix.of_apply]; positivity

theorem Hm_symm (σ : Perm (V × Fin (d + 1))) (v u : V) : Hm σ v u = Hm σ u v := by
  rw [Hm, Matrix.of_apply, Matrix.of_apply]
  congr 1
  refine card_nbij' (fun c => (io σ (v, c)).2) (fun c => (io σ (u, c)).2) ?_ ?_ ?_ ?_
  · intro c hc
    have h : (io σ (v, c)).1 = u := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [show (u, (io σ (v, c)).2) = io σ (v, c) from Prod.ext h.symm rfl, io_io]
  · intro c hc
    have h : (io σ (u, c)).1 = v := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [show (v, (io σ (u, c)).2) = io σ (u, c) from Prod.ext h.symm rfl, io_io]
  · intro c hc
    have h : (io σ (v, c)).1 = u := (mem_filter.mp hc).2
    change (io σ (u, (io σ (v, c)).2)).2 = c
    rw [show (u, (io σ (v, c)).2) = io σ (v, c) from Prod.ext h.symm rfl, io_io]
  · intro c hc
    have h : (io σ (u, c)).1 = v := (mem_filter.mp hc).2
    change (io σ (v, (io σ (u, c)).2)).2 = c
    rw [show (v, (io σ (u, c)).2) = io σ (u, c) from Prod.ext h.symm rfl, io_io]

theorem Hm_mul (σ : Perm (V × Fin (d + 1))) (F : V → ℝ) (v : V) :
    ∑ u, Hm σ v u * F u = ∑ c : Port d, F (io σ (v, c)).1 := by
  have h : ∀ u, Hm σ v u * F u = ∑ c : Port d, if (io σ (v, c)).1 = u then F u else 0 := fun u => by
    rw [Hm, Matrix.of_apply, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl fun u _ => h u, sum_comm]
  simp

theorem Hm_row (σ : Perm (V × Fin (d + 1))) (v : V) : ∑ u, Hm σ v u = 2 * (d + 1) := by
  have := Hm_mul σ (fun _ => 1) v
  simp only [mul_one, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]; push_cast; ring

/-- The lists of length `m`. -/
def wl (d m : ℕ) : Finset (List (Port d)) :=
  univ.image (List.ofFn : (Fin m → Port d) → List (Port d))

theorem mem_wl {m : ℕ} {l : List (Port d)} : l ∈ wl d m ↔ l.length = m := by
  simp only [wl, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; rw [List.length_ofFn]
  · rintro rfl; exact ⟨l.get, List.ofFn_get l⟩

theorem sum_wls (r : ℕ) (F : List (Port d) → ℝ) :
    ∑ l ∈ wls d r, F l = ∑ m ∈ range (r + 1), ∑ l ∈ wl d m, F l := by
  rw [wls]
  refine sum_biUnion fun m _ m' _ h => ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro l h1 h2
  exact h ((mem_wl.mp h1).symm.trans (mem_wl.mp h2))

theorem sum_wl_succ (m : ℕ) (F : List (Port d) → ℝ) :
    ∑ l ∈ wl d (m + 1), F l = ∑ c : Port d, ∑ l ∈ wl d m, F (c :: l) := by
  rw [← sum_product']
  refine (sum_nbij' (fun p : Port d × List (Port d) => p.1 :: p.2)
    (fun l => (l.headD (.inl 0), l.tail)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    exact mem_wl.mpr (by simpa using mem_wl.mp (mem_product.mp hp).2)
  · intro l hl
    have := mem_wl.mp hl
    exact mem_product.mpr ⟨mem_univ _, mem_wl.mpr (by simp [this])⟩
  · intro p _; rfl
  · intro l hl
    have := mem_wl.mp hl
    cases l with
    | nil => simp at this
    | cons c l => rfl
  · intro p _; rfl

open Classical in
/-- Walks of a given length. -/
theorem sum_walks (σ : Perm (V × Fin (d + 1))) {F : V → ℝ} (hF : ∀ v, 0 ≤ F v) : ∀ (m : ℕ)
    {x : St V d}, Real' x → ∑ l ∈ wl d m, (if nd σ x l then F (endv σ x l) else 0) ≤
      ∑ u, (Hm σ ^ m) (vx x) u * F u
  | 0, x, _ => by
    have : wl d 0 = {[]} := by ext l; rw [mem_wl, mem_singleton, List.length_eq_zero_iff]
    rw [this, sum_singleton, pow_zero]
    simp [Matrix.one_apply, nd, endv]
  | m + 1, x, hx => by
    rw [sum_wl_succ]
    have h1 : ∀ c : Port d, ∑ l ∈ wl d m, (if nd σ x (c :: l) then F (endv σ x (c :: l)) else 0) ≤
        ∑ u, (Hm σ ^ m) (io σ (vx x, rp x c)).1 u * F u := by
      intro c
      have h2 := sum_walks σ hF m (nx_real σ x c)
      have h3 : vx (nx σ x c) = (io σ (vx x, rp x c)).1 := by rw [nx_rp σ hx, vx_nx_root]
      rw [h3] at h2
      refine le_trans (sum_le_sum fun l _ => ?_) h2
      by_cases h : nd σ x (c :: l)
      · rw [ite_eq_left h, ite_eq_left h.2, endv_cons]
      · rw [ite_eq_right h]
        split_ifs
        · exact hF _
        · exact le_rfl
    refine (sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
    rw [Fintype.sum_bijective (rp x) (Finite.injective_iff_bijective.mp (rp_injective x))
      (fun c => ∑ u, (Hm σ ^ m) (io σ (vx x, rp x c)).1 u * F u)
      (fun c => ∑ u, (Hm σ ^ m) (io σ (vx x, c)).1 u * F u) fun c => rfl,
      ← Hm_mul σ (fun y => ∑ u, (Hm σ ^ m) y u * F u) (vx x)]
    simp only [pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun y _ => by ring

theorem Hm_pow_sum (σ : Perm (V × Fin (d + 1))) (F : V → ℝ) (m : ℕ) :
    ∑ v, ∑ u, (Hm σ ^ m) v u * F u = (2 * (d + 1)) ^ m * ∑ u, F u := by
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ' (2 * ((d : ℝ) + 1)), mul_assoc, ← ih, mul_sum]
    have h1 : ∀ v, ∑ u, (Hm σ ^ (m + 1)) v u * F u =
        ∑ y, Hm σ v y * ∑ u, (Hm σ ^ m) y u * F u := fun v => by
      simp only [pow_succ', Matrix.mul_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl fun v _ => h1 v, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, sum_congr rfl fun v _ => Hm_symm σ v y, Hm_row]

theorem prl_fix (x : St V d) (l : List (Port d)) : prl (fix x l) = (prl l).map (fix x) := by
  cases l with
  | nil => rfl
  | cons c l =>
    simp only [fix, prl, List.map_cons, List.map_map]
    rfl

theorem endv_append (σ : Perm (V × Fin (d + 1))) (x : St V d) (g l : List (Port d)) :
    endv σ x (g ++ l) = endv σ (g.foldl (nx σ) x) l := by
  rw [endv, endv, List.foldl_append]

theorem nd_append (σ : Perm (V × Fin (d + 1))) : ∀ (x : St V d) (g l : List (Port d)),
    nd σ x (g ++ l) ↔ nd σ x g ∧ nd σ (g.foldl (nx σ) x) l
  | _, [], _ => by simp [nd]
  | x, c :: g, l => by
    change (¬dummy x.1 c ∧ nd σ (nx σ x c) (g ++ l)) ↔ (¬dummy x.1 c ∧ nd σ (nx σ x c) g) ∧ _
    rw [nd_append σ _ g l, and_assoc]; rfl

theorem foldl_real (σ : Perm (V × Fin (d + 1))) : ∀ (x : St V d) (g : List (Port d)),
    Real' x ∨ g ≠ [] → Real' (g.foldl (nx σ) x)
  | _, [], h => h.resolve_right fun h => h rfl
  | x, c :: g, _ => foldl_real σ _ g (Or.inl (nx_real σ x c))

/-- Two walks from `v` that start differently and meet only at their end. -/
def CR (σ : Perm (V × Fin (d + 1))) (v : V) (a b : List (Port d)) : Prop :=
  b ≠ [] ∧ (a = [] ∨ a.head? ≠ b.head?) ∧ nd σ (.root, v, v, 0) a ∧ nd σ (.root, v, v, 0) b ∧
    endv σ (.root, v, v, 0) a = endv σ (.root, v, v, 0) b ∧ (v :: ((prl a).map (endv σ (.root, v, v, 0)) ++
      (prl b).dropLast.map (endv σ (.root, v, v, 0)))).Nodup

open Classical in
/-- The number of these pairs. -/
noncomputable def cR (σ : Perm (V × Fin (d + 1))) (α β : ℕ) : ℝ :=
  ∑ v, (#{p ∈ wl d α ×ˢ wl d β | CR σ v p.1 p.2} : ℝ)

/-- The part after the common walk. -/
theorem CR_of_Red (σ : Perm (V × Fin (d + 1))) {x : St V d} {g a b : List (Port d)}
    (h : Red σ x g a b) (hg : g ≠ []) :
    CR σ (endv σ x g) (fix (g.foldl (nx σ) x) a) (fix (g.foldl (nx σ) x) b) := by
  obtain ⟨h1, h2, _, n1, n2, h3, h4⟩ := h
  set u := g.foldl (nx σ) x with hu
  have hr : Real' u := foldl_real σ x g (Or.inr hg)
  have e0 : endv σ x g = vx u := rfl
  rw [e0]
  refine ⟨fun e => h1 ?_, ?_, nd_fix σ hr ((nd_append σ x g a).mp n1).2,
    nd_fix σ hr ((nd_append σ x g b).mp n2).2, ?_, ?_⟩
  · cases b with
    | nil => rfl
    | cons c l => simp [fix] at e
  · rcases h2 with rfl | h2
    · exact Or.inl rfl
    · right
      cases a <;> cases b <;> simp_all [fix]
      exact fun e => h2 (rp_injective u e)
  · rw [endv_fix σ hr, endv_fix σ hr, ← endv_append, ← endv_append]; exact h3
  · refine h4.sublist ?_
    rw [prl_fix, prl_fix, ← List.map_dropLast, List.map_map, List.map_map]
    have e1 : endv σ (.root, vx u, vx u, 0) ∘ fix u = fun l => endv σ x (g ++ l) := by
      funext l
      rw [Function.comp_apply, endv_fix σ hr, endv_append]
    rw [e1, plist, List.map_append, List.map_append, List.map_map, List.map_map]
    have e2 : [vx u].Sublist ((prl g).map (endv σ x)) := by
      rw [List.singleton_sublist]
      exact List.mem_map.mpr ⟨g, mem_prl.mpr ⟨hg, List.prefix_refl g⟩, rfl⟩
    exact e2.append (List.Sublist.refl _)

open Classical in
/-- Weight of the pairs of walks that separate at `u`. -/
noncomputable def Kw (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) (u : V) : ℝ :=
  ∑ p ∈ wls d r ×ˢ wls d r, if CR σ u p.1 p.2 then ρ ^ (p.1.length + p.2.length - 1) else 0

theorem Kw_nonneg (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) (u : V) :
    0 ≤ Kw σ ρ r u := sum_nonneg fun p _ => by
  split_ifs
  · positivity
  · exact le_rfl

theorem sum_Kw (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) : ∑ u, Kw σ ρ r u =
    ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β := by
  classical
  have h1 : ∀ u, Kw σ ρ r u = ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1),
      ρ ^ (α + β - 1) * (#{p ∈ wl d α ×ˢ wl d β | CR σ u p.1 p.2} : ℝ) := by
    intro u
    rw [Kw, sum_product, sum_wls]
    refine sum_congr rfl fun α _ => ?_
    have : ∀ a ∈ wl d α, ∑ b ∈ wls d r, (if CR σ u a b then ρ ^ (a.length + b.length - 1) else 0) =
        ∑ β ∈ range (r + 1), ∑ b ∈ wl d β, if CR σ u a b then ρ ^ (α + β - 1) else 0 := by
      intro a ha
      rw [sum_wls]
      refine sum_congr rfl fun β _ => sum_congr rfl fun b hb => ?_
      rw [mem_wl.mp ha, mem_wl.mp hb]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl fun u _ => h1 u, sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [cR, mul_sum]

open Classical in
/-- Pairs that separate after the start. -/
theorem redW_part (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) (x : St V d) :
    ∑ t ∈ wls d r ×ˢ (wls d r ×ˢ wls d r), (if Red σ x t.1 t.2.1 t.2.2 ∧ t.1 ≠ [] then
      ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) else 0) ≤
    ∑ c : Port d, if dummy x.1 c then 0 else ρ * ∑ l ∈ wls d r,
      ρ ^ l.length * if nd σ (nx σ x c) l then Kw σ ρ r (endv σ (nx σ x c) l) else 0 := by
  set Rt : Port d × List (Port d) × List (Port d) × List (Port d) → ℝ := fun s =>
    if dummy x.1 s.1 then 0 else ρ * (ρ ^ s.2.1.length * if nd σ (nx σ x s.1) s.2.1 then
      (if CR σ (endv σ (nx σ x s.1) s.2.1) s.2.2.1 s.2.2.2 then
        ρ ^ (s.2.2.1.length + s.2.2.2.length - 1) else 0) else 0) with hRt
  have Rt0 : ∀ s, 0 ≤ Rt s := fun s => by
    simp only [hRt]
    split_ifs <;> positivity
  have e : (∑ c : Port d, if dummy x.1 c then 0 else ρ * ∑ l ∈ wls d r,
      ρ ^ l.length * if nd σ (nx σ x c) l then Kw σ ρ r (endv σ (nx σ x c) l) else 0) =
      ∑ s ∈ (univ : Finset (Port d)) ×ˢ (wls d r ×ˢ (wls d r ×ˢ wls d r)), Rt s := by
    rw [sum_product]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : dummy x.1 c
    · simp [hRt, hc]
    · simp only [hRt, hc, ite_false]
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases hn : nd σ (nx σ x c) l
      · simp only [hn, ite_true, Kw, mul_sum]
      · simp [hn]
  rw [e, ← sum_filter]
  refine sum_le_sum_of_injOn (fun t => (t.1.headD (.inl 0), t.1.tail,
    fix (t.1.foldl (nx σ) x) t.2.1, fix (t.1.foldl (nx σ) x) t.2.2)) ?_ ?_ ?_ ?_
  · intro t ht t' ht' h
    obtain ⟨_, _, hg⟩ := mem_filter.mp ht
    obtain ⟨_, _, hg'⟩ := mem_filter.mp ht'
    obtain ⟨g, a, b⟩ := t
    obtain ⟨g', a', b'⟩ := t'
    simp only [Prod.mk.injEq] at h hg hg'
    obtain ⟨k1, k2, k3, k4⟩ := h
    have k5 : g = g' := by
      cases g with
      | nil => exact absurd rfl hg
      | cons c l => cases g' with
        | nil => exact absurd rfl hg'
        | cons c' l' => simp only [List.headD_cons, List.tail_cons] at k1 k2; rw [k1, k2]
    subst k5
    rw [fix_injective _ k3, fix_injective _ k4]
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨h1, _, _⟩ := mem_filter.mp ht
    obtain ⟨h2, h3⟩ := mem_product.mp h1
    obtain ⟨h4, h5⟩ := mem_product.mp h3
    refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_wls.mpr ?_, mem_product.mpr
      ⟨mem_wls.mpr ?_, mem_wls.mpr ?_⟩⟩⟩
    · have := mem_wls.mp h2; simp only [List.length_tail]; omega
    · rw [fix_length]; exact mem_wls.mp h4
    · rw [fix_length]; exact mem_wls.mp h5
  · intro t ht
    obtain ⟨_, hR, hg⟩ := mem_filter.mp ht
    obtain ⟨g, a, b⟩ := t
    simp only at hR hg ⊢
    have hC := CR_of_Red σ hR hg
    have hn := ((nd_append σ x g a).mp hR.2.2.2.1).1
    cases g with
    | nil => exact absurd rfl hg
    | cons c l =>
      have hb : 0 < b.length := List.length_pos_iff.mpr hR.1
      rw [endv_cons] at hC
      simp only [hRt, List.headD_cons, List.tail_cons, fix_length]
      rw [ite_eq_right hn.1, ite_eq_left hn.2, ite_eq_left hC]
      refine le_of_eq ?_
      rw [← pow_add, ← pow_succ']
      congr 1
      simp only [List.length_cons]; omega
  · intro s _ _; exact Rt0 s

/-- **Coincidences, one start.** -/
theorem sum_redW_one (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) :
    ∑ v, redW σ ρ r (.one, v, v, 0) ≤ ρ * ((∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) *
      ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β) := by
  classical
  have h1 : ∀ v, redW σ ρ r (.one, v, v, 0) ≤ ρ * ∑ m ∈ range (r + 1), ρ ^ m *
      ∑ u, (Hm σ ^ m) v u * Kw σ ρ r u := by
    intro v
    have h2 := redW_part σ h0 r (.one, v, v, 0)
    have h3 : redW σ ρ r (.one, v, v, 0) = ∑ t ∈ wls d r ×ˢ (wls d r ×ˢ wls d r),
        (if Red σ (.one, v, v, 0) t.1 t.2.1 t.2.2 ∧ t.1 ≠ [] then
          ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) else 0) := by
      refine sum_congr rfl fun t _ => ?_
      by_cases hR : Red σ (.one, v, v, 0) t.1 t.2.1 t.2.2
      · have : t.1 ≠ [] := by
          intro hg
          obtain ⟨g, a, b⟩ := t
          simp only at hR hg
          subst hg
          obtain ⟨k1, k2, k3, k4, k5, _⟩ := hR
          cases a with
          | nil => exact k3 rfl
          | cons c l => cases b with
            | nil => exact k1 rfl
            | cons c' l' =>
              have e1 : c = .inl 0 := not_not.mp k4.1
              have e2 : c' = .inl 0 := not_not.mp k5.1
              simp [e1, e2] at k2
        rw [ite_eq_left hR, ite_eq_left ⟨hR, this⟩]
      · rw [ite_eq_right hR, ite_eq_right fun h => hR h.1]
    rw [h3]
    refine h2.trans ?_
    rw [Finset.sum_eq_single_of_mem (Sum.inl 0) (mem_univ _) (fun c _ hc =>
      ite_eq_left (show dummy Kind.one c from hc)), ite_eq_right (show ¬dummy Kind.one (Sum.inl 0 : Port d) from fun h => h rfl), sum_wls]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) h0
    have h4 := sum_walks σ (Kw_nonneg σ h0 r) m (x := nx σ (.one, v, v, 0) (.inl 0))
      (nx_real σ _ _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (pow_nonneg h0 m))
    rw [mul_sum]
    exact sum_congr rfl fun l hl => by rw [mem_wl.mp hl]
  refine (sum_le_sum fun v _ => h1 v).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm, sum_mul]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, Hm_pow_sum, sum_Kw, mul_pow (2 * ((d : ℝ) + 1)) ρ m]
  ring

open Classical in
/-- Pairs that separate at the start. -/
noncomputable def meet (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) (v v' : V) : ℝ :=
  ∑ a ∈ wls d r, ∑ b ∈ wls d r, if nd σ (.root, v, v, 0) a ∧ nd σ (.root, v', v', 0) b ∧
    endv σ (.root, v, v, 0) a = endv σ (.root, v', v', 0) b then ρ ^ (a.length + b.length) else 0

theorem sum_meet (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) :
    ∑ v, ∑ v', meet σ ρ r v v' ≤
      Fintype.card V * (∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) ^ 2 := by
  classical
  let G : V → V → ℝ := fun v z => ∑ a ∈ wls d r, ρ ^ a.length *
    (if nd σ (.root, v, v, 0) a then (if endv σ (.root, v, v, 0) a = z then 1 else 0) else 0)
  have e1 : ∀ v v', meet σ ρ r v v' = ∑ z, G v z * G v' z := by
    intro v v'
    have h1 : ∀ z, G v z * G v' z = ∑ a ∈ wls d r, ∑ b ∈ wls d r,
        (ρ ^ a.length * (if nd σ (.root, v, v, 0) a then
          (if endv σ (.root, v, v, 0) a = z then 1 else 0) else 0)) *
        (ρ ^ b.length * (if nd σ (.root, v', v', 0) b then
          (if endv σ (.root, v', v', 0) b = z then 1 else 0) else 0)) := fun z => sum_mul_sum _ _ _ _
    rw [sum_congr rfl fun z _ => h1 z, sum_comm, meet]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha : nd σ (.root, v, v, 0) a
    · by_cases hb : nd σ (.root, v', v', 0) b
      · simp only [ha, hb, true_and, ite_true]
        rw [Fintype.sum_eq_single (endv σ (.root, v, v, 0) a) fun z hz => by simp [hz.symm]]
        by_cases h : endv σ (.root, v, v, 0) a = endv σ (.root, v', v', 0) b
        · simp [h, pow_add]
        · simp [h, Ne.symm h]
      · simp [hb]
    · simp [ha]
  have G0 : ∀ v z, 0 ≤ G v z := fun v z => sum_nonneg fun a _ => by
    split_ifs <;> positivity
  have e2 : ∀ z, ∑ v, G v z ≤ ∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l := by
    intro z
    have h2 : ∀ v, G v z ≤ ∑ m ∈ range (r + 1), ρ ^ m *
        ∑ u, (Hm σ ^ m) v u * if u = z then 1 else 0 := by
      intro v
      simp only [G]
      rw [sum_wls]
      refine sum_le_sum fun m _ => ?_
      have h3 := sum_walks σ (F := fun u => if u = z then (1 : ℝ) else 0)
        (fun u => by split_ifs <;> simp) m (x := (.root, v, v, 0)) (Or.inl rfl)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (pow_nonneg h0 m))
      rw [mul_sum]
      exact sum_congr rfl fun l hl => by rw [mem_wl.mp hl]
    refine (sum_le_sum fun v _ => h2 v).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sum, Hm_pow_sum, mul_pow (2 * ((d : ℝ) + 1)) ρ m]
    simp [mul_comm]
  have e3 : ∑ v, ∑ v', meet σ ρ r v v' = ∑ z, (∑ v, G v z) ^ 2 := by
    simp only [e1]
    have : ∀ v, ∑ v', ∑ z, G v z * G v' z = ∑ z, G v z * ∑ v', G v' z := fun v => by
      rw [sum_comm]; simp only [mul_sum]
    rw [sum_congr rfl fun v _ => this v, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, sq]
  rw [e3, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z _ => pow_le_pow_left₀ (sum_nonneg fun v _ => G0 v z) (e2 z) 2

/-- **Coincidences, two starts.** -/
theorem sum_redW_two (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) :
    ∑ v, ∑ v', redW σ ρ r (.two, v, v', 0) ≤ 2 * Fintype.card V * ρ *
      ((∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) *
        (∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β) +
      (∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) ^ 2) := by
  classical
  set S1 := ∑ l ∈ range (r + 1), (2 * ((d : ℝ) + 1) * ρ) ^ l with hS1
  set S2 := ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β with hS2
  let W : V → ℝ := fun v => ∑ m ∈ range (r + 1), ρ ^ m * ∑ u, (Hm σ ^ m) v u * Kw σ ρ r u
  have sW : ∑ v, W v = S1 * S2 := by
    simp only [W]
    rw [sum_comm, hS1, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sum, Hm_pow_sum, sum_Kw, mul_pow (2 * ((d : ℝ) + 1)) ρ m]
    ring
  have h1 : ∀ v v', redW σ ρ r (.two, v, v', 0) ≤ ρ * (W v + W v') +
      ρ * (meet σ ρ r v v' + meet σ ρ r v' v) := by
    intro v v'
    have h2 := redW_part σ h0 r (.two, v, v', 0)
    have h3 : redW σ ρ r (.two, v, v', 0) = (∑ t ∈ wls d r ×ˢ (wls d r ×ˢ wls d r),
        (if Red σ (.two, v, v', 0) t.1 t.2.1 t.2.2 ∧ t.1 ≠ [] then
          ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) else 0)) +
        ∑ p ∈ wls d r ×ˢ wls d r, (if Red σ (.two, v, v', 0) [] p.1 p.2 then
          ρ ^ (p.1.length + p.2.length - 1) else 0) := by
      have nilm : ([] : List (Port d)) ∈ wls d r := mem_wls.mpr (by simp)
      have h4 : ∑ p ∈ wls d r ×ˢ wls d r, (if Red σ (.two, v, v', 0) [] p.1 p.2 then
          ρ ^ (p.1.length + p.2.length - 1) else 0) = ∑ t ∈ wls d r ×ˢ (wls d r ×ˢ wls d r),
          (if Red σ (.two, v, v', 0) t.1 t.2.1 t.2.2 ∧ t.1 = [] then
          ρ ^ (t.1.length + t.2.1.length + t.2.2.length - 1) else 0) := by
        rw [sum_product (s := wls d r) (t := wls d r ×ˢ wls d r), sum_eq_single_of_mem [] nilm]
        · refine sum_congr rfl fun p _ => ?_
          simp
        · intro g _ hg
          exact sum_eq_zero fun p _ => ite_eq_right fun h => hg h.2
      rw [h4, ← sum_add_distrib, redW]
      refine sum_congr rfl fun t _ => ?_
      by_cases hR : Red σ (.two, v, v', 0) t.1 t.2.1 t.2.2 <;> by_cases hg : t.1 = [] <;> simp [hR, hg]
    rw [h3]
    refine add_le_add (h2.trans ?_) ?_
    · -- after the start
      have h4 : ∀ (u : V) (c : Port d), nx σ (.two, v, v', 0) c = (.root, u, u, 0) →
          ρ * ∑ l ∈ wls d r, ρ ^ l.length * (if nd σ (nx σ (.two, v, v', 0) c) l then
            Kw σ ρ r (endv σ (nx σ (.two, v, v', 0) c) l) else 0) ≤ ρ * W u := by
        intro u c hc
        rw [hc, sum_wls]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) h0
        have h4 := sum_walks σ (Kw_nonneg σ h0 r) m (x := (.root, u, u, 0)) (Or.inl rfl)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (pow_nonneg h0 m))
        rw [mul_sum]
        exact sum_congr rfl fun l hl => by rw [mem_wl.mp hl]
      have W0 : ∀ u, 0 ≤ W u := fun u => sum_nonneg fun m _ => mul_nonneg (pow_nonneg h0 _)
        (sum_nonneg fun z _ => mul_nonneg (by
          have : ∀ m v u, 0 ≤ (Hm σ ^ m) v u := by
            intro m
            induction m with
            | zero => intro v u; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
            | succ m ih =>
              intro v u
              rw [pow_succ, Matrix.mul_apply]
              exact sum_nonneg fun k _ => mul_nonneg (ih v k) (Hm_nonneg σ k u)
          exact this m u z) (Kw_nonneg σ h0 r z))
      have h5 : ∀ c : Port d, (if dummy (Kind.two, v, v', (0 : Fin (d + 1))).1 c then 0 else
          ρ * ∑ l ∈ wls d r, ρ ^ l.length * (if nd σ (nx σ (.two, v, v', 0) c) l then
            Kw σ ρ r (endv σ (nx σ (.two, v, v', 0) c) l) else 0)) ≤
          (if c = .inl 0 then ρ * W v else 0) + if c = .inr 0 then ρ * W v' else 0 := by
        intro c
        by_cases c1 : c = .inl 0
        · subst c1
          rw [ite_eq_right (show ¬dummy Kind.two (Sum.inl 0 : Port d) from fun h => h.1 rfl)]
          simpa using h4 v (.inl 0) rfl
        · by_cases c2 : c = .inr 0
          · subst c2
            rw [ite_eq_right (show ¬dummy Kind.two (Sum.inr 0 : Port d) from fun h => h.2 rfl)]
            simpa using h4 v' (.inr 0) rfl
          · rw [ite_eq_left (show dummy Kind.two c from ⟨c1, c2⟩)]
            simp [c1, c2]
      refine (sum_le_sum fun c _ => h5 c).trans (le_of_eq ?_)
      rw [sum_add_distrib]
      simp [mul_add]
    · -- at the start
      let st : Bool → V × V := fun s => if s then (v, v') else (v', v)
      let Rt : Bool × List (Port d) × List (Port d) → ℝ := fun s =>
        ρ * if nd σ (.root, (st s.1).1, (st s.1).1, 0) s.2.1 ∧
          nd σ (.root, (st s.1).2, (st s.1).2, 0) s.2.2 ∧
          endv σ (.root, (st s.1).1, (st s.1).1, 0) s.2.1 =
            endv σ (.root, (st s.1).2, (st s.1).2, 0) s.2.2 then
          ρ ^ (s.2.1.length + s.2.2.length) else 0
      have Rt0 : ∀ s, 0 ≤ Rt s := fun s => by
        simp only [Rt]
        split_ifs <;> positivity
      have e : ρ * (meet σ ρ r v v' + meet σ ρ r v' v) =
          ∑ s ∈ (univ : Finset Bool) ×ˢ (wls d r ×ˢ wls d r), Rt s := by
        rw [sum_product, Fintype.sum_bool, sum_product, sum_product, mul_add, meet, meet]
        simp only [Rt, st, mul_sum, ite_true, Bool.false_eq_true, ite_false]
      rw [e, ← sum_filter]
      have shape : ∀ p ∈ (wls d r ×ˢ wls d r).filter fun p => Red σ (.two, v, v', 0) [] p.1 p.2,
          ∃ (s : Bool) (a b : List (Port d)), p = (if s then (.inl 0 :: a, .inr 0 :: b) else
            (.inr 0 :: a, .inl 0 :: b)) := by
        intro p hp
        obtain ⟨_, k1, k2, k3, k4, k5, _⟩ := mem_filter.mp hp
        obtain ⟨a, b⟩ := p
        simp only at k1 k2 k3 k4 k5
        cases a with
        | nil => exact absurd rfl k3
        | cons c a => cases b with
          | nil => exact absurd rfl k1
          | cons c' b =>
            have e1 : c = .inl 0 ∨ c = .inr 0 := by
              by_contra h; push Not at h; exact k4.1 h
            have e2 : c' = .inl 0 ∨ c' = .inr 0 := by
              by_contra h; push Not at h; exact k5.1 h
            rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
            · simp at k2
            · exact ⟨true, a, b, rfl⟩
            · exact ⟨false, a, b, rfl⟩
            · simp at k2
      refine sum_le_sum_of_injOn (fun p => (decide (p.1.head? = some (.inl 0)), p.1.tail, p.2.tail))
        ?_ ?_ ?_ ?_
      · intro p hp p' hp' h
        obtain ⟨s, a, b, rfl⟩ := shape p hp
        obtain ⟨s', a', b', rfl⟩ := shape p' hp'
        cases s <;> cases s' <;> simp_all
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
        refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_wls.mpr ?_, mem_wls.mpr ?_⟩⟩
        · have := mem_wls.mp h1; simp only [List.length_tail]; omega
        · have := mem_wls.mp h2; simp only [List.length_tail]; omega
      · intro p hp
        have hR := (mem_filter.mp hp).2
        obtain ⟨s, a, b, rfl⟩ := shape p hp
        obtain ⟨_, _, _, k4, k5, k6, _⟩ := hR
        cases s
        · simp only [Bool.false_eq_true, ite_false] at k4 k5 k6 ⊢
          simp only [Rt, st, List.head?_cons, List.tail_cons]
          rw [ite_eq_left]
          · refine le_of_eq ?_
            rw [← pow_succ']; congr 1; simp only [List.length_cons]; omega
          · exact ⟨k4.2, k5.2, k6⟩
        · simp only [ite_true] at k4 k5 k6 ⊢
          simp only [Rt, st, List.head?_cons, List.tail_cons]
          rw [ite_eq_left]
          · refine le_of_eq ?_
            rw [← pow_succ']; congr 1; simp only [List.length_cons]; omega
          · exact ⟨k4.2, k5.2, k6⟩
      · intro s _ _; exact Rt0 s
  refine (sum_le_sum fun v _ => sum_le_sum fun v' _ => h1 v v').trans ?_
  have h2 := sum_meet σ h0 r
  have h3 : ∑ v, ∑ v', (ρ * (W v + W v') + ρ * (meet σ ρ r v v' + meet σ ρ r v' v)) =
      2 * Fintype.card V * ρ * (S1 * S2) + 2 * ρ * ∑ v, ∑ v', meet σ ρ r v v' := by
    have h4 : ∑ v, ∑ v', meet σ ρ r v' v = ∑ v, ∑ v', meet σ ρ r v v' := sum_comm
    simp only [sum_add_distrib, ← mul_sum, h4, sW, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [h3]
  have h5 : 2 * ρ * ∑ v, ∑ v', meet σ ρ r v v' ≤ 2 * ρ * (Fintype.card V * S1 ^ 2) := by gcongr
  linarith

end
end CubeCount
