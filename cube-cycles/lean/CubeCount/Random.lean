import CubeCount.ClosedBound
import CubeCount.Model

/-! # Short closed walks in a random digraph

A uniformly random permutation of the stubs gives a random digraph. The mean number of pairs of walks
counted by `cR` is bounded by a power of the degree (`sum_cR_random`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-! ## Prescribed values -/

section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Permutations with prescribed values. -/
def Sat (P : Finset (α × α)) (σ : Perm α) : Prop := ∀ p ∈ P, σ p.1 = p.2

instance (P : Finset (α × α)) (σ : Perm α) : Decidable (Sat P σ) :=
  inferInstanceAs (Decidable (∀ p ∈ P, σ p.1 = p.2))

theorem card_fixing (S : Finset α) : #{σ : Perm α | ∀ a ∈ S, σ a = a} =
    (Fintype.card α - S.card).factorial := by
  have h1 := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun a : α => a ∉ S)
  rw [Fintype.card_perm, Fintype.card_subtype, Fintype.card_subtype] at h1
  have h2 : (univ.filter fun a : α => a ∉ S).card = Fintype.card α - S.card := by
    rw [← card_compl]; congr 1; ext a; simp
  rw [h2] at h1
  rw [h1]
  congr 1
  ext σ
  simp

theorem card_Sat (P : Finset (α × α)) :
    #{σ : Perm α | Sat P σ} ≤ (Fintype.card α - P.card).factorial := by
  by_cases h : ∃ σ₀ : Perm α, Sat P σ₀
  · obtain ⟨σ₀, h0⟩ := h
    have h1 : (P.image Prod.fst).card = P.card := by
      refine card_image_of_injOn fun p hp q hq e => Prod.ext e ?_
      rw [← h0 p hp, ← h0 q hq, e]
    rw [← h1, ← card_fixing]
    refine card_le_card_of_injOn (fun σ => σ₀⁻¹ * σ) ?_ fun σ _ σ' _ e => mul_left_cancel e
    intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _, fun a ha => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    rw [Perm.mul_apply, (mem_filter.mp hσ).2 p hp, ← h0 p hp, inv_ap]
  · rw [card_eq_zero.mpr]
    · exact Nat.zero_le _
    · exact filter_eq_empty_iff.mpr fun σ _ hσ => h ⟨σ, hσ⟩

theorem factorial_sub_le {N k : ℕ} (hN : 0 < N) (h : 2 * k ≤ N) :
    ((N - k).factorial : ℝ) ≤ N.factorial * (2 / N) ^ k := by
  have h1 : (N - k).factorial * N.descFactorial k = N.factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have h2 : ((N : ℝ) / 2) ^ k ≤ N.descFactorial k := by
    have h3 := Nat.pow_sub_le_descFactorial N k
    have h4 : ((N : ℝ) / 2) ≤ (N + 1 - k : ℕ) := by
      rw [div_le_iff₀ two_pos]
      exact_mod_cast (by omega : N ≤ (N + 1 - k) * 2)
    calc ((N : ℝ) / 2) ^ k ≤ ((N + 1 - k : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h4 k
      _ ≤ _ := by exact_mod_cast h3
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← h1]
  push_cast
  have h5 : (1 : ℝ) = ((N : ℝ) / 2) ^ k * (2 / N) ^ k := by
    rw [← mul_pow]; field_simp; simp
  calc ((N - k).factorial : ℝ) = (N - k).factorial * (((N : ℝ) / 2) ^ k * (2 / N) ^ k) := by
        rw [← h5, mul_one]
    _ ≤ (N - k).factorial * (N.descFactorial k * (2 / N) ^ k) := by gcongr
    _ = _ := by ring

theorem card_Sat' [Nonempty α] (P : Finset (α × α)) (h : 2 * P.card ≤ Fintype.card α) :
    (#{σ : Perm α | Sat P σ} : ℝ) ≤
      (Fintype.card α).factorial * (2 / Fintype.card α) ^ P.card :=
  (Nat.cast_le.mpr (card_Sat P)).trans (factorial_sub_le Fintype.card_pos h)

end

/-! ## Edges as prescribed values -/

section
variable {V : Type*} {d : ℕ}

/-- The pair of stubs of an edge given by its two halves. -/
def ed (h h' : V × Port d) : (V × Fin (d + 1)) × (V × Fin (d + 1)) := match h, h' with
  | (v, .inl i), (u, .inr j) => ((v, i), (u, j))
  | (v, .inr i), (u, .inl j) => ((u, j), (v, i))
  | (v, _), (u, _) => ((v, 0), (u, 0))

theorem ed_sat {σ : Perm (V × Fin (d + 1))} {h h' : V × Port d} (e : io σ h = h') :
    σ (ed h h').1 = (ed h h').2 := by
  subst e
  obtain ⟨v, c⟩ := h
  cases c with
  | inl i => rfl
  | inr j => exact ap_inv σ (v, j)

theorem ed_verts (h h' : V × Port d) :
    ((ed h h').1.1 = h.1 ∧ (ed h h').2.1 = h'.1) ∨ ((ed h h').1.1 = h'.1 ∧ (ed h h').2.1 = h.1) := by
  obtain ⟨v, c⟩ := h
  obtain ⟨u, c'⟩ := h'
  cases c <;> cases c' <;> simp [ed]

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem Hm_hits (σ : Perm (V × Fin (d + 1))) (x y : V) :
    Hm σ x y = ∑ c : Port d, ∑ c' : Port d, if io σ (x, c) = (y, c') then (1 : ℝ) else 0 := by
  rw [Hm, Matrix.of_apply, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : (io σ (x, c)).1 = y
  · rw [ite_eq_left h, sum_eq_single (io σ (x, c)).2]
    · have e : io σ (x, c) = (y, (io σ (x, c)).2) := Prod.ext h rfl
      rw [ite_eq_left e]; simp
    · intro c' _ hne
      exact ite_eq_right fun e => hne (Prod.ext_iff.mp e).2.symm
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right h, sum_eq_zero]
    · simp
    · intro c' _
      exact ite_eq_right fun e => h (Prod.ext_iff.mp e).1

/-- An edge between two vertices that is not yet prescribed. -/
theorem step_new (P : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))) {x y : V}
    (hnew : ∀ p ∈ P, ¬((p.1.1 = x ∧ p.2.1 = y) ∨ (p.1.1 = y ∧ p.2.1 = x)))
    {G : Perm (V × Fin (d + 1)) → ℝ} (hG : ∀ σ, 0 ≤ G σ) {B : ℝ}
    (h : ∀ p, p ∉ P → ((p.1.1 = x ∧ p.2.1 = y) ∨ (p.1.1 = y ∧ p.2.1 = x)) →
      ∑ σ with Sat (insert p P) σ, G σ ≤ B) :
    ∑ σ with Sat P σ, Hm σ x y * G σ ≤ 4 * (d + 1) ^ 2 * B := by
  have h1 : ∑ σ with Sat P σ, Hm σ x y * G σ = ∑ c : Port d, ∑ c' : Port d,
      ∑ σ with Sat P σ, if io σ (x, c) = (y, c') then G σ else 0 := by
    have : ∀ σ : Perm (V × Fin (d + 1)), Hm σ x y * G σ = ∑ c : Port d, ∑ c' : Port d,
        if io σ (x, c) = (y, c') then G σ else 0 := fun σ => by
      rw [Hm_hits, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun c' _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl fun σ _ => this σ, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
  rw [h1]
  calc _ ≤ ∑ c : Port d, ∑ c' : Port d, B := by
        refine sum_le_sum fun c _ => sum_le_sum fun c' _ => ?_
        have h2 := ed_verts (x, c) (y, c')
        have h3 : ed (x, c) (y, c') ∉ P := fun hp => hnew _ hp h2
        refine le_trans ?_ (h _ h3 h2)
        rw [← sum_filter, filter_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) fun σ _ _ => hG σ
        obtain ⟨_, h4, h5⟩ := mem_filter.mp hσ
        refine mem_filter.mpr ⟨mem_univ _, fun p hp => ?_⟩
        rcases mem_insert.mp hp with rfl | hp
        · exact ed_sat h5
        · exact h4 p hp
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ## Simple paths -/

/-- Sum over simple paths of a given length from `x` that avoid a set. -/
noncomputable def Fp (σ : Perm (V × Fin (d + 1))) (cont : Finset V → V → ℝ) :
    ℕ → Finset V → V → ℝ
  | 0, S, x => cont S x
  | m + 1, S, x => ∑ y, if y ∈ S then 0 else Hm σ x y * Fp σ cont m (insert y S) y

theorem Fp_nonneg (σ : Perm (V × Fin (d + 1))) {cont : Finset V → V → ℝ}
    (h : ∀ S x, 0 ≤ cont S x) : ∀ (m : ℕ) (S : Finset V) (x : V), 0 ≤ Fp σ cont m S x
  | 0, S, x => h S x
  | m + 1, S, x => sum_nonneg fun y _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Hm_nonneg σ x y) (Fp_nonneg σ h m _ y)

open Classical in
/-- Walks along simple paths. -/
theorem walks_Fp (σ : Perm (V × Fin (d + 1))) {cont : Finset V → V → ℝ}
    (h : ∀ S x, 0 ≤ cont S x) : ∀ (m : ℕ) (S : Finset V) {X : St V d}, Real' X →
    ∑ l ∈ wl d m, (if nd σ X l ∧ ((prl l).map (endv σ X)).Nodup ∧
      (∀ p ∈ prl l, endv σ X p ∉ S) then
        cont (S ∪ ((prl l).map (endv σ X)).toFinset) (endv σ X l) else 0) ≤ Fp σ cont m S (vx X)
  | 0, S, X, _ => by
    have : wl d 0 = {[]} := by ext l; rw [mem_wl, mem_singleton, List.length_eq_zero_iff]
    rw [this, sum_singleton]
    simp [prl, nd, endv, Fp]
  | m + 1, S, X, hX => by
    rw [sum_wl_succ, Fp]
    have e : ∑ y, (if y ∈ S then 0 else Hm σ (vx X) y * Fp σ cont m (insert y S) y) =
        ∑ c : Port d, if vx (nx σ X c) ∈ S then 0 else
          Fp σ cont m (insert (vx (nx σ X c)) S) (vx (nx σ X c)) := by
      have h1 := Hm_mul σ (fun y => if y ∈ S then 0 else Fp σ cont m (insert y S) y) (vx X)
      rw [← Fintype.sum_bijective (rp X) (Finite.injective_iff_bijective.mp (rp_injective X))
        (fun c => if vx (nx σ X c) ∈ S then 0 else
          Fp σ cont m (insert (vx (nx σ X c)) S) (vx (nx σ X c))) _ fun c => by rw [vx_nx σ hX]] at h1
      rw [← h1]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [e]
    refine sum_le_sum fun c _ => ?_
    by_cases hc : vx (nx σ X c) ∈ S
    · rw [ite_eq_left hc]
      refine le_of_eq (sum_eq_zero fun l _ => ite_eq_right ?_)
      rintro ⟨_, _, h2⟩
      exact h2 [c] (by simp [prl]) hc
    · rw [ite_eq_right hc]
      refine le_trans (sum_le_sum fun l _ => ?_)
        (walks_Fp σ h m (insert (vx (nx σ X c)) S) (nx_real σ X c))
      by_cases hl : nd σ X (c :: l) ∧ ((prl (c :: l)).map (endv σ X)).Nodup ∧
        ∀ p ∈ prl (c :: l), endv σ X p ∉ S
      · rw [ite_eq_left hl]
        obtain ⟨h1, h2, h3⟩ := hl
        have e1 : (prl (c :: l)).map (endv σ X) =
            vx (nx σ X c) :: (prl l).map (endv σ (nx σ X c)) := by
          rw [prl, List.map_cons, List.map_map]; rfl
        rw [e1, List.nodup_cons] at h2
        rw [ite_eq_left]
        · refine le_of_eq ?_
          rw [e1, endv_cons]
          congr 1
          rw [List.toFinset_cons, union_insert, insert_union]
        · refine ⟨h1.2, h2.2, fun p hp hm => ?_⟩
          rcases mem_insert.mp hm with hm | hm
          · exact h2.1 (List.mem_map.mpr ⟨p, hp, hm⟩)
          · exact h3 (c :: p) (by rw [prl]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hp)) hm
      · rw [ite_eq_right hl]
        split_ifs
        · exact h _ _
        · exact le_rfl

open Classical in
/-- Walks along simple paths, closed by one more step. -/
theorem walks_close (σ : Perm (V × Fin (d + 1))) (z : V) : ∀ (m : ℕ) (S : Finset V) {X : St V d},
    Real' X → ∑ l ∈ wl d (m + 1), (if nd σ X l ∧ ((prl l).dropLast.map (endv σ X)).Nodup ∧
      (∀ p ∈ (prl l).dropLast, endv σ X p ∉ S) ∧ endv σ X l = z then (1 : ℝ) else 0) ≤
      Fp σ (fun _ y => Hm σ y z) m S (vx X)
  | 0, S, X, hX => by
    rw [sum_wl_succ, Fp]
    have h1 := Hm_mul σ (fun y => if y = z then 1 else 0) (vx X)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1
    have h2 := Fintype.sum_bijective (rp X) (Finite.injective_iff_bijective.mp (rp_injective X))
        (fun c => if vx (nx σ X c) = z then (1 : ℝ) else 0)
        (fun c => if (io σ (vx X, c)).1 = z then (1 : ℝ) else 0) fun c => by rw [vx_nx σ hX]
    rw [h1, ← h2]
    refine sum_le_sum fun c _ => ?_
    have : wl d 0 = {[]} := by ext l; rw [mem_wl, mem_singleton, List.length_eq_zero_iff]
    rw [this, sum_singleton]
    by_cases h : vx (nx σ X c) = z
    · rw [ite_eq_left h]; split_ifs <;> norm_num
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨_, _, _, h2⟩; exact h h2
  | m + 1, S, X, hX => by
    rw [sum_wl_succ, Fp]
    have e : ∑ y, (if y ∈ S then 0 else Hm σ (vx X) y *
        Fp σ (fun _ y => Hm σ y z) m (insert y S) y) =
        ∑ c : Port d, if vx (nx σ X c) ∈ S then 0 else
          Fp σ (fun _ y => Hm σ y z) m (insert (vx (nx σ X c)) S) (vx (nx σ X c)) := by
      have h1 := Hm_mul σ (fun y => if y ∈ S then 0 else
        Fp σ (fun _ y => Hm σ y z) m (insert y S) y) (vx X)
      rw [← Fintype.sum_bijective (rp X) (Finite.injective_iff_bijective.mp (rp_injective X))
        (fun c => if vx (nx σ X c) ∈ S then 0 else Fp σ (fun _ y => Hm σ y z) m
          (insert (vx (nx σ X c)) S) (vx (nx σ X c))) _ fun c => by rw [vx_nx σ hX]] at h1
      rw [← h1]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [e]
    have e0 : ∀ (c : Port d) (l), l ∈ wl d (m + 1) → (prl (c :: l)).dropLast.map (endv σ X) =
        vx (nx σ X c) :: (prl l).dropLast.map (endv σ (nx σ X c)) := by
      intro c l hl
      have hne : (prl l).map (List.cons c) ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_map, prl_length, mem_wl.mp hl] at this
        simp at this
      rw [prl, List.dropLast_cons_of_ne_nil hne, List.map_cons, ← List.map_dropLast, List.map_map]
      rfl
    refine sum_le_sum fun c _ => ?_
    by_cases hc : vx (nx σ X c) ∈ S
    · rw [ite_eq_left hc]
      refine le_of_eq (sum_eq_zero fun l hl => ite_eq_right ?_)
      rintro ⟨_, _, h2, _⟩
      have : vx (nx σ X c) ∈ (prl (c :: l)).dropLast.map (endv σ X) := by
        rw [e0 c l hl]; exact List.mem_cons_self
      obtain ⟨p, hp, h3⟩ := List.mem_map.mp this
      exact h2 p hp (h3 ▸ hc)
    · rw [ite_eq_right hc]
      refine le_trans (sum_le_sum fun l hl => ?_)
        (walks_close σ z m (insert (vx (nx σ X c)) S) (nx_real σ X c))
      by_cases hh : nd σ X (c :: l) ∧ ((prl (c :: l)).dropLast.map (endv σ X)).Nodup ∧
        (∀ p ∈ (prl (c :: l)).dropLast, endv σ X p ∉ S) ∧ endv σ X (c :: l) = z
      · rw [ite_eq_left hh, ite_eq_left]
        obtain ⟨h1, h2, h3, h4⟩ := hh
        rw [e0 c l hl, List.nodup_cons] at h2
        refine ⟨h1.2, h2.2, fun p hp hm => ?_, h4⟩
        rcases mem_insert.mp hm with hm | hm
        · exact h2.1 (List.mem_map.mpr ⟨p, hp, hm⟩)
        · obtain ⟨p1, p2, p3⟩ := mem_prl_dropLast.mp hp
          exact h3 (c :: p) (mem_prl_dropLast.mpr ⟨by simp, by simpa using p2, by simpa using p3⟩) hm
      · rw [ite_eq_right hh]
        split_ifs <;> norm_num

open Classical in
/-- The pairs of walks, as pairs of simple paths. -/
theorem cR_le_Fp (σ : Perm (V × Fin (d + 1))) (α m : ℕ) : cR σ α (m + 1) ≤
    ∑ v, Fp σ (fun S z => Fp σ (fun _ y => Hm σ y z) m S v) α {v} v := by
  rw [cR]
  refine sum_le_sum fun v _ => ?_
  have h0 : ∀ S z, 0 ≤ Fp σ (fun _ y => Hm σ y z) m S v := fun S z =>
    Fp_nonneg σ (fun _ y => Hm_nonneg σ y z) m S v
  have hr : Real' ((.root, v, v, 0) : St V d) := Or.inl rfl
  refine le_trans ?_ (walks_Fp σ h0 α {v} hr)
  rw [card_filter, Nat.cast_sum, sum_product]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : nd σ (.root, v, v, 0) a ∧ ((prl a).map (endv σ (.root, v, v, 0))).Nodup ∧
      ∀ p ∈ prl a, endv σ (.root, v, v, 0) p ∉ ({v} : Finset V)
  · rw [ite_eq_left ha]
    refine le_trans (sum_le_sum fun b _ => ?_) (walks_close σ _ m _ hr)
    by_cases hR : CR σ v a b
    · rw [ite_eq_left hR]
      obtain ⟨_, _, _, h2, h3, h4⟩ := hR
      rw [List.nodup_cons, List.nodup_append] at h4
      obtain ⟨h5, _, h6, h7⟩ := h4
      rw [ite_eq_left]
      · simp
      · refine ⟨h2, h6, fun p hp hm => ?_, h3.symm⟩
        rcases mem_union.mp hm with hm | hm
        · exact h5 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, mem_singleton.mp hm⟩))
        · exact h7 _ (List.mem_toFinset.mp hm) _ (List.mem_map_of_mem hp) rfl
    · rw [ite_eq_right hR]
      split_ifs <;> simp
  · rw [ite_eq_right ha]
    refine le_of_eq (sum_eq_zero fun b _ => ?_)
    have hn : ¬CR σ v a b := by
      rintro ⟨_, _, h1, _, _, h4⟩
      rw [List.nodup_cons, List.nodup_append] at h4
      obtain ⟨h5, h6, _, _⟩ := h4
      exact ha ⟨h1, h6, fun p hp hm => h5 (List.mem_append_left _
        (List.mem_map.mpr ⟨p, hp, mem_singleton.mp hm⟩))⟩
    rw [ite_eq_right hn]; simp

/-! ## The mean over all permutations -/

/-- All vertices of the prescribed pairs belong to `S`. -/
def Vin (P : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))) (S : Finset V) : Prop :=
  ∀ p ∈ P, p.1.1 ∈ S ∧ p.2.1 ∈ S

/-- The two vertices of a prescribed pair. -/
def Vpair (p : (V × Fin (d + 1)) × (V × Fin (d + 1))) (x y : V) : Prop :=
  (p.1.1 = x ∧ p.2.1 = y) ∨ (p.1.1 = y ∧ p.2.1 = x)

theorem Vin_insert {P : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))} {S : Finset V} {x y : V}
    (h : Vin P S) (hx : x ∈ S) {p : (V × Fin (d + 1)) × (V × Fin (d + 1))} (hp : Vpair p x y) :
    Vin (insert p P) (insert y S) := by
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨mem_insert_of_mem hx, mem_insert_self _ _⟩
    · rw [h1, h2]; exact ⟨mem_insert_self _ _, mem_insert_of_mem hx⟩
  · exact ⟨mem_insert_of_mem (h q hq).1, mem_insert_of_mem (h q hq).2⟩

/-- One step to a new vertex. -/
theorem step_sum (P : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))) {S : Finset V} (hP : Vin P S)
    (x : V) {G : V → Perm (V × Fin (d + 1)) → ℝ} (hG : ∀ y σ, 0 ≤ G y σ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y, y ∉ S → ∀ p, p ∉ P → Vpair p x y → ∑ σ with Sat (insert p P) σ, G y σ ≤ B) :
    ∑ σ with Sat P σ, ∑ y, (if y ∈ S then 0 else Hm σ x y * G y σ) ≤
      4 * (d + 1) ^ 2 * Fintype.card V * B := by
  rw [sum_comm]
  calc _ ≤ ∑ y : V, 4 * ((d : ℝ) + 1) ^ 2 * B := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ S
        · simp only [hy, ite_true, sum_const_zero]; positivity
        · simp only [hy, ite_false]
          refine step_new P (fun p hp hh => ?_) (hG y) (h y hy)
          rcases hh with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hy (h2 ▸ (hP p hp).2)
          · exact hy (h1 ▸ (hP p hp).1)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The factor for one more prescribed value. -/
noncomputable def fN (V : Type*) [Fintype V] (d : ℕ) : ℝ := 2 / Fintype.card (V × Fin (d + 1))

/-- The second path and the closing step. -/
theorem phase_two [Nonempty V] (z : V) : ∀ (m : ℕ) (S : Finset V) (x : V)
    (P : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))), Vin P S → x ∈ S → z ∈ S →
    (m = 0 → ∀ p ∈ P, ¬Vpair p x z) → (m = 1 → x ≠ z) →
    2 * (P.card + m + 1) ≤ Fintype.card (V × Fin (d + 1)) →
    ∑ σ with Sat P σ, Fp σ (fun _ y => Hm σ y z) m S x ≤
      (4 * (d + 1) ^ 2) ^ (m + 1) * (Fintype.card V) ^ m *
        ((Fintype.card (V × Fin (d + 1))).factorial * fN V d ^ (P.card + m + 1))
  | 0, S, x, P, _, _, _, h0, _, hN => by
    simp only [Fp]
    have h := step_new P (x := x) (y := z) (h0 rfl) (G := fun _ => 1) (fun _ => zero_le_one)
      (B := (Fintype.card (V × Fin (d + 1))).factorial * fN V d ^ (P.card + 1)) (fun p hp _ => by
        rw [sum_const, nsmul_eq_mul, mul_one, fN, ← card_insert_of_notMem hp]
        refine card_Sat' _ ?_
        rw [card_insert_of_notMem hp]; omega)
    simp only [mul_one] at h
    refine h.trans (le_of_eq ?_)
    ring
  | m + 1, S, x, P, hP, hx, hz, _, h1, hN => by
    simp only [Fp]
    have hf : 0 ≤ fN V d := by rw [fN]; positivity
    refine (step_sum P hP x (fun y σ => Fp_nonneg σ (fun _ y => Hm_nonneg σ y z) m _ y)
      (B := (4 * (d + 1) ^ 2) ^ (m + 1) * (Fintype.card V) ^ m *
        ((Fintype.card (V × Fin (d + 1))).factorial * fN V d ^ (P.card + 1 + m + 1))) (by positivity)
      fun y hy p hp hxy => ?_).trans (le_of_eq ?_)
    · rw [← card_insert_of_notMem hp]
      refine phase_two z m _ y _ (Vin_insert hP hx hxy) (mem_insert_self _ _)
        (mem_insert_of_mem hz) ?_ ?_ (by rw [card_insert_of_notMem hp]; omega)
      · intro hm q hq hh
        rcases mem_insert.mp hq with rfl | hq
        · have hxz := h1 (by omega)
          have hyz : y ≠ z := fun h => hy (h ▸ hz)
          rcases hxy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hh with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact hyz (a2.symm.trans b2)
          · exact hxz (a1.symm.trans b1)
          · exact hxz (a2.symm.trans b2)
          · exact hyz (a1.symm.trans b1)
        · rcases hh with ⟨b1, _⟩ | ⟨_, b2⟩
          · exact hy (b1 ▸ (hP q hq).1)
          · exact hy (b2 ▸ (hP q hq).2)
      · exact fun _ h => hy (h ▸ hz)
    · ring

/-- Both paths. -/
theorem phase_one [Nonempty V] (v : V) (m : ℕ) : ∀ (k : ℕ) (S : Finset V) (x : V)
    (P : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))), Vin P S → x ∈ S → v ∈ S →
    (m = 0 → (k = 0 → ∀ p ∈ P, ¬Vpair p v x) ∧ (k = 1 → x ≠ v)) → (m = 1 → k = 0 → v ≠ x) →
    2 * (P.card + k + m + 1) ≤ Fintype.card (V × Fin (d + 1)) →
    ∑ σ with Sat P σ, Fp σ (fun S z => Fp σ (fun _ y => Hm σ y z) m S v) k S x ≤
      (4 * (d + 1) ^ 2) ^ (k + m + 1) * (Fintype.card V) ^ (k + m) *
        ((Fintype.card (V × Fin (d + 1))).factorial * fN V d ^ (P.card + k + m + 1))
  | 0, S, x, P, hP, hx, hv, h0, h1, hN => by
    simp only [Fp]
    have := phase_two x m S v P hP hv hx (fun h => (h0 h).1 rfl) (fun h => h1 h rfl) (by omega)
    simpa using this
  | k + 1, S, x, P, hP, hx, hv, h0, _, hN => by
    rw [sum_congr rfl fun σ _ => show Fp σ (fun S z => Fp σ (fun _ y => Hm σ y z) m S v) (k + 1) S x =
      ∑ y, if y ∈ S then 0 else Hm σ x y * Fp σ (fun S z => Fp σ (fun _ y => Hm σ y z) m S v) k
        (insert y S) y from rfl]
    have hf : 0 ≤ fN V d := by rw [fN]; positivity
    refine (step_sum P hP x (fun y σ => Fp_nonneg σ (fun S z =>
      Fp_nonneg σ (fun _ y => Hm_nonneg σ y z) m S v) k _ y)
      (B := (4 * (d + 1) ^ 2) ^ (k + m + 1) * (Fintype.card V) ^ (k + m) *
        ((Fintype.card (V × Fin (d + 1))).factorial * fN V d ^ (P.card + 1 + k + m + 1)))
      (by positivity) fun y hy p hp hxy => ?_).trans (le_of_eq ?_)
    · rw [← card_insert_of_notMem hp]
      have hyv : y ≠ v := fun h => hy (h ▸ hv)
      refine phase_one v m k _ y _ (Vin_insert hP hx hxy) (mem_insert_self _ _)
        (mem_insert_of_mem hv) (fun hm => ⟨fun hk q hq hh => ?_, fun _ => hyv⟩)
        (fun _ _ => hyv.symm) (by rw [card_insert_of_notMem hp]; omega)
      rcases mem_insert.mp hq with rfl | hq
      · have hxv := (h0 hm).2 (by omega)
        rcases hxy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hh with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact hxv (a1.symm.trans b1)
        · exact hyv (a2.symm.trans b2)
        · exact hyv (a1.symm.trans b1)
        · exact hxv (a2.symm.trans b2)
      · rcases hh with ⟨_, b2⟩ | ⟨b1, _⟩
        · exact hy (b2 ▸ (hP q hq).2)
        · exact hy (b1 ▸ (hP q hq).1)
    · ring

/-- Closed walks of length 1 or at least 3. -/
theorem sum_cR_far [Nonempty V] (α m : ℕ) (h2 : α + m ≠ 1)
    (hN : 2 * (α + m + 1) ≤ Fintype.card (V × Fin (d + 1))) :
    ∑ σ : Perm (V × Fin (d + 1)), cR σ α (m + 1) ≤
      (8 * (d + 1)) ^ (α + m + 1) * (Fintype.card (V × Fin (d + 1))).factorial := by
  have h1 : ∑ σ : Perm (V × Fin (d + 1)), cR σ α (m + 1) ≤ ∑ v : V,
      ∑ σ : Perm (V × Fin (d + 1)) with Sat ∅ σ,
        Fp σ (fun S z => Fp σ (fun _ y => Hm σ y z) m S v) α {v} v := by
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp [Sat])]
    exact sum_le_sum fun σ _ => cR_le_Fp σ α m
  refine h1.trans ((sum_le_sum fun v _ => phase_one v m α {v} v ∅
    (fun p hp => absurd hp (notMem_empty p)) (mem_singleton_self v) (mem_singleton_self v)
    (fun hm => ⟨fun _ p hp => absurd hp (notMem_empty p), fun hk => absurd (by omega) h2⟩)
    (fun hm hk => absurd (by omega) h2) (by rw [card_empty]; omega)).trans (le_of_eq ?_))
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul, card_empty, zero_add, fN]
  have e : (8 * ((d : ℝ) + 1)) = 4 * (d + 1) ^ 2 * Fintype.card V * (2 / Fintype.card (V × Fin (d + 1))) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; field_simp; ring
  rw [e]
  generalize 4 * ((d : ℝ) + 1) ^ 2 = A
  generalize (2 : ℝ) / Fintype.card (V × Fin (d + 1)) = u
  generalize ((Fintype.card (V × Fin (d + 1))).factorial : ℝ) = F
  rw [mul_pow, mul_pow]
  ring

/-- Parallel edges. -/
theorem sum_dbl [Nonempty V] (hN : 4 ≤ Fintype.card (V × Fin (d + 1))) :
    ∑ σ : Perm (V × Fin (d + 1)), (dbl σ : ℝ) ≤
      (9 * (d + 1)) ^ 2 * (Fintype.card (V × Fin (d + 1))).factorial := by
  set N := Fintype.card (V × Fin (d + 1)) with hNdef
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hf : fN V d = 2 / (Fintype.card V * (d + 1)) := by
    rw [fN, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have f0 : 0 ≤ fN V d := by rw [hf]; positivity
  -- one pair of parallel edges
  have key : ∀ (v u : V) (c c' q q' : Port d), c ≠ c' →
      (∑ σ : Perm (V × Fin (d + 1)), if io σ (v, c) = (u, q) ∧ io σ (v, c') = (u, q') then (1 : ℝ) else 0) ≤
        N.factorial * (fN V d ^ 2 + if v = u ∧ c = q' then fN V d else 0) := by
    intro v u c c' q q' hcc
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    by_cases hd : ed (v, c) (u, q) = ed (v, c') (u, q')
    · by_cases ht : v = u ∧ c = q'
      · rw [ite_eq_left ht]
        calc _ ≤ (#{σ : Perm (V × Fin (d + 1)) | Sat {ed (v, c) (u, q)} σ} : ℝ) := by
              refine Nat.cast_le.mpr (card_le_card fun σ hσ => mem_filter.mpr ⟨mem_univ _, ?_⟩)
              intro p hp
              rw [mem_singleton.mp hp]
              exact ed_sat (mem_filter.mp hσ).2.1
          _ ≤ N.factorial * fN V d := by
              have := card_Sat' {ed (v, c) (u, q)} (by rw [card_singleton]; omega)
              rwa [card_singleton, pow_one] at this
          _ ≤ _ := by
              have : 0 ≤ (N.factorial : ℝ) * fN V d ^ 2 := by positivity
              linarith
      · -- impossible
        have : #{σ : Perm (V × Fin (d + 1)) | io σ (v, c) = (u, q) ∧ io σ (v, c') = (u, q')} = 0 := by
          refine card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
          rintro σ _ ⟨h1, h2⟩
          have h3 : io σ (u, q') = (v, c') := by rw [← h2, io_io]
          cases c with
          | inl i => cases c' with
            | inl i' =>
              cases q with
              | inl j => simp [io] at h1
              | inr j => cases q' with
                | inl j' => simp [io] at h2
                | inr j' =>
                  simp only [ed, Prod.mk.injEq, true_and] at hd
                  exact hcc (by rw [hd.1])
            | inr i' =>
              cases q with
              | inl j => simp [io] at h1
              | inr j => cases q' with
                | inr j' => simp [io] at h2
                | inl j' =>
                  simp only [ed, Prod.mk.injEq] at hd
                  exact ht ⟨hd.1.1, by rw [hd.1.2]⟩
          | inr i => cases c' with
            | inr i' =>
              cases q with
              | inr j => simp [io] at h1
              | inl j => cases q' with
                | inr j' => simp [io] at h2
                | inl j' =>
                  simp only [ed, Prod.mk.injEq, true_and] at hd
                  exact hcc (by rw [hd.2])
            | inl i' =>
              cases q with
              | inr j => simp [io] at h1
              | inl j => cases q' with
                | inl j' => simp [io] at h2
                | inr j' =>
                  simp only [ed, Prod.mk.injEq] at hd
                  exact ht ⟨hd.2.1, by rw [hd.2.2]⟩
        rw [this, Nat.cast_zero]
        split_ifs <;> positivity
    · calc _ ≤ (#{σ : Perm (V × Fin (d + 1)) | Sat {ed (v, c) (u, q), ed (v, c') (u, q')} σ} : ℝ) := by
            refine Nat.cast_le.mpr (card_le_card fun σ hσ => mem_filter.mpr ⟨mem_univ _, ?_⟩)
            intro p hp
            obtain ⟨_, h1, h2⟩ := mem_filter.mp hσ
            rcases mem_insert.mp hp with rfl | hp
            · exact ed_sat h1
            · rw [mem_singleton.mp hp]; exact ed_sat h2
        _ ≤ N.factorial * fN V d ^ 2 := by
            have := card_Sat' {ed (v, c) (u, q), ed (v, c') (u, q')}
              (by rw [card_pair hd]; omega)
            rwa [card_pair hd] at this
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            split_ifs <;> linarith
  have e : ∀ σ : Perm (V × Fin (d + 1)), (dbl σ : ℝ) ≤ ∑ v, ∑ c : Port d, ∑ c' : Port d,
      if c ≠ c' then ∑ u, ∑ q : Port d, ∑ q' : Port d,
        (if io σ (v, c) = (u, q) ∧ io σ (v, c') = (u, q') then (1 : ℝ) else 0) else 0 := by
    intro σ
    rw [dbl, Nat.cast_sum]
    refine sum_le_sum fun v _ => ?_
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_le_sum fun c _ => sum_le_sum fun c' _ => ?_
    by_cases hc : c ≠ c'
    · rw [ite_eq_left hc]
      by_cases h : (io σ (v, c)).1 = (io σ (v, c')).1
      · simp only [hc, h, ne_eq, not_false_eq_true, and_self, ite_true, Nat.cast_one]
        refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg fun q _ => sum_nonneg fun q' _ => by
          split_ifs <;> simp) (mem_univ (io σ (v, c')).1))
        refine le_trans ?_ (single_le_sum (fun q _ => sum_nonneg fun q' _ => by
          split_ifs <;> simp) (mem_univ (io σ (v, c)).2))
        refine le_trans ?_ (single_le_sum (fun q' _ => by
          split_ifs <;> simp) (mem_univ (io σ (v, c')).2))
        rw [ite_eq_left ⟨Prod.ext h rfl, rfl⟩]
      · simp only [h, and_false, ite_false, Nat.cast_zero]
        exact sum_nonneg fun u _ => sum_nonneg fun q _ => sum_nonneg fun q' _ => by
          split_ifs <;> simp
    · simp [hc]
  refine (sum_le_sum fun σ _ => e σ).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ v : V, ∑ c : Port d, ∑ c' : Port d, ∑ u : V, ∑ q : Port d, ∑ q' : Port d,
        (N.factorial * (fN V d ^ 2 + if v = u ∧ c = q' then fN V d else 0) : ℝ) := by
        refine sum_le_sum fun v _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun c _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun c' _ => ?_
        by_cases hc : c ≠ c'
        · simp only [ite_eq_left hc]
          rw [sum_comm]
          refine sum_le_sum fun u _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun q _ => ?_
          rw [sum_comm]
          exact sum_le_sum fun q' _ => key v u c c' q q' hc
        · simp only [ite_eq_right hc, sum_const_zero]
          exact sum_nonneg fun u _ => sum_nonneg fun q _ => sum_nonneg fun q' _ => by
            split_ifs <;> positivity
    _ = N.factorial * ((Fintype.card V) ^ 2 * (2 * (d + 1)) ^ 4 * fN V d ^ 2 +
          Fintype.card V * (2 * (d + 1)) ^ 3 * fN V d) := by
        have h2 : ∀ (v : V) (c : Port d), ∑ u : V, ∑ _q : Port d, ∑ q' : Port d,
            (if v = u ∧ c = q' then fN V d else 0) = 2 * (d + 1) * fN V d := by
          intro v c
          rw [Fintype.sum_eq_single v fun u hu => by simp [hu.symm]]
          have h4 : ∀ _q : Port d, ∑ q' : Port d, (if v = v ∧ c = q' then fN V d else 0) = fN V d :=
            fun _ => by simp
          rw [sum_congr rfl fun q _ => h4 q, sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum,
            Fintype.card_fin]
          push_cast; ring
        have h3 : ∀ (v : V) (c : Port d), ∑ u : V, ∑ q : Port d, ∑ q' : Port d,
            (N.factorial * (fN V d ^ 2 + if v = u ∧ c = q' then fN V d else 0) : ℝ) =
            N.factorial * (Fintype.card V * (2 * (d + 1)) ^ 2 * fN V d ^ 2 + 2 * (d + 1) * fN V d) := by
          intro v c
          simp only [← mul_sum, sum_add_distrib]
          rw [h2 v c]
          simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum, Fintype.card_fin]
          push_cast; ring
        rw [sum_congr rfl fun v _ => sum_congr rfl fun c _ => sum_congr rfl fun c' _ => h3 v c]
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum, Fintype.card_fin]
        push_cast; ring
    _ ≤ _ := by
        rw [hf, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have e1 : ((Fintype.card V : ℝ)) ^ 2 * (2 * (d + 1)) ^ 4 * (2 / (Fintype.card V * (d + 1))) ^ 2 +
            Fintype.card V * (2 * (d + 1)) ^ 3 * (2 / (Fintype.card V * (d + 1))) = 80 * (d + 1) ^ 2 := by
          field_simp; ring
        rw [e1]
        nlinarith [sq_nonneg ((d : ℝ) + 1)]

/-- **All short closed walks in a random digraph.** -/
theorem sum_cR_random [Nonempty V] (α β : ℕ) (hN : 2 * (α + β) + 4 ≤ Fintype.card (V × Fin (d + 1))) :
    ∑ σ : Perm (V × Fin (d + 1)), cR σ α β ≤
      (9 * (d + 1)) ^ (α + β) * (Fintype.card (V × Fin (d + 1))).factorial := by
  cases β with
  | zero => simp only [cR_zero, sum_const_zero]; positivity
  | succ m =>
    by_cases h : α + m = 1
    · refine (sum_le_sum fun σ _ => cR_two σ (by omega : α + (m + 1) = 2)).trans ?_
      rw [show α + (m + 1) = 2 by omega]
      exact sum_dbl (by omega)
    · refine (sum_cR_far α m h (by omega)).trans ?_
      rw [show α + (m + 1) = α + m + 1 by omega]
      gcongr
      norm_num

end
end CubeCount
