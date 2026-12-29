import Products30.Statement
import Products30.Bp

/-!
# Signed weights on an admissible graph

Lemma `signed` of the paper. The weights live on a spanning tree with a root and, if the graph is
not bipartite, on one more edge between the root and a vertex of even depth.
-/

set_option linter.unusedSectionVars false

namespace ProductCycles
open Finset SimpleGraph

/-- A rooted tree on `V`, given by parents and depths. -/
structure Rooted (V : Type*) where
  root : V
  par : V → V
  dep : V → ℕ
  dep_root : dep root = 0
  dep_par : ∀ v, v ≠ root → dep v = dep (par v) + 1

namespace Rooted
variable {V : Type*} (t : Rooted V)

/-- `w` is `v` or below `v`. -/
def Desc (v w : V) : Prop := t.dep v ≤ t.dep w ∧ t.par^[t.dep w - t.dep v] w = v

theorem dep_iter (w : V) (j : ℕ) (hj : j ≤ t.dep w) : t.dep (t.par^[j] w) = t.dep w - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := ih (by omega)
    rw [Function.iterate_succ_apply']
    have := t.dep_par (t.par^[j] w) fun e => by rw [e, t.dep_root] at h; omega
    omega

theorem desc_refl (v : V) : t.Desc v v := ⟨le_rfl, by simp⟩

theorem desc_root (w : V) : t.Desc t.root w := by
  refine ⟨by rw [t.dep_root]; exact Nat.zero_le _, ?_⟩
  have := t.dep_iter w (t.dep w) le_rfl
  rw [t.dep_root, Nat.sub_zero]
  by_contra h
  have := t.dep_par _ h
  omega

/-- The child of `v` above `w` is unique. -/
theorem child_unique {v w c : V} (hc : c ≠ t.root) (hp : t.par c = v) (h : t.Desc c w) :
    t.dep v < t.dep w ∧ c = t.par^[t.dep w - t.dep v - 1] w := by
  have h1 := t.dep_par c hc
  rw [hp] at h1
  obtain ⟨h2, h3⟩ := h
  refine ⟨by omega, ?_⟩
  rw [← h3]; congr 1; omega

theorem desc_iff {v w : V} (hw : w ≠ v) :
    t.Desc v w ↔ ∃ c, (c ≠ t.root ∧ t.par c = v) ∧ t.Desc c w := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : t.dep v < t.dep w := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · rw [h, Nat.sub_self] at h2; exact absurd h2 hw
    have h4 := t.dep_iter w (t.dep w - t.dep v - 1) (by omega)
    refine ⟨t.par^[t.dep w - t.dep v - 1] w, ⟨fun e => ?_, ?_⟩, by omega, ?_⟩
    · rw [e, t.dep_root] at h4; omega
    · rw [← Function.iterate_succ_apply' t.par]
      conv_rhs => rw [← h2]
      congr 1; omega
    · rw [h4]; congr 1; omega
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩
    obtain ⟨h4, h5⟩ := t.child_unique h1 h2 h3
    refine ⟨h4.le, ?_⟩
    have : t.dep w - t.dep v = (t.dep w - t.dep v - 1) + 1 := by omega
    rw [this, Function.iterate_succ_apply', ← h5, h2]

theorem not_desc_child {v c : V} (hc : c ≠ t.root) (hp : t.par c = v) : ¬ t.Desc c v := by
  intro h
  have := t.dep_par c hc
  rw [hp] at this
  have := h.1; omega

theorem desc_par {v w : V} (hw : w ≠ t.root) (h : t.Desc v (t.par w)) : t.Desc v w := by
  have h1 := t.dep_par w hw
  refine ⟨by have := h.1; omega, ?_⟩
  have h2 := h.1
  have : t.dep w - t.dep v = (t.dep (t.par w) - t.dep v) + 1 := by omega
  rw [this, Function.iterate_succ_apply]; exact h.2

variable [Fintype V] [DecidableEq V]
open Classical in
/-- The vertices below `v`. -/
noncomputable def down (v : V) : Finset V := {w | t.Desc v w}

open Classical in
/-- The children of `v`. -/
noncomputable def ch (v : V) : Finset V := {c | c ≠ t.root ∧ t.par c = v}

theorem mem_down {v w : V} : w ∈ t.down v ↔ t.Desc v w := by simp [down]
theorem mem_ch {v c : V} : c ∈ t.ch v ↔ c ≠ t.root ∧ t.par c = v := by simp [ch]

theorem down_eq (v : V) : t.down v = insert v ((t.ch v).biUnion t.down) := by
  ext w
  rw [mem_insert, mem_biUnion]
  by_cases h : w = v
  · simp [h, mem_down, desc_refl]
  · simp only [h, false_or, mem_down, t.desc_iff h, mem_ch]

theorem sum_down {M : Type*} [AddCommMonoid M] (v : V) (g : V → M) :
    ∑ w ∈ t.down v, g w = g v + ∑ c ∈ t.ch v, ∑ w ∈ t.down c, g w := by
  rw [down_eq, sum_insert, sum_biUnion]
  · intro c hc c' hc' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨a1, a2⟩ := t.mem_ch.1 hc
    obtain ⟨b1, b2⟩ := t.mem_ch.1 hc'
    exact hne ((t.child_unique a1 a2 (t.mem_down.1 h1)).2.trans
      (t.child_unique b1 b2 (t.mem_down.1 h2)).2.symm)
  · simp only [mem_biUnion, not_exists, not_and, mem_ch, mem_down]
    exact fun c hc => t.not_desc_child hc.1 hc.2

theorem down_root : t.down t.root = univ := by
  ext w; simp [mem_down, desc_root]

/-- The sign of a vertex. -/
def sg (v : V) : ℝ := (-1) ^ t.dep v

theorem sg_cases (v : V) : t.sg v = 1 ∨ t.sg v = -1 := neg_one_pow_eq_or _ _
theorem sg_mul (v : V) : t.sg v * t.sg v = 1 := by
  rcases t.sg_cases v with h | h <;> rw [h] <;> norm_num
theorem sg_abs (v : V) : |t.sg v| = 1 := by
  rcases t.sg_cases v with h | h <;> rw [h] <;> norm_num
theorem sg_par {v : V} (h : v ≠ t.root) : t.sg (t.par v) = -t.sg v := by
  rw [sg, sg, t.dep_par v h, pow_succ]; ring

theorem sg_sum_abs (X : Finset V) : |∑ w ∈ X, t.sg w| ≤ #X := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [sg_abs]

/-- Two opposite signs cancel. -/
theorem sg_sum_opp {X : Finset V} {u v : V} (hu : u ∈ X) (hv : v ∈ X) (h : t.sg u = -t.sg v) :
    |∑ w ∈ X, t.sg w| ≤ #X - 2 := by
  have ne : u ≠ v := fun e => by
    rw [e] at h
    rcases t.sg_cases v with h' | h' <;> rw [h'] at h <;> norm_num at h
  have hv' : v ∈ X.erase u := mem_erase.2 ⟨ne.symm, hv⟩
  rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hv', h, neg_add_cancel_left]
  refine (t.sg_sum_abs _).trans ?_
  have h1 := card_erase_add_one hu
  have h2 := card_erase_add_one hv'
  have : #((X.erase u).erase v) + 2 = #X := by omega
  rw [← this]; push_cast; linarith

/-- The signed number of vertices below `v`, positive at `v`. -/
noncomputable def S (v : V) : ℝ := t.sg v * ∑ w ∈ t.down v, t.sg w

/-- The number of vertices below `v`. -/
noncomputable def N (v : V) : ℕ := #(t.down v)

theorem S_add (v : V) : t.S v + ∑ c ∈ t.ch v, t.S c = 1 := by
  have : ∑ c ∈ t.ch v, t.S c = -t.sg v * ∑ c ∈ t.ch v, ∑ w ∈ t.down c, t.sg w := by
    rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨h1, h2⟩ := t.mem_ch.1 hc
    rw [S, ← h2, t.sg_par h1, neg_neg]
  rw [this, S, sum_down, mul_add, sg_mul]; ring

theorem N_add (v : V) : t.N v = 1 + ∑ c ∈ t.ch v, t.N c := by
  have := t.sum_down v (fun _ => 1)
  simpa [N] using this

theorem S_sub_one (v : V) : |t.S v - 1| ≤ t.N v - 1 := by
  have h : t.S v - 1 = t.sg v * ∑ w ∈ (t.down v).erase v, t.sg w := by
    rw [S, ← add_sum_erase _ _ (t.mem_down.2 (t.desc_refl v)), mul_add, sg_mul]; ring
  rw [h, abs_mul, sg_abs, one_mul]
  refine (t.sg_sum_abs _).trans ?_
  rw [card_erase_of_mem (t.mem_down.2 (t.desc_refl v)), Nat.cast_sub, Nat.cast_one]
  · rfl
  · exact card_pos.2 ⟨v, t.mem_down.2 (t.desc_refl v)⟩

theorem N_pos (v : V) : 1 ≤ t.N v := card_pos.2 ⟨v, t.mem_down.2 (t.desc_refl v)⟩

theorem S_abs (v : V) : |t.S v| ≤ t.N v := by
  rw [S, abs_mul, sg_abs, one_mul]; exact t.sg_sum_abs _

/-- One minus the signed numbers of some branches. -/
theorem branch_bound {v : V} {C : Finset V} (_hC : C ⊆ t.ch v) :
    |1 - ∑ c ∈ C, t.S c| ≤ max 1 (∑ c ∈ C, (t.N c : ℝ) - 1) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  · refine le_trans ?_ (le_max_right _ _)
    rw [← add_sum_erase _ _ hc, ← add_sum_erase _ _ hc]
    have h1 := t.S_sub_one c
    have h2 : |∑ x ∈ C.erase c, t.S x| ≤ ∑ x ∈ C.erase c, (t.N x : ℝ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => t.S_abs x)
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem S_abs' (v : V) : |t.S v| ≤ max 1 ((t.N v : ℝ) - 2) := by
  have h := t.S_add v
  have h2 := t.branch_bound (C := t.ch v) (Subset.refl _)
  have h3 := t.N_add v
  have e : (t.N v : ℝ) - 2 = ∑ c ∈ t.ch v, (t.N c : ℝ) - 1 := by rw [h3]; push_cast; ring
  rw [e, show t.S v = 1 - ∑ c ∈ t.ch v, t.S c by linarith]
  exact h2

/-- The sum of all signs. -/
noncomputable def tot : ℝ := ∑ w, t.sg w

theorem S_root : t.S t.root = t.tot := by
  simp [S, down_root, tot, sg, t.dep_root]

/-- The signs outside the branch of `v`. -/
theorem S_compl (v : V) : t.sg v * t.tot - t.S v = t.sg v * ∑ w ∈ (t.down v)ᶜ, t.sg w := by
  rw [S, tot, ← sum_add_sum_compl (t.down v)]; ring

theorem S_compl_abs (v : V) : |t.sg v * t.tot - t.S v| ≤ Fintype.card V - t.N v := by
  rw [S_compl, abs_mul, sg_abs, one_mul]
  refine (t.sg_sum_abs _).trans ?_
  rw [card_compl, Nat.cast_sub (card_le_univ _)]; rfl

/-- The parent lies outside and has the other sign. -/
theorem S_compl_add_one {v : V} (hv : v ≠ t.root) :
    |t.sg v * t.tot - t.S v + 1| ≤ Fintype.card V - t.N v - 1 := by
  have hp : t.par v ∈ (t.down v)ᶜ := by
    rw [mem_compl, mem_down]; exact t.not_desc_child hv rfl
  have : t.sg v * t.tot - t.S v + 1 = t.sg v * ∑ w ∈ (t.down v)ᶜ.erase (t.par v), t.sg w := by
    rw [S_compl, ← add_sum_erase _ _ hp, t.sg_par hv, mul_add]
    linear_combination -(t.sg_mul v)
  rw [this, abs_mul, sg_abs, one_mul]
  refine (t.sg_sum_abs _).trans ?_
  rw [card_erase_of_mem hp, Nat.cast_sub (card_pos.2 ⟨_, hp⟩), card_compl,
    Nat.cast_sub (card_le_univ _), Nat.cast_one]; rfl

/-! ### The weights -/

variable (q : V)

open Classical in
/-- `1` if `q` is below `v`. -/
noncomputable def be (v : V) : ℝ := if q ∈ t.down v then 1 else 0

/-- The weight of the edge from `v` to its parent. -/
noncomputable def z (v : V) : ℝ := t.S v - t.sg v * (t.tot / 2) * t.be q v

open Classical in
/-- The weights as a symmetric matrix: tree edges, and `tot / 2` between the root and `q`. -/
noncomputable def Z (i j : V) : ℝ :=
  (if i ≠ t.root ∧ t.par i = j then t.z q i else 0) +
  (if j ≠ t.root ∧ t.par j = i then t.z q j else 0) +
  t.tot / 2 * ((if i = t.root ∧ j = q then 1 else 0) + if i = q ∧ j = t.root then 1 else 0)

theorem Z_symm (i j : V) : t.Z q i j = t.Z q j i := by
  classical
  unfold Z
  simp only [and_comm (a := i = t.root) (b := j = q), and_comm (a := i = q) (b := j = t.root)]; ring

theorem be_add (v : V) : t.be q v = (if v = q then 1 else 0) + ∑ c ∈ t.ch v, t.be q c := by
  classical
  have := t.sum_down v (fun w => if w = q then (1 : ℝ) else 0)
  simpa [be, sum_ite_eq'] using this

/-- What a function of the entries sums to in a row. -/
theorem row_sum (i : V) (f : V → ℝ) (c : ℝ) :
    ∑ j, ((if i ≠ t.root ∧ t.par i = j then f i else 0) +
      (if j ≠ t.root ∧ t.par j = i then f j else 0) +
      c * ((if i = t.root ∧ j = q then 1 else 0) + if i = q ∧ j = t.root then 1 else 0)) =
    (if i ≠ t.root then f i else 0) + ∑ j ∈ t.ch i, f j +
      c * ((if i = t.root then 1 else 0) + if i = q then 1 else 0) := by
  classical
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib]
  congr 1
  · congr 1
    · by_cases h : i = t.root <;> simp [h]
    · rw [ch, sum_filter]
  · congr 2
    · by_cases h : i = t.root <;> simp [h]
    · by_cases h : i = q <;> simp [h]

theorem sum_z (i : V) : ∑ c ∈ t.ch i, t.z q c =
    1 - t.S i + t.sg i * (t.tot / 2) * (t.be q i - if i = q then 1 else 0) := by
  have h1 := t.S_add i
  have h2 := t.be_add q i
  have : ∑ c ∈ t.ch i, t.z q c =
      ∑ c ∈ t.ch i, t.S c + t.sg i * (t.tot / 2) * ∑ c ∈ t.ch i, t.be q c := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨a1, a2⟩ := t.mem_ch.1 hc
    have := t.sg_par a1
    rw [a2] at this
    rw [z, this]; ring
  rw [this, h2]; linear_combination h1

theorem Z_sum (hq : t.tot = 0 ∨ t.sg q = 1) (i : V) : ∑ j, t.Z q i j = 1 := by
  have := t.row_sum q i (t.z q) (t.tot / 2)
  unfold Z
  rw [this, sum_z]
  by_cases hi : i = t.root
  · have h1 : t.be q t.root = 1 := by simp [be, down_root]
    have h2 : t.sg t.root = 1 := by simp [sg, t.dep_root]
    simp only [hi, h1, h2, t.S_root, ne_eq, not_true, ite_false, ite_true]; ring
  · by_cases hiq : i = q
    · have hi' : q ≠ t.root := hiq ▸ hi
      simp only [hi', ne_eq, not_false_iff, ite_true, ite_false, hiq, z]
      rcases hq with h | h <;> rw [h] <;> ring
    · simp only [hi, ne_eq, not_false_iff, ite_true, ite_false, hiq, z]; ring

theorem Z_abs (i : V) : ∑ j, |t.Z q i j| ≤ (if i ≠ t.root then |t.z q i| else 0) +
    ∑ j ∈ t.ch i, |t.z q j| + |t.tot / 2| * ((if i = t.root then 1 else 0) + if i = q then 1 else 0) := by
  classical
  rw [← t.row_sum q i (fun v => |t.z q v|) |t.tot / 2|]
  refine sum_le_sum fun j _ => ?_
  unfold Z
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs <;> norm_num

theorem not_mem_down_root {i : V} (hi : i ≠ t.root) : t.root ∉ t.down i := by
  rw [mem_down]
  rintro ⟨h, -⟩
  have := t.dep_par i hi
  rw [t.dep_root] at h; omega

/-- A branch without `q` misses the root, `q` and the parent of `q`. -/
theorem N_le {i : V} (hi : i ≠ t.root) (hqr : q ≠ t.root) (hsq : t.sg q = 1) (h : q ∉ t.down i) :
    t.N i + 3 ≤ Fintype.card V := by
  have h1 : t.par q ≠ t.root := fun e => by
    have := t.sg_par hqr
    rw [e, hsq] at this
    simp [sg, t.dep_root] at this; norm_num at this
  have h2 : t.par q ∉ t.down i := fun e => h (t.mem_down.2 (t.desc_par hqr (t.mem_down.1 e)))
  have h3 : t.par q ≠ q := fun e => by have := t.dep_par q hqr; rw [e] at this; omega
  have h4 : ({t.root, q, t.par q} : Finset V) ⊆ (t.down i)ᶜ := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_compl]
    rcases hx with rfl | rfl | rfl
    · exact t.not_mem_down_root hi
    · exact h
    · exact h2
  have h5 := card_le_card h4
  rw [card_insert_of_notMem (by simp [hqr.symm, h1.symm]),
    card_insert_of_notMem (by simp [h3.symm]), card_singleton, card_compl] at h5
  have := card_le_univ (t.down i)
  unfold N; omega

theorem two_abs {x y s d : ℝ} (h1 : |x + y| ≤ s) (h2 : |x - y| ≤ d) : |x| + |y| ≤ max s d := by
  rw [abs_le] at h1 h2
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rw [h, h'] <;> first
      | exact le_max_of_le_left (by linarith)
      | exact le_max_of_le_right (by linarith)

/-- The bound for the absolute sums if all signs cancel. -/
theorem Z_abs_balanced (h0 : t.tot = 0) (i : V) :
    ∑ j, |t.Z q i j| ≤ Fintype.card V - 1 := by
  refine (t.Z_abs q i).trans ?_
  have hz : ∀ v, t.z q v = t.S v := fun v => by simp [z, h0]
  simp only [hz, h0, zero_div, abs_zero, zero_mul, add_zero]
  have h1 : ∑ c ∈ t.ch i, |t.S c| ≤ ∑ c ∈ t.ch i, (t.N c : ℝ) := sum_le_sum fun c _ => t.S_abs c
  have h2 : (t.N i : ℝ) = 1 + ∑ c ∈ t.ch i, (t.N c : ℝ) := by rw [t.N_add i]; push_cast; rfl
  have h3 := t.S_compl_abs i
  rw [h0, mul_zero, zero_sub, abs_neg] at h3
  have h4 : (t.N i : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  split_ifs <;> linarith

/-- The bound for the absolute sums in the other case. -/
theorem Z_abs_odd {m : ℕ} (hm : 5 ≤ m) (hk : Fintype.card V ≤ m) (hqr : q ≠ t.root)
    (hsq : t.sg q = 1) (i : V) : ∑ j, |t.Z q i j| ≤ 2 * m - 7 := by
  classical
  refine (t.Z_abs q i).trans ?_
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (Fintype.card V : ℝ) ≤ m := by exact_mod_cast hk
  set k : ℝ := (Fintype.card V : ℝ) with hkdef
  have hN : (t.N i : ℝ) = 1 + ∑ c ∈ t.ch i, (t.N c : ℝ) := by rw [t.N_add i]; push_cast; rfl
  have hz0 : ∀ v, q ∉ t.down v → t.z q v = t.S v := fun v hv => by simp [z, be, hv]
  have hz1 : ∀ v, q ∈ t.down v → t.z q v = t.S v - t.sg v * (t.tot / 2) := fun v hv => by
    simp [z, be, hv]
  by_cases hiq : q ∈ t.down i
  swap
  · -- no part of the cycle at or below `i`
    have hir : i ≠ t.root := fun e => hiq (by rw [e, down_root]; exact mem_univ _)
    have hne : i ≠ q := fun e => hiq (e ▸ t.mem_down.2 (t.desc_refl _))
    have hc : ∀ c ∈ t.ch i, q ∉ t.down c := fun c hc h => hiq (by
      rw [down_eq]; exact mem_insert_of_mem (mem_biUnion.2 ⟨c, hc, h⟩))
    have h1 : ∑ c ∈ t.ch i, |t.z q c| ≤ ∑ c ∈ t.ch i, (t.N c : ℝ) :=
      sum_le_sum fun c h => by rw [hz0 c (hc c h)]; exact t.S_abs c
    have h2 := t.S_abs' i
    have h3 : (t.N i : ℝ) + 3 ≤ k := by
      rw [hkdef]; exact_mod_cast t.N_le q hir hqr hsq hiq
    rw [hz0 i hiq]
    simp only [hir, hne, ne_eq, not_false_iff, ite_true, ite_false, add_zero, mul_zero]
    rcases le_max_iff.1 h2 with h | h <;> linarith
  -- the branches away from the cycle
  let C0 := {c ∈ t.ch i | q ∉ t.down c}
  have hC0 : C0 ⊆ t.ch i := filter_subset _ _
  set T : ℝ := ∑ c ∈ C0, (t.N c : ℝ) with hT
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hb := t.branch_bound hC0
  have hs0 : ∑ c ∈ C0, |t.z q c| ≤ T := sum_le_sum fun c hc => by
    rw [hz0 c (mem_filter.1 hc).2]; exact t.S_abs c
  have fin : ∀ x y : ℝ, |x + y| ≤ max 1 (T - 1) → |x - y| ≤ k - 3 - T →
      T + (|x| + |y|) ≤ 2 * m - 7 := by
    intro x y h1 h2
    have h3 := two_abs h1 h2
    have h4 : T ≤ k - 3 := by have := abs_nonneg (x - y); linarith
    rcases le_max_iff.1 h3 with h | h
    · rcases le_max_iff.1 h with h | h <;> linarith
    · linarith
  have hbe := t.be_add q i
  have hbei : t.be q i = 1 := by simp [be, hiq]
  by_cases hne : i = q
  · -- the extra edge ends here
    have hir : i ≠ t.root := hne ▸ hqr
    have hall : t.ch i = C0 := by
      refine (filter_true_of_mem fun c hc h => ?_).symm
      have h5 : ∑ c ∈ t.ch i, t.be q c = 0 := by
        rw [hbei] at hbe; simp only [hne, ite_true] at hbe ⊢; linarith
      have := (sum_eq_zero_iff_of_nonneg fun c _ => by unfold be; split_ifs <;> norm_num).1 h5 c hc
      simp [be, h] at this
    have hsi : t.sg i = 1 := by rw [hne, hsq]
    have e1 : t.z q i = t.S i - t.tot / 2 := by rw [hz1 i hiq, hsi]; ring
    have h6 := fin (t.z q i) (t.tot / 2) (by
        rw [e1, sub_add_cancel]
        have := t.S_add i
        rw [hall] at this
        rwa [show t.S i = 1 - ∑ c ∈ C0, t.S c by linarith]) (by
        have h7 := t.S_compl_add_one hir
        have : t.z q i - t.tot / 2 = -(t.sg i * t.tot - t.S i) := by rw [e1, hsi]; ring
        rw [this, abs_neg, S_compl, abs_mul, sg_abs, one_mul]
        have hp : t.par i ∈ (t.down i)ᶜ := by
          rw [mem_compl, mem_down]; exact t.not_desc_child hir rfl
        have hr : t.root ∈ (t.down i)ᶜ := by rw [mem_compl]; exact t.not_mem_down_root hir
        refine (t.sg_sum_opp hp hr ?_).trans ?_
        · rw [t.sg_par hir, hsi]; simp [sg, t.dep_root]
        · rw [card_compl, Nat.cast_sub (card_le_univ _)]
          have : (t.N i : ℝ) = 1 + T := by rw [hN, hall]
          unfold N at this
          rw [this]; linarith)
    rw [hall]
    rw [ite_eq_left hir, ite_eq_right hir, ite_eq_left hne, zero_add, mul_one]
    linarith
  · -- one child `c'` with `q` below it
    have h5 : ∑ c ∈ t.ch i, t.be q c = 1 := by
      rw [hbei] at hbe; simp only [hne, ite_false, zero_add] at hbe; exact hbe.symm
    obtain ⟨c', hc', hqc⟩ : ∃ c ∈ t.ch i, q ∈ t.down c := by
      by_contra! h
      rw [sum_eq_zero fun c hc => by simp [be, h c hc]] at h5
      norm_num at h5
    obtain ⟨cr, cp⟩ := t.mem_ch.1 hc'
    have hC1 : (t.ch i).erase c' = C0 := by
      ext c
      rw [mem_erase, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun h3 => h1 ?_⟩
        obtain ⟨a1, a2⟩ := t.mem_ch.1 h2
        exact (t.child_unique a1 a2 (t.mem_down.1 h3)).2.trans
          (t.child_unique cr cp (t.mem_down.1 hqc)).2.symm
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h2 (e ▸ hqc), h1⟩
    have e2 : ∑ c ∈ t.ch i, |t.z q c| = |t.z q c'| + ∑ c ∈ C0, |t.z q c| := by
      rw [← hC1]; exact (add_sum_erase _ (fun c => |t.z q c|) hc').symm
    have e3 : (t.N i : ℝ) = 1 + t.N c' + T := by rw [hN, ← add_sum_erase _ _ hc', hC1]; ring
    have e4 : t.S i + t.S c' = 1 - ∑ c ∈ C0, t.S c := by
      have := t.S_add i
      rw [← add_sum_erase _ _ hc', hC1] at this; linarith
    have hsc : t.sg c' = -t.sg i := by have := t.sg_par cr; rw [cp] at this; linarith
    have e5 : t.z q c' = t.S c' + t.sg i * (t.tot / 2) := by rw [hz1 c' hqc, hsc]; ring
    have h9 := t.S_sub_one c'
    by_cases hir : i = t.root
    · have hsi : t.sg i = 1 := by simp [sg, hir, t.dep_root]
      have hSi : t.S i = t.tot := by rw [hir, S_root]
      have h6 := fin (t.z q c') (t.tot / 2) (by
          rw [e5, hsi]
          rw [show t.S c' + 1 * (t.tot / 2) + t.tot / 2 = t.S i + t.S c' by rw [hSi]; ring, e4]
          exact hb) (by
          rw [e5, hsi, one_mul, add_sub_cancel_right]
          rw [S, abs_mul, sg_abs, one_mul]
          refine (t.sg_sum_opp (t.mem_down.2 (t.desc_refl c')) hqc (by rw [hsc, hsi, hsq])).trans ?_
          have h11 : (t.N c' : ℝ) = k - 1 - T := by
            have : (t.N i : ℝ) = k := by rw [N, hir, down_root, card_univ]
            linarith
          unfold N at h11
          rw [h11]; linarith)
      rw [e2]
      simp only [hir, hqr.symm, ne_eq, not_true, ite_true, ite_false, add_zero, zero_add, mul_one]
      linarith
    · have e6 := hz1 i hiq
      have h6 := fin (t.z q c') (t.z q i) (by
          rw [e5, e6]
          rw [show t.S c' + t.sg i * (t.tot / 2) + (t.S i - t.sg i * (t.tot / 2)) =
            t.S i + t.S c' by ring, e4]
          exact hb) (by
          have h7 := t.S_compl_add_one hir
          rw [e5, e6]
          rw [abs_le] at h7 h9 ⊢
          constructor <;> linarith [h7.1, h7.2, h9.1, h9.2])
      rw [e2]
      simp only [hir, hne, ne_eq, not_false_iff, ite_true, ite_false, add_zero, mul_zero]
      linarith

end Rooted
end ProductCycles
