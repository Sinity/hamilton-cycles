import CubeCount.Expansion
import CubeCount.Walks

/-! # Traces of alternating walks -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of the squares of the entries. -/
def hs (X : Matrix V V ℝ) : ℝ := ∑ a, ∑ b, X a b ^ 2

theorem hs_nonneg (X : Matrix V V ℝ) : 0 ≤ hs X := by unfold hs; positivity

theorem hs_eq (X : Matrix V V ℝ) : hs X = trace (X * Xᵀ) := by
  simp [hs, trace, Matrix.mul_apply, sq]

theorem hs_transpose (X : Matrix V V ℝ) : hs Xᵀ = hs X := by
  rw [hs, hs, sum_comm]; rfl

theorem trace_mul_sq (X Y : Matrix V V ℝ) : trace (X * Y) ^ 2 ≤ hs X * hs Y := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) (fun p => X p.1 p.2) (fun p => Y p.2 p.1)
  rw [← hs_transpose Y]
  simp only [hs, trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  simpa only [Fintype.sum_prod_type] using h

theorem trace_mul_le {X Y : Matrix V V ℝ} (h : hs X = hs Y) : trace (X * Y) ≤ hs X := by
  have h1 := trace_mul_sq X Y
  rw [← h, ← sq] at h1
  exact abs_le_of_sq_le_sq' h1 (hs_nonneg X) |>.2

theorem hs_gram (X : Matrix V V ℝ) : hs (X * Xᵀ) = hs (Xᵀ * X) := by
  rw [hs_eq, hs_eq]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `‖X²‖ ≤ ‖Xᵀ X‖`. -/
theorem hs_sq_le (X : Matrix V V ℝ) : hs (X * X) ≤ hs (Xᵀ * X) := by
  have h1 : hs (X * X) = trace ((Xᵀ * X) * (X * Xᵀ)) := by
    rw [hs_eq, transpose_mul, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc X X,
      ← Matrix.mul_assoc]
  rw [h1]
  exact trace_mul_le (hs_gram X).symm

/-- `‖X⁴‖ ≤ ‖(Xᵀ X)²‖`. -/
theorem hs_four_le (X : Matrix V V ℝ) : hs (X * X * (X * X)) ≤ hs (Xᵀ * X * (Xᵀ * X)) := by
  refine (hs_sq_le (X * X)).trans ?_
  set P := Xᵀ * X with hP
  set Q := X * Xᵀ with hQ
  have hPt : Pᵀ = P := by rw [hP, transpose_mul, transpose_transpose]
  have hQt : Qᵀ = Q := by rw [hQ, transpose_mul, transpose_transpose]
  have h1 : hs ((X * X)ᵀ * (X * X)) = trace ((P * Q) * (P * Q)) := by
    rw [hs_eq, hP, hQ]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : hs (P * Q) = trace ((P * P) * (Q * Q)) := by
    rw [← hs_transpose, hs_eq, transpose_transpose, transpose_mul, hPt, hQt]
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : hs (Q * Q) = hs (P * P) := by
    rw [hs_eq, hs_eq, hP, hQ]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  refine (trace_mul_le rfl).trans ?_
  rw [h2]
  exact trace_mul_le h3.symm

/-- Multiplication by a nonnegative matrix with small row and column sums. -/
theorem hs_mul_le {M : Matrix V V ℝ} (h0 : ∀ a b, 0 ≤ M a b) {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ a, ∑ b, M a b ≤ κ) (hc : ∀ b, ∑ a, M a b ≤ κ) (X : Matrix V V ℝ) :
    hs (X * M) ≤ κ ^ 2 * hs X := by
  rw [hs, hs, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h1 : ∀ c, (X * M) a c ^ 2 ≤ κ * ∑ b, X a b ^ 2 * M b c := by
    intro c
    rw [Matrix.mul_apply]
    have h2 := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun b => X a b * √(M b c)) fun b => √(M b c)
    have e1 : ∀ b, X a b * √(M b c) * √(M b c) = X a b * M b c := fun b => by
      rw [mul_assoc, Real.mul_self_sqrt (h0 b c)]
    have e2 : ∀ b, (X a b * √(M b c)) ^ 2 = X a b ^ 2 * M b c := fun b => by
      rw [mul_pow, Real.sq_sqrt (h0 b c)]
    have e3 : ∀ b, √(M b c) ^ 2 = M b c := fun b => Real.sq_sqrt (h0 b c)
    simp only [e1, e2, e3] at h2
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hc c)
      (sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (h0 b c))
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (hr b) (sq_nonneg _)

theorem hs_mul_pow_le {M : Matrix V V ℝ} (h0 : ∀ a b, 0 ≤ M a b) {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ a, ∑ b, M a b ≤ κ) (hc : ∀ b, ∑ a, M a b ≤ κ) (X : Matrix V V ℝ) (n : ℕ) :
    hs (X * M ^ n) ≤ (κ ^ n) ^ 2 * hs X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc]
    refine (hs_mul_le h0 hκ hr hc _).trans ?_
    calc κ ^ 2 * hs (X * M ^ n) ≤ κ ^ 2 * ((κ ^ n) ^ 2 * hs X) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg κ)
      _ = _ := by ring

/-- `tr M^(2k+n) ≤ κ^n ‖M^k‖²`. -/
theorem trace_pow_le {M : Matrix V V ℝ} (h0 : ∀ a b, 0 ≤ M a b) {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ a, ∑ b, M a b ≤ κ) (hc : ∀ b, ∑ a, M a b ≤ κ) (k n : ℕ) :
    trace (M ^ (k + (k + n))) ≤ κ ^ n * hs (M ^ k) := by
  have h1 := trace_mul_sq (M ^ k) (M ^ (k + n))
  rw [← pow_add] at h1
  have h2 := hs_mul_pow_le h0 hκ hr hc (M ^ k) n
  rw [← pow_add] at h2
  have h3 : trace (M ^ (k + (k + n))) ^ 2 ≤ (κ ^ n * hs (M ^ k)) ^ 2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (hs_nonneg _)).trans_eq ?_)
    ring
  exact (abs_le_of_sq_le_sq' h3 (mul_nonneg (pow_nonneg hκ n) (hs_nonneg _))).2

theorem hs_mono {X Y : Matrix V V ℝ} (h0 : ∀ a b, 0 ≤ X a b) (h : ∀ a b, X a b ≤ Y a b) :
    hs X ≤ hs Y :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => pow_le_pow_left₀ (h0 a b) (h a b) 2

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

theorem alt_row {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {σ : Perm V}
    (hσ : σ ∈ mats Γ ∅) (b : V) : ∑ c, alt Γ σ b c ≤ (D : ℝ) - 1 := by
  obtain ⟨s1, s2, _⟩ := mem_mats.mp hσ
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases h : σ b = b
  · rw [sum_eq_zero fun c _ => by rw [alt, Matrix.of_apply]; simp [h]]
    linarith
  have h1 : ∑ c, alt Γ σ b c = #{c | σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c} := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [alt, Matrix.of_apply]
    simp
  have h2 : (univ.filter fun c => σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c) ⊆
      (univ.filter fun u => Γ.Adj (σ b) u).erase b := by
    intro c hc
    obtain ⟨_, _, a, d⟩ := (mem_filter.mp hc).2
    exact mem_erase.mpr ⟨d.symm, mem_filter.mpr ⟨mem_univ _, a⟩⟩
  have h3 := card_le_card h2
  rw [card_erase_of_mem (by simpa using (s2 b h).symm), hreg] at h3
  rw [h1]
  have h4 : ((#{c | σ b ≠ b ∧ σ c ≠ c ∧ Γ.Adj (σ b) c ∧ b ≠ c} : ℕ) : ℝ) ≤ (D - 1 : ℕ) := by
    exact_mod_cast h3
  rwa [Nat.cast_sub hD, Nat.cast_one] at h4

theorem hs_alt_le {D : ℕ} (hD : 0 < D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) {σ : Perm V}
    (hσ : σ ∈ mats Γ ∅) : hs (alt Γ σ) ≤ Fintype.card V * ((D : ℝ) - 1) := by
  have h1 : ∀ b c, alt Γ σ b c ^ 2 = alt Γ σ b c := fun b c => by
    rw [alt, Matrix.of_apply]; split_ifs <;> simp
  simp only [hs, h1]
  refine (sum_le_sum fun b _ => alt_row hD hreg hσ b).trans_eq ?_
  simp [mul_sub]

variable (Γ) in
/-- The adjacency matrix. -/
def adjm : Matrix V V ℝ := Matrix.of fun a b => if Γ.Adj a b then 1 else 0

theorem adjm_nonneg (a b : V) : 0 ≤ adjm Γ a b := by
  rw [adjm, Matrix.of_apply]; split_ifs <;> simp

theorem adjm_pow_nonneg (n : ℕ) : ∀ a b : V, 0 ≤ (adjm Γ ^ n) a b := by
  induction n with
  | zero => intro b c; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ n ih =>
    intro b c
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih b k) (adjm_nonneg k c)

theorem adjm_transpose : (adjm Γ)ᵀ = adjm Γ := by
  ext a b; simp [adjm, Γ.adj_comm]

theorem hs_adjm_pow (n : ℕ) : hs (adjm Γ ^ n) = trace (adjm Γ ^ (2 * n)) := by
  rw [hs_eq, transpose_pow, adjm_transpose, ← pow_add, two_mul]

theorem gram_le {σ : Perm V} (c c' : V) : ((alt Γ σ)ᵀ * alt Γ σ) c c' ≤ (adjm Γ ^ 2) c c' := by
  rw [sq, Matrix.mul_apply, Matrix.mul_apply]
  simp only [transpose_apply]
  rw [← Equiv.sum_comp σ (fun u => adjm Γ c u * adjm Γ u c')]
  refine sum_le_sum fun b _ => mul_le_mul ?_ ?_ (alt_nonneg σ b c') (adjm_nonneg _ _)
  · rw [alt, adjm, Matrix.of_apply, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.2.2.1.symm h2
    · exact zero_le_one
    · exact le_rfl
  · rw [alt, adjm, Matrix.of_apply, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.2.2.1 h2
    · exact zero_le_one
    · exact le_rfl

theorem gram_nonneg {σ : Perm V} (c c' : V) : 0 ≤ ((alt Γ σ)ᵀ * alt Γ σ) c c' := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun b _ => mul_nonneg (alt_nonneg σ b c) (alt_nonneg σ b c')

theorem hs_alt_two (σ : Perm V) : hs (alt Γ σ ^ 2) ≤ trace (adjm Γ ^ 4) := by
  rw [sq]
  refine (hs_sq_le _).trans ((hs_mono gram_nonneg gram_le).trans_eq (hs_adjm_pow 2))

theorem hs_alt_four (σ : Perm V) : hs (alt Γ σ ^ 4) ≤ trace (adjm Γ ^ 8) := by
  have e : alt Γ σ ^ 4 = alt Γ σ * alt Γ σ * (alt Γ σ * alt Γ σ) := by
    rw [← sq, ← sq, ← pow_mul]
  rw [e]
  refine (hs_four_le _).trans (le_trans ?_ (hs_adjm_pow 4).le)
  refine hs_mono (fun a b => ?_) fun a b => ?_
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (gram_nonneg _ _) (gram_nonneg _ _)
  · rw [show adjm Γ ^ 4 = adjm Γ ^ 2 * adjm Γ ^ 2 by rw [← pow_add], Matrix.mul_apply,
      Matrix.mul_apply]
    exact sum_le_sum fun k _ => mul_le_mul (gram_le _ _) (gram_le _ _) (gram_nonneg _ _)
      (adjm_pow_nonneg 2 _ _)

/-- Walks in a subgraph of the cube. -/
theorem adjm_pow_le {q : ℕ} {φ : V → Fin q → Bool} (hφ : Function.Injective φ)
    (hcube : ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)) (n : ℕ) : ∀ a b : V, (adjm Γ ^ n) a b ≤
      #{w : Fin n → Fin q | vec (φ a) + ∑ k, (Pi.single (w k) 1 : Fin q → ZMod 2) = vec (φ b)} := by
  induction n with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : (univ.filter fun w : Fin 0 → Fin q => vec (φ a) +
          ∑ k, (Pi.single (w k) 1 : Fin q → ZMod 2) = vec (φ a)) = univ := by ext w; simp
      rw [this]; simp
    · positivity
  | succ n ih =>
    intro a b
    rw [pow_succ', Matrix.mul_apply]
    classical
    have h1 : ∑ c, adjm Γ a c * (adjm Γ ^ n) c b ≤ ∑ c with Γ.Adj a c,
        (#{w : Fin n → Fin q | vec (φ c) + ∑ k, (Pi.single (w k) 1 : Fin q → ZMod 2) =
          vec (φ b)} : ℝ) := by
      rw [sum_filter]
      refine sum_le_sum fun c _ => ?_
      rw [adjm, Matrix.of_apply]
      split_ifs
      · rw [one_mul]; exact ih c b
      · rw [zero_mul]
    refine h1.trans ?_
    rw [← Nat.cast_sum, Nat.cast_le, ← card_sigma]
    rcases isEmpty_or_nonempty (Fin q) with hq | hq
    · have : (univ.filter fun c => Γ.Adj a c) = ∅ := by
        ext c
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h
        obtain ⟨i, _⟩ := hcube a c h
        exact hq.elim i
      rw [this]; simp
    choose! d hd using hcube
    refine card_le_card_of_injOn (fun p => Fin.cons (d a p.1) p.2) ?_ ?_
    · rintro ⟨c, w⟩ hp
      obtain ⟨h2, h3⟩ := mem_sigma.mp hp
      have h4 := hd a c (mem_filter.mp h2).2
      have h5 := (mem_filter.mp h3).2
      simp only at h4 h5
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Fin.sum_univ_succ, ← add_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← vec_flip, ← h4, h5]
    · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hp' h
      have h2 := hd a c (mem_filter.mp (mem_sigma.mp hp).1).2
      have h2' := hd a c' (mem_filter.mp (mem_sigma.mp hp').1).2
      simp only at h2 h2' h
      obtain ⟨h3, h4⟩ := Fin.cons_inj.mp h
      have h5 : c = c' := hφ (by rw [h2, h2', h3])
      subst h5
      rw [h4]

theorem trace_adjm_le {q : ℕ} {φ : V → Fin q → Bool} (hφ : Function.Injective φ)
    (hcube : ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)) (n : ℕ) :
    trace (adjm Γ ^ n) ≤ Fintype.card V * √(n * q) ^ n := by
  rw [trace]
  refine (sum_le_sum fun a _ => (?_ : (adjm Γ ^ n).diag a ≤ √(n * q) ^ n)).trans_eq (by simp)
  refine le_trans ((adjm_pow_le hφ hcube n a a).trans_eq ?_) (card_evenWords_le q n)
  rw [evenWords]
  congr 2
  ext w
  simp

theorem trace_alt_nonneg (σ : Perm V) (r : ℕ) : 0 ≤ trace (alt Γ σ ^ r) :=
  sum_nonneg fun c _ => alt_pow_nonneg σ r c c

/-- The traces of long alternating walks. -/
theorem trace_alt_le {D q : ℕ} (hD : 2 ≤ D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) (hq : q ≤ 4 * D)
    {φ : V → Fin q → Bool} (hφ : Function.Injective φ)
    (hcube : ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)) {σ : Perm V} (hσ : σ ∈ mats Γ ∅) {κ : ℝ}
    (hκ : κ = D - 1) :
    trace (alt Γ σ ^ 3) ≤ Fintype.card V * (32 * √κ / κ ^ 2) * κ ^ 3 ∧
    (∀ r, 4 ≤ r → trace (alt Γ σ ^ r) ≤ Fintype.card V * (1024 / κ ^ 2) * κ ^ r) ∧
    ∀ r, 8 ≤ r → trace (alt Γ σ ^ r) ≤ Fintype.card V * (2 ^ 24 / κ ^ 4) * κ ^ r := by
  have hD0 : 0 < D := by omega
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  have hq' : (q : ℝ) ≤ 8 * κ := by
    have : (q : ℝ) ≤ 4 * D := by exact_mod_cast hq
    rw [hκ]; linarith
  have hr := fun b => alt_row hD0 hreg hσ b
  have hc := fun b => alt_col hD0 hreg hσ b
  rw [← hκ] at hr hc
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have h2 : hs (alt Γ σ ^ 2) ≤ N * (32 * κ) ^ 2 := by
    refine (hs_alt_two σ).trans ((trace_adjm_le hφ hcube 4).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hN0
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    push_cast; linarith
  have h4 : hs (alt Γ σ ^ 4) ≤ N * (64 * κ) ^ 4 := by
    refine (hs_alt_four σ).trans ((trace_adjm_le hφ hcube 8).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hN0
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    push_cast; linarith
  refine ⟨?_, fun r hr4 => ?_, fun r hr8 => ?_⟩
  · have h1 := hs_alt_le hD0 hreg hσ
    rw [← hκ] at h1
    have h3 := trace_mul_sq (alt Γ σ) (alt Γ σ ^ 2)
    rw [← pow_succ'] at h3
    have h5 : trace (alt Γ σ ^ (2 + 1)) ^ 2 ≤ (N * (32 * √κ / κ ^ 2) * κ ^ 3) ^ 2 := by
      refine h3.trans ((mul_le_mul h1 h2 (hs_nonneg _) (by positivity)).trans_eq ?_)
      have : √κ ^ 2 = κ := Real.sq_sqrt hκ0.le
      field_simp
      rw [this]
      ring
    exact (abs_le_of_sq_le_sq' h5 (by positivity)).2
  · obtain ⟨n, rfl⟩ : ∃ n, r = 2 + (2 + n) := ⟨r - 4, by omega⟩
    refine (trace_pow_le (alt_nonneg σ) hκ0.le hr hc 2 n).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [pow_add, pow_add]
    field_simp
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, r = 4 + (4 + n) := ⟨r - 8, by omega⟩
    refine (trace_pow_le (alt_nonneg σ) hκ0.le hr hc 4 n).trans ?_
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [pow_add, pow_add]
    field_simp
    norm_num

/-- The sum over alternating closed walks in `unmatched_lower`, except for squares. -/
theorem alt_sum_le {D q : ℕ} (hD : 2 ≤ D) (hreg : ∀ v, #{u | Γ.Adj v u} = D) (hq : q ≤ 4 * D)
    {φ : V → Fin q → Bool} (hφ : Function.Injective φ)
    (hcube : ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)) {σ : Perm V} (hσ : σ ∈ mats Γ ∅) {κ : ℝ}
    (hκ : κ = D - 1) {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hs : κ * y = 1 - x) (M : ℕ) :
    ∑ i ∈ range M, y ^ (i + 1) * ∑ l ∈ range i, κ ^ l * trace (alt Γ σ ^ (i - l + 1)) ≤
      1 / x * (y ^ 2 * trace (alt Γ σ ^ 2) + (1 - x) ^ 2 * (Fintype.card V *
        (32 * √κ / κ ^ 2 + 4096 / κ ^ 2 + 2 ^ 24 / κ ^ 4 / x))) := by
  obtain ⟨b3, b4, b8⟩ := trace_alt_le hD hreg hq hφ hcube hσ hκ
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set τ : ℕ → ℝ := fun r => trace (alt Γ σ ^ r) with hτ
  have τ0 : ∀ r, 0 ≤ τ r := fun r => trace_alt_nonneg σ r
  have hs0 : 0 ≤ 1 - x := by linarith
  have ypow : ∀ r, ∀ c : ℝ, y ^ r * (N * c * κ ^ r) = (1 - x) ^ r * (N * c) := fun r c => by
    rw [← hs]; ring
  -- summation over `r = i - l + 1` first
  have h1 : ∑ i ∈ range M, y ^ (i + 1) * ∑ l ∈ range i, κ ^ l * τ (i - l + 1) ≤
      ∑ l ∈ range M, ∑ r ∈ Ico 2 (M + 9), (1 - x) ^ l * (y ^ r * τ r) := by
    simp only [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_le_sum_of_injOn (fun p => ⟨p.2, p.1 - p.2 + 1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, l⟩ hp ⟨i', l'⟩ hp' h
      have a := mem_range.mp (mem_sigma.mp hp).2
      have b := mem_range.mp (mem_sigma.mp hp').2
      simp only [Sigma.mk.injEq, heq_eq_eq] at h a b
      obtain ⟨h3, h4⟩ := h
      subst h3
      have : i = i' := by omega
      subst this; rfl
    · intro z hz
      obtain ⟨⟨i, l⟩, hp, rfl⟩ := mem_image.mp hz
      have a := mem_range.mp (mem_sigma.mp hp).2
      have b := mem_range.mp (mem_sigma.mp hp).1
      simp only at a b
      exact mem_sigma.mpr ⟨mem_range.mpr (by simp only; omega), mem_Ico.mpr (by simp only; omega)⟩
    · rintro ⟨i, l⟩ hp
      have a := mem_range.mp (mem_sigma.mp hp).2
      simp only at a ⊢
      refine le_of_eq ?_
      rw [← hs, mul_pow]
      obtain ⟨n, rfl⟩ : ∃ n, i = l + n := ⟨i - l, by omega⟩
      rw [show l + n - l + 1 = n + 1 by omega]
      ring
    · intro z _ _
      exact mul_nonneg (pow_nonneg hs0 _) (mul_nonneg (pow_nonneg hy _) (τ0 _))
  -- the sum over `r`
  have h2 : ∑ r ∈ Ico 2 (M + 9), y ^ r * τ r ≤ y ^ 2 * τ 2 + (1 - x) ^ 2 * (N *
        (32 * √κ / κ ^ 2 + 4096 / κ ^ 2 + 2 ^ 24 / κ ^ 4 / x)) := by
    have hN0 : 0 ≤ N := by positivity
    have e1 : ∑ r ∈ Ico 2 (M + 9), y ^ r * τ r = y ^ 2 * τ 2 + (y ^ 3 * τ 3 +
        (∑ r ∈ Ico 4 8, y ^ r * τ r + ∑ r ∈ Ico 8 (M + 9), y ^ r * τ r)) := by
      rw [sum_Ico_consecutive _ (by norm_num) (by omega),
        sum_eq_sum_Ico_succ_bot (show 2 < M + 9 by omega),
        sum_eq_sum_Ico_succ_bot (show 2 + 1 < M + 9 by omega)]
    have p2 : ∀ r, 2 ≤ r → (1 - x) ^ r ≤ (1 - x) ^ 2 := fun r hr =>
      pow_le_pow_of_le_one hs0 (by linarith) hr
    have f3 : y ^ 3 * τ 3 ≤ (1 - x) ^ 2 * (N * (32 * √κ / κ ^ 2)) := by
      refine (mul_le_mul_of_nonneg_left b3 (by positivity)).trans ?_
      rw [ypow]
      exact mul_le_mul_of_nonneg_right (p2 3 (by norm_num)) (by positivity)
    have f4 : ∑ r ∈ Ico 4 8, y ^ r * τ r ≤ (1 - x) ^ 2 * (N * (4096 / κ ^ 2)) := by
      have : ∀ r ∈ Ico 4 8, y ^ r * τ r ≤ (1 - x) ^ 2 * (N * (1024 / κ ^ 2)) := by
        intro r hr
        have hr4 := (mem_Ico.mp hr).1
        refine (mul_le_mul_of_nonneg_left (b4 r hr4) (by positivity)).trans ?_
        rw [ypow]
        exact mul_le_mul_of_nonneg_right (p2 r (by omega)) (by positivity)
      refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
      simp only [Nat.card_Ico, nsmul_eq_mul]
      push_cast; ring
    have f8 : ∑ r ∈ Ico 8 (M + 9), y ^ r * τ r ≤ (1 - x) ^ 2 * (N * (2 ^ 24 / κ ^ 4 / x)) := by
      have : ∀ r ∈ Ico 8 (M + 9), y ^ r * τ r ≤ (1 - x) ^ r * (N * (2 ^ 24 / κ ^ 4)) := by
        intro r hr
        refine (mul_le_mul_of_nonneg_left (b8 r (mem_Ico.mp hr).1) (by positivity)).trans ?_
        rw [ypow]
      refine (sum_le_sum this).trans ?_
      rw [← sum_mul]
      have g1 := geom_sum_Ico_le_of_lt_one (x := 1 - x) (m := 8) (n := M + 9) hs0 (by linarith)
      rw [sub_sub_cancel] at g1
      have g2 : (1 - x) ^ 8 / x ≤ (1 - x) ^ 2 / x := div_le_div_of_nonneg_right (p2 8 (by norm_num)) hx.le
      calc _ ≤ (1 - x) ^ 2 / x * (N * (2 ^ 24 / κ ^ 4)) :=
            mul_le_mul_of_nonneg_right (g1.trans g2) (by positivity)
        _ = _ := by field_simp
    rw [e1]
    have e2 : (1 - x) ^ 2 * (N * (32 * √κ / κ ^ 2 + 4096 / κ ^ 2 + 2 ^ 24 / κ ^ 4 / x)) =
        (1 - x) ^ 2 * (N * (32 * √κ / κ ^ 2)) + (1 - x) ^ 2 * (N * (4096 / κ ^ 2)) +
          (1 - x) ^ 2 * (N * (2 ^ 24 / κ ^ 4 / x)) := by ring
    rw [e2]
    linarith
  refine h1.trans ?_
  simp only [← mul_sum]
  rw [← sum_mul]
  have g0 : ∑ l ∈ range M, (1 - x) ^ l ≤ 1 / x := by
    have := geom_sum_Ico_le_of_lt_one (x := 1 - x) (m := 0) (n := M) hs0 (by linarith)
    rw [sub_sub_cancel, pow_zero] at this
    rwa [range_eq_Ico]
  refine mul_le_mul g0 h2 ?_ (by positivity)
  exact sum_nonneg fun r _ => mul_nonneg (pow_nonneg hy _) (τ0 _)

end
end CubeCount
