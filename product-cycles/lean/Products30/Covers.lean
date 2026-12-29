import Products30.Lower
import Products30.Weights

/-!
# The exact number of factors for covers
-/

namespace ProductCycles
open Finset SimpleGraph

theorem ratio_nonneg {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) ≤ 1 - 2 / m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [sub_nonneg, div_le_one (by linarith)]; exact hm'

/-- Splitting off an admissible factor and two groups. -/
theorem exists_split {d r s : ℕ} (hd : 1 + (r + s) = d) {V : Fin d → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i)) (i₀ : Fin d) :
    ∃ e : (Fin 1 ⊕ (Fin r ⊕ Fin s)) ≃ Fin d, e (.inl 0) = i₀ ∧
      Nonempty (boxPi G ≃g G (e (.inl 0)) □ (boxPi (fun i => G (e (.inr (.inl i)))) □
        boxPi (fun i => G (e (.inr (.inr i)))))) := by
  obtain ⟨e, he⟩ := exists_front (β := Fin r ⊕ Fin s) i₀ (by simpa using hd)
  exact ⟨e, he, ⟨(boxPiCongr G e).trans ((boxPiSum _).trans
    (boxProdCongr (boxPiUnique _) (boxPiSum _)))⟩⟩

theorem cover_forces {m : ℕ} (hm : 5 ≤ m) :
    Forces HasCover m (1 + ⌈Real.log (2 * m - 7) / a m⌉₊) := by
  intro d hd V _ _ G hG hA
  obtain ⟨i₀, hA⟩ := hA
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  set r := ⌈Real.log (2 * m - 7) / a m⌉₊ with hr
  obtain ⟨e, he, ⟨f⟩⟩ := exists_split (r := r) (s := d - 1 - r) (by omega) G i₀
  rw [← he] at hA
  choose T hTG hT using fun i => (hG i).1.exists_isTree_le
  have h1 := good_boxPi (m := m) r (by omega) _ (fun i => T (e (.inr (.inl i))))
    fun i => ⟨hT _, (hG _).2⟩
  have h2 := cover_of_good hm (hG (e (.inl 0))).1 hA (hG _).2.2
    (pow_nonneg (ratio_nonneg (by omega)) r)
    ((ceil_le_iff (by omega) (by linarith)).1 hr.symm.le) h1
  have h3 : HasCover (G (e (.inl 0)) □ boxPi (fun i => G (e (.inr (.inl i))))) :=
    HasCover.mono (boxProd_mono le_rfl (boxPi_mono fun i => hTG _)) h2
  exact ((h3.prod _).iso (boxProdAssoc _ _ _)).iso f.symm

/-! ### At most four vertices -/

/-- For a matrix of adjacencies: connected and admissible implies a cover. -/
def SmallOK (k : ℕ) (M : Fin k → Fin k → Bool) : Prop :=
  (∀ S : Fin k → Bool, (∃ i, S i = true) → (∃ i, S i = false) →
    ∃ i j, S i = true ∧ S j = false ∧ M i j = true) →
  ((∀ c : Fin k → Bool, ∃ i j, M i j = true ∧ c i = c j) ∨
    ∃ c : Fin k → Bool, #{i | c i = true} = #{i | c i = false} ∧ ∀ i j, M i j = true → c i ≠ c j) →
  ∃ π : Equiv.Perm (Fin k), ∀ i, M i (π i) = true

instance (k : ℕ) (M : Fin k → Fin k → Bool) : Decidable (SmallOK k M) := by
  unfold SmallOK; infer_instance

theorem small_two : ∀ a : Bool, SmallOK 2 ![![false, a], ![a, false]] := by decide +kernel

theorem small_three : ∀ a b c : Bool,
    SmallOK 3 ![![false, a, b], ![a, false, c], ![b, c, false]] := by decide +kernel

theorem small_four : ∀ a b c d e f : Bool, SmallOK 4
    ![![false, a, b, c], ![a, false, d, e], ![b, d, false, f], ![c, e, f, false]] := by
  decide +kernel

theorem small_all {k : ℕ} (h2 : 2 ≤ k) (h4 : k ≤ 4) (M : Fin k → Fin k → Bool)
    (h : ∀ i, M i i = false) (hs : ∀ i j, M i j = M j i) : SmallOK k M := by
  obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · convert small_two (M 0 1) using 1
    funext i j; fin_cases i <;> fin_cases j <;> simp [h, hs 1 0]
  · convert small_three (M 0 1) (M 0 2) (M 1 2) using 1
    funext i j; fin_cases i <;> fin_cases j <;> simp [h, hs 1 0, hs 2 0, hs 2 1]
  · convert small_four (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) using 1
    funext i j
    fin_cases i <;> fin_cases j <;> simp [h, hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2]

theorem small_cover {A : Type} [Fintype A] [DecidableEq A] {F : SimpleGraph A} (hF : F.Connected)
    (hA : Admissible F) (h2 : 2 ≤ Fintype.card A) (h4 : Fintype.card A ≤ 4) : HasCover F := by
  classical
  let e := Fintype.equivFin A
  obtain ⟨π, hπ⟩ := small_all h2 h4 (fun i j => decide (F.Adj (e.symm i) (e.symm j)))
    (fun i => by simp) (fun i j => by simp [F.adj_comm]) (by
      rintro S ⟨i, hi⟩ ⟨j, hj⟩
      by_contra! hn
      have : ∀ x, F.Reachable (e.symm i) x → S (e x) = true := by
        rintro x ⟨p⟩
        have key : ∀ {u v} (p : F.Walk u v), S (e u) = true → S (e v) = true := by
          intro u v p
          induction p with
          | nil => exact id
          | @cons u v w h q ih =>
            intro hu
            refine ih ?_
            by_contra h'
            refine hn (e u) (e v) hu (by simpa using h') ?_
            simpa using h
        exact key p (by simpa using hi)
      have := this (e.symm j) (hF _ _)
      rw [e.apply_symm_apply, hj] at this
      exact absurd this (by simp)) (by
      rcases hA with hA | ⟨s, t, hs, hu, hc⟩
      · left
        intro c
        by_contra! hn
        refine hA (Colorable.mono (n := Fintype.card Bool) (by simp)
          (Coloring.mk (fun x => c (e x)) fun {x y} hxy => ?_ : F.Coloring Bool).colorable)
        exact hn (e x) (e y) (by simpa using hxy)
      · right
        have hdisj : Disjoint s t := by exact_mod_cast hs.disjoint
        have ht : ∀ x, x ∈ t ↔ x ∉ s := fun x =>
          ⟨fun h h' => Finset.disjoint_left.1 hdisj h' h, fun h =>
            (mem_union.1 (hu ▸ mem_univ x)).resolve_left h⟩
        refine ⟨fun i => decide (e.symm i ∈ s), ?_, fun i j hij => ?_⟩
        · have c1 : #{i | decide (e.symm i ∈ s) = true} = #s := by
            rw [← card_map e.toEmbedding]
            congr 1
            ext i; simp
          have c2 : #{i | decide (e.symm i ∈ s) = false} = #t := by
            rw [← card_map e.toEmbedding]
            congr 1
            ext i; simp [ht]
          rw [c1, c2, hc]
        · have hij' : F.Adj (e.symm i) (e.symm j) := by simpa using hij
          rcases hs.mem_of_adj hij' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1 : e.symm i ∈ s := by exact_mod_cast h1
            have h2 := (ht _).1 (by exact_mod_cast h2)
            simp [h1, h2]
          · have h1 := (ht _).1 (by exact_mod_cast h1)
            have h2 : e.symm j ∈ s := by exact_mod_cast h2
            simp [h1, h2])
  refine ⟨(e.trans π).trans e.symm, fun v => ?_⟩
  have := hπ (e v)
  simpa using this

theorem cover_forces_small {m : ℕ} (hm : m ≤ 4) : Forces HasCover m 1 := by
  intro d hd V _ _ G hG hA
  obtain ⟨i₀, hA⟩ := hA
  obtain ⟨e, he, ⟨f⟩⟩ := exists_split (r := 0) (s := d - 1) (by omega) G i₀
  rw [← he] at hA
  exact ((small_cover (hG _).1 hA (hG _).2.1 ((hG _).2.2.trans hm)).prod _).iso f.symm

/-- **Theorem 1.2 for covers.** -/
theorem coverThreshold : CoverThreshold := by
  refine ⟨fun m hm => ?_, fun m _ hm => ?_⟩
  · have h := isLeast_sInf (S := {t | 0 < t ∧ Forces HasCover m t})
      ⟨by omega, cover_forces hm⟩
    exact ⟨h, le_antisymm (h.2 ⟨by omega, cover_forces hm⟩) (cover_lower hm h.1.1 h.1.2)⟩
  · have h := isLeast_sInf (S := {t | 0 < t ∧ Forces HasCover m t})
      ⟨one_pos, cover_forces_small hm⟩
    exact ⟨h, le_antisymm (h.2 ⟨one_pos, cover_forces_small hm⟩) h.1.1⟩

end ProductCycles
