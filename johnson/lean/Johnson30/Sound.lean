/-
Soundness of the checker.
-/
import Johnson30.Checker
import Johnson30.Layers

namespace Johnson30

open Finset

/-! ### Transport along an injection -/

section transport

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem HConn.transport {D : Finset α} (e : α → β) (he : Set.InjOn e D) {x : ℕ}
    {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard x)
    (h : HConn adj ((D.image e).powersetCard x \ F.image (fun s => s.image e))) :
    HConn adj (D.powersetCard x \ F) := by
  set g : Finset β → Finset α := fun t => D.filter (fun a => e a ∈ t) with hg
  have g1 : ∀ s ⊆ D, g (s.image e) = s := by
    intro s hs
    ext a
    simp only [hg, mem_filter, mem_image]
    constructor
    · rintro ⟨ha, b, hb, hab⟩
      rwa [← he (hs hb) ha hab]
    · exact fun ha => ⟨hs ha, a, ha, rfl⟩
  have g2 : ∀ t ⊆ D.image e, (g t).image e = t := by
    intro t ht
    ext b
    simp only [hg, mem_filter, mem_image]
    constructor
    · rintro ⟨a, ⟨_, h⟩, rfl⟩; exact h
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (ht hb)
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  have gD : ∀ t, g t ⊆ D := fun t => filter_subset _ _
  have g3 : ∀ t ⊆ D.image e, #(g t) = #t := by
    intro t ht
    conv_rhs => rw [← g2 t ht]
    exact (card_image_of_injOn (he.mono (coe_subset.2 (gD t)))).symm
  have g4 : ∀ s t, g s \ g t = g (s \ t) := by
    intro s t; ext a; simp only [hg, mem_sdiff, mem_filter]; tauto
  have hsub : ∀ t ∈ (D.image e).powersetCard x \ F.image (fun s => s.image e), t ⊆ D.image e :=
    fun t ht => (mem_powersetCard.1 (mem_sdiff.1 ht).1).1
  have := h.image (r' := adj) g (fun s hs t ht hst => by
      rw [← g2 s (hsub s hs), ← g2 t (hsub t ht), hst]) (fun s hs t ht hst => by
      refine ⟨?_, ?_⟩
      · rw [g4, g3 _ (sdiff_subset.trans (hsub s hs))]; exact hst.1
      · rw [g4, g3 _ (sdiff_subset.trans (hsub t ht))]; exact hst.2)
  convert this using 1
  ext s
  simp only [mem_sdiff, mem_powersetCard, mem_image, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨s.image e, ⟨⟨image_subset_image h1, ?_⟩, fun t ht hst => ?_⟩, g1 s h1⟩
    · rw [card_image_of_injOn (he.mono (coe_subset.2 h1)), h2]
    · have htD := (mem_powersetCard.1 (hF ht)).1
      have : t = s := by rw [← g1 t htD, ← g1 s h1, hst]
      exact h3 (this ▸ ht)
  · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨⟨gD t, by rw [g3 t h1, h2]⟩, fun ht => h3 _ ht (g2 t h1)⟩

/-- It is enough to look at the ground set `{0, …, n-1}`. -/
theorem good_of_range {x y : ℕ}
    (h : ∀ F ⊆ (range (x + y)).powersetCard x, #F + 3 ≤ x * y →
      HConn adj ((range (x + y)).powersetCard x \ F)) : Good α x y := by
  intro D hD F hF hc
  let e : α → ℕ := fun a => if h : a ∈ D then (D.equivFinOfCardEq hD ⟨a, h⟩ : ℕ) else 0
  have he : Set.InjOn e D := by
    intro a ha b hb hab
    simp only [e, dite_eq_left (mem_coe.1 ha), dite_eq_left (mem_coe.1 hb)] at hab
    have := (D.equivFinOfCardEq hD).injective (Fin.ext hab)
    exact congrArg Subtype.val this
  have hi : D.image e = range (x + y) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      simp only [e, dite_eq_left ha, mem_range]
      exact (D.equivFinOfCardEq hD ⟨a, ha⟩).2
    · rw [card_image_of_injOn he, card_range, hD]
  refine HConn.transport e he hF ?_
  rw [hi]
  refine h _ ?_ (by have := card_image_le (s := F) (f := fun s => s.image e); omega)
  intro s hs
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  have := mem_powersetCard.1 (hF ht)
  refine mem_powersetCard.2 ⟨?_, ?_⟩
  · rw [← hi]; exact image_subset_image this.1
  · rw [card_image_of_injOn (he.mono (coe_subset.2 this.1)), this.2]

end transport

/-! ### Masks -/

/-- The set of a mask. -/
def ts (n m : ℕ) : Finset ℕ := (range n).filter (fun i => m.testBit i)

/-- The set of sets of a mask of masks. -/
def ds (n M : ℕ) : Finset (Finset ℕ) :=
  ((range (2 ^ n)).filter (fun m => M.testBit m)).image (ts n)

theorem mem_ts {n m i : ℕ} : i ∈ ts n m ↔ i < n ∧ m.testBit i = true := by simp [ts]

theorem mem_ds {n M : ℕ} {s : Finset ℕ} :
    s ∈ ds n M ↔ ∃ m < 2 ^ n, M.testBit m = true ∧ ts n m = s := by simp [ds, and_assoc]

theorem ts_sub (n m : ℕ) : ts n m ⊆ range n := filter_subset _ _

theorem ts_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : ts n a = ts n b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · have := congrArg (i ∈ ·) h
    simp only [mem_ts, hi, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]

theorem ts_surj {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) : ∃ m < 2 ^ n, ts n m = s := by
  have h : (range (2 ^ n)).image (ts n) = (range n).powerset := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨m, _, rfl⟩ := mem_image.1 ht
      exact mem_powerset.2 (ts_sub n m)
    · rw [card_powerset, card_range, card_image_of_injOn, card_range]
      intro a ha b hb hab
      exact ts_inj (mem_range.1 ha) (mem_range.1 hb) hab
  obtain ⟨m, hm, rfl⟩ := mem_image.1 (h ▸ mem_powerset.2 hs)
  exact ⟨m, mem_range.1 hm, rfl⟩

theorem ts_mem_ds {n M m : ℕ} (hm : m < 2 ^ n) : ts n m ∈ ds n M ↔ M.testBit m = true := by
  rw [mem_ds]
  constructor
  · rintro ⟨m', hm', h, he⟩; rwa [← ts_inj hm' hm he]
  · exact fun h => ⟨m, hm, h, rfl⟩

theorem testBit_flip (M a m : ℕ) :
    (Nat.xor M (Nat.shiftLeft 1 a)).testBit m = (M.testBit m ^^ decide (a = m)) := by
  change (M ^^^ (1 <<< a)).testBit m = _
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- Clearing the lowest one of a mask loses at most one element. -/
theorem card_clear (n x : ℕ) : #(ts n x) ≤ #(ts n (Nat.land x (Nat.pred x))) + 1 := by
  change #(ts n x) ≤ #(ts n (x &&& (x - 1))) + 1
  have hsub : ts n (x &&& (x - 1)) ⊆ ts n x := by
    intro i; simp only [mem_ts, Nat.testBit_and, Bool.and_eq_true]; tauto
  have h1 : #(ts n x \ ts n (x &&& (x - 1))) ≤ 1 := by
    have key : ∀ i j, i < j → x.testBit i = true → x.testBit j = true →
        (x - 1).testBit j = true := by
      intro i j hij hi hj
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hj ⊢
      have hr : 1 ≤ x % 2 ^ j := by
        by_contra h
        have h0 : x % 2 ^ j = 0 := by omega
        have := Nat.testBit_mod_two_pow x j i
        rw [h0, hi] at this
        simp [hij] at this
      have hd : (x - 1) / 2 ^ j = x / 2 ^ j := by
        have h2 := Nat.div_add_mod x (2 ^ j)
        have h3 := Nat.mod_lt x (Nat.two_pow_pos j)
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [mul_comm]; omega
        · rw [add_mul, mul_comm]; omega
      rw [hd]; exact hj
    refine card_le_one.2 fun i hi j hj => ?_
    simp only [mem_sdiff, mem_ts, Nat.testBit_and, Bool.and_eq_true, not_and] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (key i j h hi.1.2 hj.1.2) (hj.2 hj.1.1 hj.1.2)
    · exact h
    · exact absurd (key j i h hj.1.2 hi.1.2) (hi.2 hi.1.1 hi.1.2)
  have := card_sdiff_add_card_eq_card hsub
  omega

theorem adjB_sound {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n) (hne : u ≠ v)
    (hc : #(ts n u) = #(ts n v)) (h : adjB u v = true) : adj (ts n u) (ts n v) := by
  simp only [adjB] at h
  have h := Nat.eq_of_beq_eq_true h
  have h1 := card_clear n (Nat.xor u v)
  have h2 := card_clear n (Nat.land (Nat.xor u v) (Nat.pred (Nat.xor u v)))
  rw [h] at h2
  have h0 : ts n 0 = ∅ := by ext i; simp [mem_ts]
  rw [h0, card_empty] at h2
  have hx : ts n (Nat.xor u v) = (ts n u \ ts n v) ∪ (ts n v \ ts n u) := by
    change ts n (u ^^^ v) = _
    ext i
    simp only [mem_union, mem_sdiff, mem_ts, Nat.testBit_xor]
    cases u.testBit i <;> cases v.testBit i <;> simp
  rw [hx, card_union_of_disjoint disjoint_sdiff_sdiff] at h1
  have e1 := card_sdiff_add_card_inter (ts n u) (ts n v)
  have e2 := card_sdiff_add_card_inter (ts n v) (ts n u)
  rw [inter_comm] at e2
  have h3 : #(ts n u \ ts n v) ≠ 0 := by
    intro h3
    have : ts n u ⊆ ts n v := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at h3
    exact hne (ts_inj hu hv (eq_of_subset_of_card_le this hc.ge))
  exact ⟨by omega, by omega⟩

/-! ### Paths -/

/-- What an accepted path shows. -/
def Path (n R v b : ℕ) : Prop :=
  ∃ l : List ℕ, l.Nodup ∧ (∀ m, m ∈ l ↔ R.testBit m = true) ∧ (∀ m ∈ l, m < 2 ^ n) ∧
    (v :: l).IsChain (fun u w => adjB u w = true) ∧ (v :: l).getLast? = some b

theorem bit_check (R w : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight R w) 1) 1 = true ↔ R.testBit w = true := by
  change Nat.beq ((R >>> w) &&& 1) 1 = true ↔ _
  rw [Nat.beq_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

theorem walk_sound {n b : ℕ} : ∀ {f v R c : ℕ}, walk n b f v R c = true → Path n R v b := by
  intro f
  induction f with
  | zero =>
    intro v R c h
    have h : and (Nat.beq v b) (Nat.beq R 0) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | succ f ih =>
    intro v R c h
    have h : and (Nat.beq (Nat.land (Nat.shiftRight R (Nat.mod c (Nat.pow 2 n))) 1) 1)
        (and (adjB v (Nat.mod c (Nat.pow 2 n))) (walk n b f (Nat.mod c (Nat.pow 2 n))
          (Nat.xor R (Nat.shiftLeft 1 (Nat.mod c (Nat.pow 2 n)))) (Nat.shiftRight c n))) = true := h
    have hlt : Nat.mod c (Nat.pow 2 n) < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    generalize Nat.mod c (Nat.pow 2 n) = w at h hlt
    rw [Bool.and_eq_true, Bool.and_eq_true, bit_check] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨l, l1, l2, l3, l4, l5⟩ := ih h3
    have hw : w ∉ l := by rw [l2, testBit_flip, h1]; simp
    refine ⟨w :: l, List.nodup_cons.2 ⟨hw, l1⟩, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [List.mem_cons, l2, testBit_flip]
      by_cases hm : m = w
      · subst hm; simp [h1]
      · have : ¬ w = m := fun h => hm h.symm
        simp [hm, this]
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hlt
      · exact l3 m hm
    · exact List.IsChain.cons_cons h2 l4
    · rw [List.getLast?_cons_cons]; exact l5

theorem ends_sound {n p a R : ℕ} : ∀ {f B c : ℕ}, ends n p a R f B c = true →
    ∀ b, B.testBit b = true → Path n R a b := by
  intro f
  induction f with
  | zero =>
    intro B c h b hb
    have h : Nat.beq B 0 = true := h
    rw [Nat.beq_eq] at h
    subst h; simp at hb
  | succ f ih =>
    intro B c h b hb
    have h : and (walk n (Nat.log2 B) p a R (Nat.mod c (Nat.pow 2 (Nat.mul n p))))
        (ends n p a R f (Nat.xor B (Nat.shiftLeft 1 (Nat.log2 B)))
          (Nat.shiftRight c (Nat.mul n p))) = true := h
    rw [Bool.and_eq_true] at h
    by_cases hbb : Nat.log2 B = b
    · subst hbb; exact walk_sound h.1
    · exact ih h.2 b (by rw [testBit_flip, hb]; simp [hbb])

theorem pairs_sound {n p L : ℕ} : ∀ {cs : List ℕ} {A : ℕ}, pairsB n p L cs A = true →
    ∀ a b, A.testBit a = true → A.testBit b = true → a ≠ b →
      Path n (Nat.xor L (Nat.shiftLeft 1 a)) a b ∨ Path n (Nat.xor L (Nat.shiftLeft 1 b)) b a := by
  intro cs
  induction cs with
  | nil =>
    intro A h a b ha
    rw [pairsB, Nat.beq_eq] at h
    subst h; simp at ha
  | cons c cs ih =>
    intro A h a b ha hb hab
    rw [pairsB, Bool.and_eq_true] at h
    by_cases h1 : Nat.log2 A = a
    · subst h1
      exact Or.inl (ends_sound h.1 b (by rw [testBit_flip, hb]; simp [hab]))
    · by_cases h2 : Nat.log2 A = b
      · subst h2
        exact Or.inr (ends_sound h.1 a (by rw [testBit_flip, ha]; simp [h1]))
      · exact ih h.2 a b (by rw [testBit_flip, ha]; simp [h1]) (by rw [testBit_flip, hb]; simp [h2])
          hab

theorem full_sound {n k V : ℕ} (h : fullB n k V = true) {m : ℕ} (hm : m < 2 ^ n) :
    V.testBit m = true ↔ #(ts n m) = k := by
  rw [fullB, List.all_eq_true] at h
  have h := h m (List.mem_range.2 hm)
  rw [beq_iff_eq] at h
  rw [h, beq_iff_eq]
  have : ((List.range n).filter fun i => m.testBit i).length = #(ts n m) := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext i; simp [mem_ts]
  rw [this]

theorem rep_sound {n k V R p : ℕ} {cs : List ℕ} (hV : fullB n k V = true)
    (hR : ds n R ⊆ (range n).powersetCard k) (h : checkRep n V R p cs = true) :
    HConn adj ((range n).powersetCard k \ ds n R) := by
  have hL : ∀ m < 2 ^ n, (Nat.xor V R).testBit m = true ↔
      ts n m ∈ (range n).powersetCard k \ ds n R := by
    intro m hm
    change (V ^^^ R).testBit m = true ↔ _
    have h1 := full_sound hV hm
    have h2 : R.testBit m = true → V.testBit m = true := fun h =>
      h1.2 (mem_powersetCard.1 (hR ((ts_mem_ds hm).2 h))).2
    rw [mem_sdiff, ts_mem_ds hm, mem_powersetCard, Nat.testBit_xor, ← h1]
    have h3 := ts_sub n m
    cases hV : V.testBit m <;> cases hR : R.testBit m <;> simp_all
  have key : ∀ a < 2 ^ n, ∀ b, (Nat.xor V R).testBit a = true →
      Path n (Nat.xor (Nat.xor V R) (Nat.shiftLeft 1 a)) a b →
      HP adj ((range n).powersetCard k \ ds n R) (ts n a) (ts n b) := by
    rintro a ha b haL ⟨l, l1, l2, l3, l4, l5⟩
    have hmem : ∀ m, m ∈ a :: l ↔ (Nat.xor V R).testBit m = true := by
      intro m
      rw [List.mem_cons, l2, testBit_flip]
      by_cases hm : m = a
      · subst hm; exact ⟨fun _ => haL, fun _ => Or.inl rfl⟩
      · have : ¬ a = m := fun h => hm h.symm
        simp [hm, this]
    have hlt : ∀ m ∈ a :: l, m < 2 ^ n := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ha
      · exact l3 m hm
    have hnd : (a :: l).Nodup := by
      refine List.nodup_cons.2 ⟨?_, l1⟩
      rw [l2, testBit_flip, haL]; simp
    refine ⟨(a :: l).map (ts n), ?_, ?_, ?_, by simp, by rw [List.getLast?_map, l5]; rfl⟩
    · exact (List.nodup_map_iff_inj_on hnd).2 fun x hx y hy hxy =>
        ts_inj (hlt x hx) (hlt y hy) hxy
    · intro s
      rw [List.mem_map]
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact (hL m (hlt m hm)).1 ((hmem m).1 hm)
      · intro hs
        obtain ⟨m, hm, rfl⟩ := ts_surj (mem_powersetCard.1 (mem_sdiff.1 hs).1).1
        exact ⟨m, (hmem m).2 ((hL m hm).2 hs), rfl⟩
    · rw [List.isChain_map]
      have hp : (a :: l).IsChain (fun u w => u ≠ w) := (List.Pairwise.isChain hnd)
      refine (List.isChain_iff_forall_rel_of_append_cons_cons.2 ?_)
      intro u w s t e
      have hu : u ∈ a :: l := by rw [e]; simp
      have hw : w ∈ a :: l := by rw [e]; simp
      have h1 := List.isChain_iff_forall_rel_of_append_cons_cons.1 l4 e
      have h2 := List.isChain_iff_forall_rel_of_append_cons_cons.1 hp e
      have c1 := (mem_powersetCard.1 (mem_sdiff.1 ((hL u (hlt u hu)).1 ((hmem u).1 hu))).1).2
      have c2 := (mem_powersetCard.1 (mem_sdiff.1 ((hL w (hlt w hw)).1 ((hmem w).1 hw))).1).2
      exact adjB_sound (hlt u hu) (hlt w hw) h2 (c1.trans c2.symm) h1
  intro s hs t ht hst
  obtain ⟨a, ha, rfl⟩ := ts_surj (mem_powersetCard.1 (mem_sdiff.1 hs).1).1
  obtain ⟨b, hb, rfl⟩ := ts_surj (mem_powersetCard.1 (mem_sdiff.1 ht).1).1
  have ha' := (hL a ha).2 hs
  have hb' := (hL b hb).2 ht
  rcases pairs_sound h a b ha' hb' (fun e => hst (by rw [e])) with h | h
  · exact key a ha b ha' h
  · exact (key b hb a hb' h).symm adj_symm

/-! ### Covering all fault sets by representatives -/

theorem mem_pm {q m i j : ℕ} :
    (pm q m i).testBit j = true ↔ ∃ a < i, m.testBit a = true ∧ dig q a = j := by
  induction i with
  | zero => simp [pm]
  | succ i ih =>
    have key : (pm q m (i + 1)).testBit j = true ↔
        (pm q m i).testBit j = true ∨ (m.testBit i = true ∧ dig q i = j) := by
      cases h : m.testBit i
      · simp [pm, h]
      · simp only [pm, h, Bool.cond_true, true_and]
        change (pm q m i ||| 1 <<< dig q i).testBit j = true ↔ _
        rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq]
    rw [key, ih]
    constructor
    · rintro (⟨a, ha, h⟩ | h)
      · exact ⟨a, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨a, ha, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · exact Or.inl ⟨a, ha, h⟩
      · exact Or.inr h

/-- `f` permutes `{0, …, n-1}`. -/
def Perm (n : ℕ) (f : ℕ → ℕ) : Prop := Set.InjOn f (range n) ∧ (range n).image f = range n

theorem perm_of {n : ℕ} {f : ℕ → ℕ} (h : (range n).image f = range n) : Perm n f :=
  ⟨card_image_iff.1 (by rw [h]), h⟩

theorem Perm.comp {n : ℕ} {f g : ℕ → ℕ} (hf : Perm n f) (hg : Perm n g) : Perm n (g ∘ f) :=
  perm_of (by rw [← image_image, hf.2, hg.2])

theorem dig_perm {n q : ℕ} (h : pm q (Nat.pred (Nat.pow 2 n)) n = Nat.pred (Nat.pow 2 n)) :
    Perm n (dig q) := by
  refine perm_of ?_
  have hb : ∀ i, (Nat.pred (Nat.pow 2 n)).testBit i = true ↔ i < n := by
    intro i
    change (2 ^ n - 1).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  ext j
  rw [mem_range, ← hb j, ← h, mem_pm, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, mem_range.1 ha, (hb a).2 (mem_range.1 ha), rfl⟩
  · rintro ⟨a, ha, _, rfl⟩; exact ⟨a, mem_range.2 ha, rfl⟩

theorem ts_pm {n q m : ℕ} (hq : Perm n (dig q)) : ts n (pm q m n) = (ts n m).image (dig q) := by
  ext j
  rw [mem_ts, mem_pm, mem_image]
  constructor
  · rintro ⟨_, a, ha, h, rfl⟩; exact ⟨a, mem_ts.2 ⟨ha, h⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, h⟩ := mem_ts.1 ha
    refine ⟨?_, a, ha, h, rfl⟩
    rw [← mem_range, ← hq.2]; exact mem_image_of_mem _ (mem_range.2 ha)

theorem pm_lt {n q m : ℕ} (hq : Perm n (dig q)) : pm q m n < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_contra h
  rw [Bool.not_eq_false, mem_pm] at h
  obtain ⟨a, ha, _, rfl⟩ := h
  have : dig q a ∈ range n := by rw [← hq.2]; exact mem_image_of_mem _ (mem_range.2 ha)
  rw [mem_range] at this; omega

theorem img_sound {n q T : ℕ} : ∀ {f M acc : ℕ}, imgB n q T f M acc = true →
    ∀ t, T.testBit t = true ↔ acc.testBit t = true ∨ ∃ m, M.testBit m = true ∧ pm q m n = t := by
  intro f
  induction f with
  | zero =>
    intro M acc h t
    rw [imgB, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ f ih =>
    intro M acc h t
    rw [imgB, Bool.and_eq_true] at h
    generalize Nat.log2 M = a at h
    rw [ih h.2]
    have e : (Nat.lor acc (Nat.shiftLeft 1 (pm q a n))).testBit t = true ↔
        acc.testBit t = true ∨ pm q a n = t := by
      change (acc ||| 1 <<< _).testBit t = true ↔ _
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq]
    rw [e]
    constructor
    · rintro ((h1 | h1) | ⟨m, h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, h.1, h1⟩
      · rw [testBit_flip] at h1
        by_cases ham : a = m
        · subst ham; exact Or.inr ⟨a, h.1, h2⟩
        · exact Or.inr ⟨m, by simpa [ham] using h1, h2⟩
    · rintro (h1 | ⟨m, h1, h2⟩)
      · exact Or.inl (Or.inl h1)
      · by_cases ham : a = m
        · subst ham; exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨m, by rw [testBit_flip, h1]; simp [ham], h2⟩

/-- `F` is, up to a permutation of the coordinates, one of the fault sets in `reps`. -/
def Reach (n : ℕ) (reps : List ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ f, Perm n f ∧ ∃ R ∈ reps, F.image (fun s => s.image f) = ds n R

theorem row_sound {n d R : ℕ} {next : List ℕ} (hRb : ∀ a, R.testBit a = true → a < 2 ^ n) : ∀ {t : List ℕ} {A : ℕ},
    rowB n d R next t A = true → ∀ m < 2 ^ n, A.testBit m = true → R.testBit m = false →
      ∃ f, Perm n f ∧ ∃ T ∈ next, (insert (ts n m) (ds n R)).image (fun s => s.image f) =
        ds n T := by
  intro t
  induction t with
  | nil =>
    intro A h m _ hA
    rw [rowB, Nat.beq_eq] at h
    subst h; simp at hA
  | cons t rest ih =>
    intro A h m hm hA hR
    rw [rowB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases ham : Nat.log2 A = m
    · have hq := dig_perm h1
      have hlen : Nat.mod t 256 < next.length := by
        rw [Nat.blt_eq] at h3; exact h3
      refine ⟨dig (Nat.div t 256), hq, next.getD (Nat.mod t 256) 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
      · generalize next.getD (Nat.mod t 256) 0 = T at *
        rw [ham] at h2
        have himg := img_sound h2
        ext s
        rw [mem_image, mem_ds]
        constructor
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨a, ha, hua, haR⟩ : ∃ a < 2 ^ n, ts n a = u ∧ (a = m ∨ R.testBit a = true) := by
            rcases mem_insert.1 hu with rfl | hu
            · exact ⟨m, hm, rfl, Or.inl rfl⟩
            · obtain ⟨a, ha, h, rfl⟩ := mem_ds.1 hu
              exact ⟨a, ha, rfl, Or.inr h⟩
          refine ⟨pm (Nat.div t 256) a n, pm_lt hq, ?_, by rw [ts_pm hq, hua]⟩
          refine (himg _).2 (Or.inr ⟨a, ?_, rfl⟩)
          rw [testBit_flip]
          by_cases hma : m = a
          · subst hma; rw [hR]; simp
          · have := haR.resolve_left (Ne.symm hma)
            rw [this]; simp [hma]
        · rintro ⟨b, _, hb, rfl⟩
          rcases (himg b).1 hb with h | ⟨a, ha, rfl⟩
          · simp at h
          · refine ⟨ts n a, ?_, (ts_pm hq).symm⟩
            rw [testBit_flip] at ha
            by_cases hma : m = a
            · subst hma; exact mem_insert_self _ _
            · have ha : R.testBit a = true := by simpa [hma] using ha
              exact mem_insert_of_mem ((ts_mem_ds (hRb a ha)).2 ha)
    · exact ih h4 m hm (by rw [testBit_flip, hA]; simp [ham]) hR

theorem level_sound {n V d : ℕ} {next : List ℕ} : ∀ {cur : List ℕ} {tr : List (List ℕ)},
    levelB n V d next cur tr = true → ∀ R ∈ cur, ∀ m < 2 ^ n, (Nat.xor V R).testBit m = true →
      R.testBit m = false → ∃ f, Perm n f ∧ ∃ T ∈ next,
        (insert (ts n m) (ds n R)).image (fun s => s.image f) = ds n T := by
  intro cur
  induction cur with
  | nil => intro tr _ R hR; simp at hR
  | cons Q Qs ih =>
    intro tr h R hR
    cases tr with
    | nil => simp [levelB] at h
    | cons t tr =>
      rw [levelB, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
      rcases List.mem_cons.1 hR with rfl | hR
      · refine fun m hm => row_sound (fun a ha => ?_) h.2.1 m hm
        by_contra hcon
        have h1 : 2 ^ (2 ^ n) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : R < 2 ^ a := lt_of_lt_of_le h.1 h1
        rw [Nat.testBit_lt_two_pow h2] at ha
        exact Bool.false_ne_true ha
      · exact ih h.2.2 R hR

theorem image_inj_of_sub {n : ℕ} {f : ℕ → ℕ} (hf : Perm n f) {s t : Finset ℕ}
    (hs : s ⊆ range n) (ht : t ⊆ range n) (h : s.image f = t.image f) : s = t := by
  have key : ∀ {s t : Finset ℕ}, s ⊆ range n → t ⊆ range n → s.image f = t.image f → s ⊆ t := by
    intro s t hs ht h a ha
    obtain ⟨b, hb, hab⟩ := mem_image.1 (h ▸ mem_image_of_mem f ha)
    rwa [← hf.1 (ht hb) (hs ha) hab]
  exact Subset.antisymm (key hs ht h) (key ht hs h.symm)

/-- One more fault. -/
theorem reach_succ {n k V d : ℕ} {cur next : List ℕ} {tr : List (List ℕ)}
    (hV : fullB n k V = true) (h : levelB n V d next cur tr = true)
    (hd : ∀ F ⊆ (range n).powersetCard k, #F = d → Reach n cur F) :
    ∀ F ⊆ (range n).powersetCard k, #F = d + 1 → Reach n next F := by
  intro F hF hc
  obtain ⟨v, hv⟩ : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨f, hf, R, hR, he⟩ := hd (F.erase v) ((erase_subset _ _).trans hF)
    (by rw [card_erase_of_mem hv]; omega)
  have hvP := mem_powersetCard.1 (hF hv)
  have hvi : v.image f ⊆ range n := by rw [← hf.2]; exact image_subset_image hvP.1
  obtain ⟨m, hm, hmv⟩ := ts_surj hvi
  have hRm : R.testBit m = false := by
    by_contra hcon
    rw [Bool.not_eq_false, ← ts_mem_ds hm, ← he, hmv, mem_image] at hcon
    obtain ⟨u, hu, huv⟩ := hcon
    obtain ⟨huv', hu⟩ := mem_erase.1 hu
    exact huv' (image_inj_of_sub hf (mem_powersetCard.1 (hF hu)).1 hvP.1 huv)
  have hVm : V.testBit m = true := by
    rw [full_sound hV hm, hmv, card_image_of_injOn (hf.1.mono (coe_subset.2 hvP.1)), hvP.2]
  have hx : (Nat.xor V R).testBit m = true := by
    change (V ^^^ R).testBit m = true
    rw [Nat.testBit_xor, hVm, hRm]; rfl
  obtain ⟨g, hg, T, hT, hgT⟩ := level_sound h R hR m hm hx hRm
  refine ⟨g ∘ f, hf.comp hg, T, hT, ?_⟩
  rw [← hgT, ← he, hmv]
  have : insert (v.image f) ((F.erase v).image (fun s => s.image f)) =
      F.image (fun s => s.image f) := by
    rw [← image_insert (fun s : Finset ℕ => s.image f), insert_erase hv]
  rw [this, image_image]
  refine image_congr fun s _ => ?_
  simp [image_image]

theorem reach_zero {n k : ℕ} : ∀ F ⊆ (range n).powersetCard k, #F = 0 → Reach n [0] F := by
  intro F _ hc
  rw [card_eq_zero] at hc
  subst hc
  refine ⟨id, perm_of image_id, 0, by simp, ?_⟩
  ext s; simp [mem_ds]

/-- Every representative in the list has its paths. -/
def Paths (n V : ℕ) (reps : List ℕ) : Prop :=
  ∀ R ∈ reps, ∃ p cs, checkRep n V R p cs = true

theorem Paths.nil {n V : ℕ} : Paths n V [] := fun R hR => by simp at hR

theorem Paths.cons {n V R p : ℕ} {cs reps : List ℕ} (h : checkRep n V R p cs = true)
    (hr : Paths n V reps) : Paths n V (R :: reps) := by
  intro Q hQ
  rcases List.mem_cons.1 hQ with rfl | hQ
  · exact ⟨p, cs, h⟩
  · exact hr Q hQ

theorem conn_of_reach {n k V : ℕ} {reps : List ℕ} (hV : fullB n k V = true)
    (hp : Paths n V reps) {F : Finset (Finset ℕ)} (hF : F ⊆ (range n).powersetCard k)
    (h : Reach n reps F) : HConn adj ((range n).powersetCard k \ F) := by
  obtain ⟨f, hf, R, hR, he⟩ := h
  obtain ⟨p, cs, hc⟩ := hp R hR
  refine HConn.transport f hf.1 hF ?_
  rw [hf.2, he]
  refine rep_sound hV ?_ hc
  rw [← he]
  intro s hs
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  have := mem_powersetCard.1 (hF ht)
  refine mem_powersetCard.2 ⟨?_, ?_⟩
  · rw [← hf.2]; exact image_subset_image this.1
  · rw [card_image_of_injOn (hf.1.mono (coe_subset.2 this.1)), this.2]

end Johnson30
