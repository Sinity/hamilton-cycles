import Products30.Statement
import Products30.WinTree

/-!
# Spanning tree of small degree in a product of factors (Lemma `tree`)
-/

namespace ProductCycles
open Finset SimpleGraph
open scoped Classical

noncomputable def xlog2 (x : ℝ) : ℝ := x * Real.logb 2 x

private lemma xlog2_zero : xlog2 0 = 0 := by simp [xlog2]

private lemma xlog2_split {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b) :
    min a c ≤ xlog2 (a + b) - xlog2 a - xlog2 b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [xlog2, hc]
  by_cases hb0 : b = 0
  · subst hb0
    have hc0 : c = 0 := le_antisymm hcb hc
    subst hc0; simp [xlog2, ha]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hab : 0 < a + b := add_pos ha' hb'
  have hdiff : xlog2 (a + b) - xlog2 a - xlog2 b =
      a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b) := by
    unfold xlog2
    rw [Real.logb_div hab.ne' ha'.ne', Real.logb_div hab.ne' hb'.ne']
    ring
  rw [hdiff]
  have hlog_a : 0 ≤ a * Real.logb 2 ((a + b) / a) :=
    mul_nonneg ha (Real.logb_nonneg (by norm_num) ((one_le_div ha').2 (by linarith)))
  have hlog_b : 0 ≤ b * Real.logb 2 ((a + b) / b) :=
    mul_nonneg hb (Real.logb_nonneg (by norm_num) ((one_le_div hb').2 (by linarith)))
  by_cases hle : a ≤ b
  · have h2 : (2 : ℝ) ≤ (a + b) / a := (le_div_iff₀ ha').2 (by linarith)
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((a + b) / a) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((a + b) / a) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    calc min a c ≤ a := min_le_left _ _
      _ = a * 1 := (mul_one a).symm
      _ ≤ a * Real.logb 2 ((a + b) / a) := mul_le_mul_of_nonneg_left h1 ha
      _ ≤ a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b) := le_add_of_nonneg_right hlog_b
  · push_neg at hle
    have h2 : (2 : ℝ) ≤ (a + b) / b := (le_div_iff₀ hb').2 (by linarith)
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((a + b) / b) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((a + b) / b) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    calc min a c ≤ c := min_le_right _ _
      _ ≤ b := hcb
      _ = b * 1 := (mul_one b).symm
      _ ≤ b * Real.logb 2 ((a + b) / b) := mul_le_mul_of_nonneg_left h1 hb
      _ ≤ a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b) := le_add_of_nonneg_left hlog_a

/-- In a tree, the unique path between `r` and `x` has length `T.dist r x`. -/
private lemma tree_path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} {p : T.Walk r x} (hp : p.IsPath) : p.length = T.dist r x := by
  obtain ⟨q, hq⟩ := (hT.1 r x).exists_walk_length_eq_dist
  have hqp : q.bypass = p := (hT.existsUnique_path r x).unique q.bypass_isPath hp
  have h1 : p.length ≤ q.length := hqp ▸ q.length_bypass_le_length
  have h2 : T.dist r x ≤ p.length := dist_le p
  omega

/-- Every finite tree with at least two vertices has a leaf (a vertex of degree 1). -/
private lemma exists_leaf {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V) :
    ∃ u v : V, T.Adj u v ∧ ∀ w, T.Adj u w → w = v := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (T.dist r) Finset.univ_nonempty
  have hur : u ≠ r := by
    intro h
    obtain ⟨w, hwr⟩ := Fintype.exists_ne_of_one_lt_card (by omega) r
    obtain ⟨p, hp⟩ := (hT.1 r w).exists_walk_length_eq_dist
    have hpos : 0 < T.dist r w := by
      by_contra h0
      exact hwr (Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm
    have := hu w (mem_univ w)
    rw [h, SimpleGraph.dist_self] at this
    omega
  obtain ⟨p, hp, huniq_p⟩ := hT.existsUnique_path r u
  have hp_dist : p.length = T.dist r u := tree_path_length_eq_dist hT hp
  cases hq : p.reverse with
  | nil =>
    have := congrArg Walk.length hq
    simp only [Walk.length_reverse, Walk.length_nil] at this
    exact absurd (Walk.eq_of_length_eq_zero this).symm hur
  | @cons _ v _ hv_adj q =>
    refine ⟨u, v, hv_adj, fun w hw => ?_⟩
    by_contra hne_wv
    obtain ⟨pw, hpw, -⟩ := hT.existsUnique_path r w
    have hpw_dist : pw.length = T.dist r w := tree_path_length_eq_dist hT hpw
    have hdw : T.dist r w ≤ T.dist r u := hu w (mem_univ w)
    by_cases hu_pw : u ∈ pw.support
    · have hp1_eq : pw.takeUntil u hu_pw = p := huniq_p _ (hpw.takeUntil hu_pw)
      have hlen : (pw.takeUntil u hu_pw).length + (pw.dropUntil u hu_pw).length = pw.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hdrop_pos : 0 < (pw.dropUntil u hu_pw).length := by
        by_contra h0
        exact hw.ne (Walk.eq_of_length_eq_zero (by omega : (pw.dropUntil u hu_pw).length = 0))
      have hp1_len : (pw.takeUntil u hu_pw).length = p.length := congrArg Walk.length hp1_eq
      omega
    · have hp2_eq : pw.concat hw.symm = p := huniq_p _ (hpw.concat hu_pw hw.symm)
      have hrev := congrArg Walk.reverse hp2_eq
      rw [Walk.reverse_concat, hq] at hrev
      have h2v : w = v := by
        have := congrArg Walk.snd hrev
        simpa using this
      exact hne_wv h2v

private lemma sum_erase_eq_subtype {V : Type*} [Fintype V] [DecidableEq V] (u : V) (f : V → ℝ) :
    (∑ x ∈ univ.erase u, f x) = ∑ x : {x : V // x ≠ u}, f x.1 := by
  rw [← Finset.sum_subtype (univ.erase u) (fun x => by simp)]

private lemma walk_cons_of_ne {V : Type*} {T : SimpleGraph V} {a b : V}
    (w : T.Walk a b) (hne : a ≠ b) :
    ∃ (c : V) (e : T.Adj a c) (q : T.Walk c b), w = Walk.cons e q := by
  cases w with
  | nil => exact absurd rfl hne
  | cons e q => exact ⟨_, e, q, rfl⟩

/-- For any finite tree `T` and nonnegative weights `a : V → ℝ`,
`∑_{u ~ v} min(a u, a v) ≤ 2 * (xlog2(∑ a) - ∑ xlog2(a))`. -/
private lemma tree_sum_min {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) :
    (∑ u : V, ∑ v : V, if T.Adj u v then min (a u) (a v) else 0) ≤
      2 * (xlog2 (∑ v : V, a v) - ∑ v : V, xlog2 (a v)) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases h2 : n < 2
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      have h0 : ∀ u v : V, ¬ T.Adj u v := fun u v h => h.ne (Subsingleton.elim u v)
      simp only [h0, ↓reduceIte, sum_const_zero]
      by_cases hne : IsEmpty V
      · simp [xlog2_zero]
      · rw [not_isEmpty_iff] at hne
        obtain ⟨r⟩ := hne
        have : Finset.univ = {r} := by ext x; simp [Subsingleton.elim x r]
        simp [this]
    · push_neg at h2
      obtain ⟨u, v, huv, huniq⟩ := exists_leaf hT (hn ▸ h2)
      let V' := {x : V // x ≠ u}
      haveI : Nonempty V' := ⟨⟨v, huv.ne.symm⟩⟩
      let T' : SimpleGraph V' := T.induce {x | x ≠ u}
      have hT' : T'.IsTree := by
        refine ⟨⟨fun x y => ?_⟩, fun x c hc => hT.2 _ (hc.map (f := (Embedding.induce (G := T) {z | z ≠ u}).toHom) Subtype.val_injective)⟩
        obtain ⟨p, hp, -⟩ := hT.existsUnique_path x.1 y.1
        have hu_not : u ∉ p.support := by
          intro hu_mem
          have h1 := hp.support_nodup
          let p1 := p.takeUntil u hu_mem
          let p2 := p.dropUntil u hu_mem
          obtain ⟨w1, e1, q1, hq1⟩ := walk_cons_of_ne p1.reverse x.2.symm
          obtain ⟨w2, e2, q2, hq2⟩ := walk_cons_of_ne p2 y.2.symm
          have hw1 : w1 = v := huniq w1 e1
          have hw2 : w2 = v := huniq w2 e2
          have hsupp : p.support = p1.support ++ p2.support.tail := by
            conv_lhs => rw [← Walk.take_spec p hu_mem]
            exact Walk.support_append _ _
          have hv1 : v ∈ p1.support := by
            rw [← hw1, ← List.mem_reverse, ← Walk.support_reverse, hq1]; simp
          have hv2 : v ∈ p2.support.tail := by
            rw [← hw2, hq2]; simp [Walk.start_mem_support]
          rw [hsupp, List.nodup_append] at h1
          exact h1.2.2 v hv1 v hv2 rfl
        exact ⟨p.induce {z | z ≠ u} (fun z hz => fun hzu => hu_not (hzu ▸ hz))⟩
      have hcard' : Fintype.card V' = n - 1 := by
        simp [V', Fintype.card_subtype_compl, hn]
      have hih := ih (n - 1) (by omega) hT' (fun x => a x.1) (fun x => ha x.1) hcard'
      have hsum_a : ∑ x : V, a x = a u + ∑ x : V', a x.1 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ u), sum_erase_eq_subtype]
      have hsum_xl : ∑ x : V, xlog2 (a x) = xlog2 (a u) + ∑ x : V', xlog2 (a x.1) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ u), sum_erase_eq_subtype]
      have hsum_adj : (∑ x : V, ∑ y : V, if T.Adj x y then min (a x) (a y) else 0) =
          2 * min (a u) (a v) + ∑ x : V', ∑ y : V', if T'.Adj x y then min (a x.1) (a y.1) else 0 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ u)]
        have hrow : (∑ y : V, if T.Adj u y then min (a u) (a y) else 0) = min (a u) (a v) := by
          rw [Finset.sum_eq_single v]
          · simp [huv]
          · intro w _ hne
            have hnot : ¬ T.Adj u w := fun h => hne (huniq w h)
            simp [hnot]
          · intro h; exact absurd (mem_univ v) h
        rw [hrow]
        have hrest : (∑ x ∈ univ.erase u, ∑ y : V, if T.Adj x y then min (a x) (a y) else 0) =
            min (a u) (a v) + ∑ x : V', ∑ y : V', if T'.Adj x y then min (a x.1) (a y.1) else 0 := by
          have h1 : ∀ x ∈ univ.erase u, (∑ y : V, if T.Adj x y then min (a x) (a y) else 0) =
              (if T.Adj x u then min (a x) (a u) else 0) +
              ∑ y ∈ univ.erase u, if T.Adj x y then min (a x) (a y) else 0 :=
            fun x _ => (Finset.add_sum_erase _ _ (mem_univ u)).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single v]
            · simp [huv.symm, min_comm]
            · intro w _ hne
              have hnot : ¬ T.Adj w u := fun h => hne (huniq w h.symm)
              simp [hnot]
            · intro hv; exact absurd (mem_erase.2 ⟨huv.ne.symm, mem_univ v⟩) hv
          · rw [sum_erase_eq_subtype]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sum_erase_eq_subtype]
            rfl
        rw [hrest]; ring
      have hv_le : a v ≤ ∑ x : V', a x.1 :=
        Finset.single_le_sum (f := fun x : V' => a x.1) (fun x _ => ha x.1)
          (mem_univ ⟨v, huv.ne.symm⟩)
      have hsplit := xlog2_split (ha u) (sum_nonneg fun x _ => ha x.1) (ha v) hv_le
      rw [hsum_adj, hsum_a, hsum_xl]
      calc (2 * min (a u) (a v) + ∑ x : V', ∑ y : V', if T'.Adj x y then min (a x.1) (a y.1) else 0)
          ≤ 2 * (xlog2 (a u + ∑ x : V', a x.1) - xlog2 (a u) - xlog2 (∑ x : V', a x.1)) +
            2 * (xlog2 (∑ x : V', a x.1) - ∑ x : V', xlog2 (a x.1)) := add_le_add (by linarith) hih
        _ = 2 * (xlog2 (a u + ∑ x : V', a x.1) - (xlog2 (a u) + ∑ x : V', xlog2 (a x.1))) := by ring

/-- Edge-isoperimetric bound in a product of trees: any set `S` spans at most `|S| log₂ |S|` edges
(counted twice as ordered adjacent pairs). -/
lemma boxPi_tree_internal {s : ℕ} {V : Fin s → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} (hT : ∀ i, (T i).IsTree) (S : Finset (∀ i, V i)) :
    (∑ x ∈ S, ∑ y ∈ S, if (boxPi T).Adj x y then (1 : ℝ) else 0) ≤ 2 * xlog2 (#S : ℝ) := by
  induction s with
  | zero =>
    have h0 : ∀ x y : ∀ i : Fin 0, V i, ¬ (boxPi T).Adj x y := fun x y ⟨i, _⟩ => Fin.elim0 i
    simp only [h0, ↓reduceIte, sum_const_zero]
    by_cases hS : #S = 0
    · simp [hS, xlog2_zero]
    · have h1 : (1 : ℝ) ≤ #S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
      unfold xlog2
      have : 0 ≤ Real.logb 2 (#S : ℝ) := Real.logb_nonneg (by norm_num) h1
      positivity
  | succ s ih =>
    let V0 := V 0
    let V' : Fin s → Type _ := fun i => V i.succ
    let T0 := T 0
    let T' : ∀ i : Fin s, SimpleGraph (V' i) := fun i => T i.succ
    let e : (∀ i : Fin (s + 1), V i) ≃ V0 × (∀ i : Fin s, V' i) :=
      ⟨fun f => (f 0, fun i => f i.succ),
       fun p i => Fin.cases p.1 p.2 i,
       fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i,
       fun p => by ext <;> rfl⟩
    let fib (u : V0) : Finset (∀ i : Fin s, V' i) :=
      Finset.univ.filter fun y => e.symm (u, y) ∈ S
    have hcard_S : (#S : ℝ) = ∑ u : V0, (#(fib u) : ℝ) := by
      have : #S = ∑ u : V0, #(fib u) := by
        rw [← Finset.card_map e.toEmbedding]
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => mem_univ _)]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨x, hx, rfl⟩ := mem_map.1 hp1
          simp only [fib, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding] at hp2 ⊢
          have : e.symm (u, (e x).2) = x := by rw [← hp2]; exact e.symm_apply_apply x
          rwa [this]
        · intro p1 hp1 p2 hp2 h
          exact Prod.ext ((mem_filter.1 hp1).2.trans (mem_filter.1 hp2).2.symm) h
        · intro y hy
          refine ⟨(u, y), mem_filter.2 ⟨mem_map.2 ⟨e.symm (u, y), (mem_filter.1 hy).2, e.apply_symm_apply _⟩, rfl⟩, rfl⟩
      exact_mod_cast this
    have hadj : ∀ x y : ∀ i : Fin (s + 1), V i,
        (boxPi T).Adj x y ↔
          (x 0 = y 0 ∧ (boxPi T').Adj (fun i : Fin s => x i.succ) (fun i : Fin s => y i.succ)) ∨
          (T0.Adj (x 0) (y 0) ∧ (fun i : Fin s => x i.succ) = (fun i : Fin s => y i.succ)) := by
      intro x y
      constructor
      · rintro ⟨i, hi, hrest⟩
        refine Fin.cases ?_ ?_ i hi hrest
        · intro h0 hrest
          right; exact ⟨h0, funext fun j => hrest j.succ (Fin.succ_ne_zero j)⟩
        · intro j hj hrest
          left; exact ⟨hrest 0 (Fin.succ_ne_zero j).symm, ⟨j, hj, fun k hk => hrest k.succ (by simpa using hk)⟩⟩
      · rintro (⟨h0, j, hj, hrest⟩ | ⟨h0, htail⟩)
        · refine ⟨j.succ, hj, fun k hk => ?_⟩
          refine Fin.cases (fun _ => h0) (fun l hl => hrest l (by intro he; exact hl (congrArg Fin.succ he))) k hk
        · refine ⟨0, h0, fun k hk => ?_⟩
          refine Fin.cases (fun h => absurd rfl h) (fun l _ => congrFun htail l) k hk
    have hsplit_sum : (∑ x ∈ S, ∑ y ∈ S, if (boxPi T).Adj x y then (1 : ℝ) else 0) =
        (∑ u : V0, ∑ y ∈ fib u, ∑ y' ∈ fib u, if (boxPi T').Adj y y' then (1 : ℝ) else 0) +
        (∑ u : V0, ∑ v : V0, if T0.Adj u v then (#(fib u ∩ fib v) : ℝ) else 0) := by
      have hrewrite : ∀ f : (∀ i : Fin (s + 1), V i) → ℝ,
          ∑ x ∈ S, f x = ∑ u : V0, ∑ y ∈ fib u, f (e.symm (u, y)) := by
        intro f
        rw [Finset.sum_sigma' Finset.univ fib (fun u y => f (e.symm (u, y)))]
        refine Finset.sum_nbij (fun x => ⟨x 0, fun i => x i.succ⟩) ?_ ?_ ?_ ?_
        · intro x hx
          refine mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
          have : e.symm (x 0, fun i => x i.succ) = x := e.symm_apply_apply x
          rwa [this]
        · intro x1 _ x2 _ h
          have h0 : x1 0 = x2 0 := congrArg Sigma.fst h
          have ht : (fun i : Fin s => x1 i.succ) = (fun i : Fin s => x2 i.succ) := by
            simpa using eq_of_heq (Sigma.ext_iff.1 h).2
          ext i; exact Fin.cases h0 (fun j => congrFun ht j) i
        · rintro ⟨u, y⟩ h
          refine ⟨e.symm (u, y), (mem_filter.1 (mem_sigma.1 h).2).2, ?_⟩
          ext <;> rfl
        · intro x _; congr 1; exact (e.symm_apply_apply x).symm
      rw [hrewrite]
      simp_rw [hrewrite]
      have hcell : ∀ (u : V0) (y : ∀ i : Fin s, V' i),
          (∑ v : V0, ∑ y' ∈ fib v, if (boxPi T).Adj (e.symm (u, y)) (e.symm (v, y')) then (1 : ℝ) else 0) =
          (∑ y' ∈ fib u, if (boxPi T').Adj y y' then (1 : ℝ) else 0) +
          (∑ v : V0, if T0.Adj u v ∧ y ∈ fib v then (1 : ℝ) else 0) := by
        intro u y
        rw [← Finset.add_sum_erase _ _ (mem_univ u)]
        congr 1
        · refine Finset.sum_congr rfl fun y' _ => ?_
          have : (boxPi T).Adj (e.symm (u, y)) (e.symm (u, y')) ↔ (boxPi T').Adj y y' := by
            rw [hadj]; dsimp only [e]; simp
          simp [this]
        · rw [← Finset.add_sum_erase _ _ (mem_univ u)]
          simp only [SimpleGraph.irrefl, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          have huv : u ≠ v := (mem_erase.1 hv).1.symm
          have hcond : ∀ y', (boxPi T).Adj (e.symm (u, y)) (e.symm (v, y')) ↔ T0.Adj u v ∧ y = y' := by
            intro y'
            rw [hadj]
            have h0 : e.symm (u, y) 0 = u := rfl
            have h1 : e.symm (v, y') 0 = v := rfl
            have h2 : (fun i : Fin s => e.symm (u, y) i.succ) = y := rfl
            have h3 : (fun i : Fin s => e.symm (v, y') i.succ) = y' := rfl
            rw [h0, h1, h2, h3]
            simp only [huv, false_and, false_or]
          simp_rw [hcond]
          by_cases h1 : T0.Adj u v
          · simp only [h1, true_and]
            exact Finset.sum_ite_eq (fib v) y (fun _ => (1 : ℝ))
          · simp [h1]
      simp_rw [hcell, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : T0.Adj u v
      · simp only [h, true_and, ↓reduceIte]
        rw [Finset.sum_boole, Nat.cast_inj]
        congr 1
      · simp [h]
    rw [hsplit_sum]
    have h1 : (∑ u : V0, ∑ y ∈ fib u, ∑ y' ∈ fib u, if (boxPi T').Adj y y' then (1 : ℝ) else 0) ≤
        ∑ u : V0, 2 * xlog2 (#(fib u) : ℝ) :=
      Finset.sum_le_sum fun u _ => ih (fun i => hT i.succ) (fib u)
    have h2 : (∑ u : V0, ∑ v : V0, if T0.Adj u v then (#(fib u ∩ fib v) : ℝ) else 0) ≤
        ∑ u : V0, ∑ v : V0, if T0.Adj u v then min (#(fib u) : ℝ) (#(fib v) : ℝ) else 0 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_min (by exact_mod_cast card_le_card inter_subset_left)
          (by exact_mod_cast card_le_card inter_subset_right)
      · exact le_rfl
    have h3 := tree_sum_min (hT 0) (fun u => (#(fib u) : ℝ)) (fun u => Nat.cast_nonneg _)
    rw [← hcard_S] at h3
    rw [← Finset.mul_sum] at h1
    linarith

end ProductCycles
