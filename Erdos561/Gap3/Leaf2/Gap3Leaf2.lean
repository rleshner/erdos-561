module

public import Erdos561.Step3.Step3Branch1Resid
public import Erdos561.Gap3.Core.Gap3CaseII
public import Erdos561.Gap3.Core.Gap3CaseIICChitT
public import Erdos561.Gap3.Core.Gap3CaseIIC2inT

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Any valid star forest `starForestL a` has NO copy in any graph `R` with
`matchingNum R < a.length`. -/
lemma not_copy_starForest_of_matchingNum_lt {N : ℕ} {R : SimpleGraph (Fin N)}
    {a : List ℕ} (ha : IsValidSeq a) (hlt : matchingNum R < a.length) :
    ¬ (starForestL a ⊑ R) := by
  rintro ⟨c⟩
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ i : Fin a.length,
        (x = c ⟨i, 0⟩ ∧ y = c ⟨i, (⟨0, isValidSeq_pos ha i⟩ : Fin a[i]).succ⟩) ∨
        (x = c ⟨i, (⟨0, isValidSeq_pos ha i⟩ : Fin a[i]).succ⟩ ∧ y = c ⟨i, 0⟩)
      symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨i, h⟩ => by
        let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (c.injective h2.symm)).2)
        · exact Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)⟩ }
  have hMle : M ≤ R := by
    rintro x y ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i _)
    · exact (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i _)).symm
  have hMdeg : ∀ v : Fin N, M.degree v ≤ 1 := by
    intro v; rw [← M.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
    rw [mem_neighborFinset] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ <;> rcases hw₂ with ⟨i₂, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (h1.symm.trans h2)); subst hi; rfl
    · exfalso; have hsig := c.injective (h2.symm.trans h1)
      have hi : i₂ = i₁ := congrArg Sigma.fst hsig; subst hi
      let l0 : Fin a[i₂] := ⟨0, isValidSeq_pos ha i₂⟩
      exact Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp hsig).2)
    · exfalso; have hsig := c.injective (h1.symm.trans h2)
      have hi : i₁ = i₂ := congrArg Sigma.fst hsig; subst hi
      let l0 : Fin a[i₁] := ⟨0, isValidSeq_pos ha i₁⟩
      exact Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp hsig).2)
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (h1.symm.trans h2)); subst hi; rfl
  let efn : Fin a.length → Sym2 (Fin N) := fun i =>
    s(c ⟨i, 0⟩, c ⟨i, (⟨0, isValidSeq_pos ha i⟩ : Fin a[i]).succ⟩)
  have hefn_inj : Function.Injective efn := fun i₁ i₂ hEq => by
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact congrArg Sigma.fst (c.injective h0)
    · exact congrArg Sigma.fst (c.injective h0)
  have hMcard : a.length ≤ M.edgeSet.ncard := by
    have hsub : (Finset.univ : Finset (Fin a.length)).image efn ⊆ M.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact mem_edgeFinset.mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hefn_inj, Finset.card_univ, Fintype.card_fin] at hc
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset]; exact hc
  have hle : M.edgeSet.ncard ≤ matchingNum R :=
    le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => by convert hMdeg v, rfl⟩
  omega

/-- Direct `(1, v)` peeling bound: if `deleteVertsEdges H W` has max degree `≤ v - 1`
(`1 ≤ v`), `Arrows H (starForestL a') (starForestL b')`, and `1 ≤ countGe b' v`, then
`a'.length + countGe b' v - 1 ≤ W.card`. -/
lemma layerW_u1_v_le_peel {N : ℕ} {H : SimpleGraph (Fin N)}
    {W : Finset (Fin N)} {v : ℕ} (hv : 1 ≤ v)
    (hWdeg : ∀ w : Fin N, (deleteVertsEdges H W).degree w ≤ v - 1)
    {a' b' : List ℕ} (ha' : IsValidSeq a') (_hb' : IsValidSeq b')
    (hArr : Arrows H (starForestL a') (starForestL b'))
    (hcv : 1 ≤ countGe b' v) :
    a'.length + countGe b' v - 1 ≤ W.card := by
  by_contra hgt; push Not at hgt
  have ha_pos := isValidSeq_length_pos ha'
  have hsub_le : min W.card (a'.length - 1) ≤ W.card := Nat.min_le_left ..
  obtain ⟨W_R, hWR_sub, hWR_card⟩ := Finset.exists_subset_card_eq hsub_le
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => H.Adj x y ∧ (x ∈ W_R ∨ y ∈ W_R)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · -- Each of the `a'.length` vertex-disjoint stars in `cA` hits `W_R`!
    let starV : Fin a'.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a'[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hhit : ∀ i : Fin a'.length, ∃ w ∈ W_R, w ∈ starV i := fun i => by
      have hadj := cA.toHom.map_rel
        (starForest_adj_center_leaf (s := a'.length) (n := fun r => a'[r]) i ⟨0, isValidSeq_pos ha' i⟩)
      rcases hadj.2 with h0 | h1
      · exact ⟨cA ⟨i, 0⟩, h0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      · exact ⟨cA ⟨i, (⟨0, isValidSeq_pos ha' i⟩ : Fin a'[i]).succ⟩, h1,
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    choose f hfW hfS using hhit
    have hinj : Function.Injective f := fun i₁ i₂ hEq => by
      by_contra hne
      rcases Finset.mem_image.mp (hfS i₁) with ⟨l₁, _, h1⟩
      rcases Finset.mem_image.mp (hfS i₂) with ⟨l₂, _, h2⟩
      exact hne (congrArg Sigma.fst (cA.injective (h1.trans (hEq.trans h2.symm))))
    have hle : a'.length ≤ W_R.card := by
      have hc := Finset.card_le_card (show Finset.univ.image f ⊆ W_R from fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hfW i)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; exact hc
    omega
  · -- Every `v`-star in `cB` hits `W \ W_R` (else all its `≥ v` edges lie in `H - W`)!
    let I_v := (Finset.univ : Finset (Fin b'.length)).filter (fun i => v ≤ b'[i])
    have hIv_card : I_v.card = countGe b' v := (countGe_eq_card_fin b' v).symm
    let starV : Fin b'.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (b'[i] + 1))).image (fun l => cB ⟨i, l⟩)
    have hhit : ∀ i ∈ I_v, ∃ w ∈ W \ W_R, w ∈ starV i := fun i hi => by
      have hbi : v ≤ b'[i] := (Finset.mem_filter.mp hi).2
      by_contra hno; push Not at hno
      have hnotW : ∀ k : Fin (b'[i] + 1), cB ⟨i, k⟩ ∉ W := fun k hkW => by
        by_cases hkR : cB ⟨i, k⟩ ∈ W_R
        · have hadj : (H \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, (⟨0, by omega⟩ : Fin b'[i]).succ⟩) :=
            cB.toHom.map_rel (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i _)
          refine Fin.cases ?_ (fun l => ?_) k hkR
          · intro h0R; exact hadj.2 ⟨hadj.1, Or.inl h0R⟩
          · intro hlR
            have hadj' := cB.toHom.map_rel (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i l)
            exact hadj'.2 ⟨hadj'.1, Or.inr hlR⟩
        · exact hno (cB ⟨i, k⟩) (Finset.mem_sdiff.mpr ⟨hkW, hkR⟩)
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hsub : (Finset.univ : Finset (Fin b'[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H W).neighborFinset (cB ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i l)
        exact (mem_neighborFinset ..).mpr ⟨hadj.1, hnotW 0, hnotW l.succ⟩
      have hinj : Function.Injective (fun l : Fin b'[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          (deleteVertsEdges H W).card_neighborFinset_eq_degree] at hc
      have := hWdeg (cB ⟨i, 0⟩); omega
    choose f hfW hfS using hhit
    have hle : I_v.card ≤ (W \ W_R).card := by
      refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_v then f i h else cB ⟨i, 0⟩)
        (fun i hi => by
          have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
          exact Finset.mem_coe.mpr (hfW i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
      dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
      by_contra hne
      rcases Finset.mem_image.mp (hfS i₁ hi₁') with ⟨l₁, _, h1⟩
      rcases Finset.mem_image.mp (hfS i₂ hi₂') with ⟨l₂, _, h2⟩
      exact hne (congrArg Sigma.fst (cB.injective (h1.trans (hEq.trans h2.symm))))
    have hsdiff := Finset.card_sdiff_of_subset hWR_sub
    omega

/-- **Zero-`b*` Clique-Blue `v`-Star Bound**:
If `Q ⊆ K_star`, `inducedOn G Q ≤ R`, `Δ(deleteVertsEdges H U_v) ≤ v - 1` (`1 ≤ v`),
and `cB : (starForestL b_x).Copy (G \ R)`, then
`countGe b_x v ≤ X.card + U_v.card + (K_star.card - Q.card)`! -/
theorem clique_red_blue_vstar_bound_exact {N : ℕ} {G R : SimpleGraph (Fin N)}
    {K_star X Q U_v : Finset (Fin N)} (hQsub : Q ⊆ K_star)
    (hRQ : inducedOn G Q ≤ R)
    {v : ℕ} (hv : 1 ≤ v)
    (hUv_deg : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U_v).degree w ≤ v - 1)
    {b_x : List ℕ} (cB : (starForestL b_x).Copy (G \ R)) :
    countGe b_x v ≤ X.card + U_v.card + (K_star.card - Q.card) := by
  set H_v := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U_v
  set S_bad := X ∪ U_v ∪ (K_star \ Q)
  let I_v := (Finset.univ : Finset (Fin b_x.length)).filter (fun i => v ≤ b_x[i])
  have hIv_card : I_v.card = countGe b_x v := (countGe_eq_card_fin b_x v).symm
  let starV : Fin b_x.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b_x[i] + 1))).image (fun l => cB ⟨i, l⟩)
  have hhit : ∀ i ∈ I_v, ∃ w ∈ S_bad, w ∈ starV i := fun i hi => by
    have hbi : v ≤ b_x[i] := (Finset.mem_filter.mp hi).2
    by_contra hno; push Not at hno
    have hnotS : ∀ k : Fin (b_x[i] + 1), cB ⟨i, k⟩ ∉ S_bad := fun k hk =>
      hno (cB ⟨i, k⟩) hk (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hsub : (Finset.univ : Finset (Fin b_x[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
        H_v.neighborFinset (cB ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun r => b_x[r]) i l)
      have h0 := hnotS 0; have hl := hnotS l.succ
      simp only [S_bad, Finset.mem_union, Finset.mem_sdiff, not_or] at h0 hl
      refine (mem_neighborFinset ..).mpr ⟨⟨⟨hadj.1, ?_⟩, h0.1.1, hl.1.1⟩, h0.1.2, hl.1.2⟩
      intro hint
      have h0Q : cB ⟨i, 0⟩ ∈ Q := by by_contra hnq; exact h0.2 ⟨hint.1, hnq⟩
      have hlQ : cB ⟨i, l.succ⟩ ∈ Q := by by_contra hnq; exact hl.2 ⟨hint.2.1, hnq⟩
      exact hadj.2 (hRQ ⟨h0Q, hlQ, hadj.1⟩)
    have hinj : Function.Injective (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H_v.card_neighborFinset_eq_degree] at hc
    have := hUv_deg (cB ⟨i, 0⟩); omega
  choose f hfS hfSV using hhit
  have hle : I_v.card ≤ S_bad.card := by
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_v then f i h else cB ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfS i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    rcases Finset.mem_image.mp (hfSV i₁ hi₁') with ⟨l₁, _, h1⟩
    rcases Finset.mem_image.mp (hfSV i₂ hi₂') with ⟨l₂, _, h2⟩
    exact hne (congrArg Sigma.fst (cB.injective (h1.trans (hEq.trans h2.symm))))
  have hSbad : S_bad.card ≤ X.card + U_v.card + (K_star.card - Q.card) := by
    have h1 : S_bad.card ≤ (X ∪ U_v).card + (K_star \ Q).card :=
      Finset.card_union_le (X ∪ U_v) (K_star \ Q)
    have h2 := Finset.card_union_le X U_v
    have h3 := Finset.card_sdiff_of_subset hQsub
    omega
  omega

set_option maxHeartbeats 400000 in
/-- **Subgraph Removal Bound for `Δ(H) ≤ 2`**:
For EVERY graph `H` with `∀ v, H.degree v ≤ 2` and EVERY `q : ℕ`, there exists `R ≤ H` such that:
1. `matchingNum R ≤ q`, and
2. `matchingNum (H \ R) + min q (matchingNum H) + tauK H 1 ≤ H.edgeSet.ncard`. -/
theorem deg_le_two_subgraph_remove {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) (q : ℕ) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
      matchingNum (H \ R) + min q (matchingNum H) + tauK H 1 ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) → ∀ q : ℕ,
      ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
        matchingNum (H \ R) + min q (matchingNum H) + tauK H 1 ≤ H.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl hdeg q
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH q
    by_cases hbase : q = 0 ∨ H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, ?_, ?_⟩
      · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have hMe : M.edgeSet.ncard = 0 := by
          have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
          simp at this; omega
        omega
      · have hEq : H \ ⊥ = H := by ext x y; simp
        rw [hEq]
        have hnt := matchingNum_add_tauK_one_le_edges H
        rcases hbase with rfl | h0
        · simp only [Nat.zero_min, add_zero]; exact hnt
        · have hnu0 : matchingNum H = 0 := by
            obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
            have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
            omega
          rw [hnu0, Nat.min_zero, add_zero]; omega
    · push Not at hbase
      rcases hbase with ⟨hq_pos, hm_pos⟩
      by_cases hex2 : ∃ u : Fin N, H.degree u = 2
      · obtain ⟨u, hu2⟩ := hex2
        let R₀ : SimpleGraph (Fin N) :=
          { Adj := fun x y => H.Adj x y ∧ (x = u ∨ y = u)
            symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
            loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
        set H' := deleteVertsEdges H {u}
        have hH'_deg : ∀ v : Fin N, H'.degree v ≤ 2 := fun v =>
          le_trans (degree_le_of_le (v := v) (deleteVertsEdges_le H {u})) (hdegH v)
        have hE_split : H'.edgeSet.ncard + 2 = H.edgeSet.ncard := by
          have hdisj : Disjoint H'.edgeFinset R₀.edgeFinset := by
            rw [Finset.disjoint_left]; intro e he1 he2
            induction e using Sym2.ind with | _ a b =>
            have h1 := mem_edgeFinset.mp he1; have h2 := mem_edgeFinset.mp he2
            rcases h2.2 with rfl | rfl
            · exact h1.2.1 (Finset.mem_singleton_self _)
            · exact h1.2.2 (Finset.mem_singleton_self _)
          have hunion : H'.edgeFinset ∪ R₀.edgeFinset = H.edgeFinset := by
            ext e; induction e using Sym2.ind with | _ a b =>
            simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
            constructor
            · rintro (h1 | h2)
              · exact h1.1
              · exact h2.1
            · intro h1
              by_cases hau : a = u
              · exact Or.inr ⟨h1, Or.inl hau⟩
              · by_cases hbu : b = u
                · exact Or.inr ⟨h1, Or.inr hbu⟩
                · exact Or.inl ⟨h1, by simp [hau], by simp [hbu]⟩
          have hR0_card : R₀.edgeFinset.card = 2 := by
            have hbi : R₀.edgeFinset = (H.neighborFinset u).image (fun w => s(u, w)) := by
              ext e; induction e using Sym2.ind with | _ a b =>
              simp only [mem_edgeFinset, Finset.mem_image, mem_neighborFinset, R₀]
              constructor
              · rintro ⟨hab, rfl | rfl⟩
                · exact ⟨b, hab, rfl⟩
                · exact ⟨a, hab.symm, Sym2.eq_swap⟩
              · rintro ⟨w, huw, hEq⟩
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨huw, Or.inl rfl⟩
                · exact ⟨huw.symm, Or.inr rfl⟩
            rw [hbi, Finset.card_image_of_injOn (fun w₁ _ w₂ _ hEq => by
              rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
              · exact h
              · exact h2.trans h1),
              H.card_neighborFinset_eq_degree, hu2]
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hunion, hR0_card] at hc
          rw [← H'.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
          exact hc.symm
        have htau_le : tauK H 1 ≤ tauK H' 1 + 1 := by
          have h1 := tauK_one_le_add_deleteVertsEdges H {u}
          simpa only [Finset.card_singleton, add_comm] using h1
        have hnu_le : matchingNum H ≤ matchingNum H' + 1 := by
          obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H
          let M' : SimpleGraph (Fin N) := deleteVertsEdges M {u}
          have hM'le : M' ≤ H' := fun _ _ ⟨h1, h2, h3⟩ => ⟨hMle h1, h2, h3⟩
          have hM'deg : ∀ v, M'.degree v ≤ 1 := fun v =>
            le_trans (degree_le_of_le (v := v) (deleteVertsEdges_le M {u})) (hMdeg v)
          have hM'_le_nu : M'.edgeSet.ncard ≤ matchingNum H' :=
            le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun v => by convert hM'deg v, rfl⟩
          have hinc : (M.edgeFinset \ M'.edgeFinset).card ≤ 1 := by
            have hsub : M.edgeFinset \ M'.edgeFinset ⊆
                (M.neighborFinset u).image (fun w => s(u, w)) := by
              intro e he; rcases Finset.mem_sdiff.mp he with ⟨heM, heM'⟩
              induction e using Sym2.ind with | _ a b =>
              have hab := mem_edgeFinset.mp heM
              have hnot : ¬ (a ≠ u ∧ b ≠ u) := fun ⟨ha, hb⟩ =>
                heM' (mem_edgeFinset.mpr ⟨hab, by simp [ha], by simp [hb]⟩)
              by_cases hau : a = u
              · subst hau; exact Finset.mem_image.mpr ⟨b, (mem_neighborFinset ..).mpr hab, rfl⟩
              · have hbu : b = u := by tauto
                subst hbu; exact Finset.mem_image.mpr ⟨a, (mem_neighborFinset ..).mpr hab.symm, Sym2.eq_swap⟩
            calc (M.edgeFinset \ M'.edgeFinset).card
                ≤ ((M.neighborFinset u).image (fun w => s(u, w))).card := Finset.card_le_card hsub
              _ ≤ (M.neighborFinset u).card := Finset.card_image_le
              _ = M.degree u := M.card_neighborFinset_eq_degree u
              _ ≤ 1 := hMdeg u
          have hsubM : M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
            induction e using Sym2.ind with | _ a b =>
            exact mem_edgeFinset.mpr (deleteVertsEdges_le M {u} (mem_edgeFinset.mp he))
          have hcard := Finset.card_sdiff_add_card_eq_card hsubM
          have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
          have hM'eq : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
          omega
        obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih H'.edgeSet.ncard (by omega) H' rfl hH'_deg (q - 1)
        let R := R₀ ⊔ R'
        have hRle : R ≤ H := sup_le (fun _ _ h => h.1) (le_trans hR'le (deleteVertsEdges_le H {u}))
        have hRnu : matchingNum R ≤ q := by
          obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R
          let M' : SimpleGraph (Fin N) := deleteVertsEdges M {u}
          have hM'le : M' ≤ R' := fun _ _ ⟨h1, h2, h3⟩ => by
            rcases hMle h1 with ⟨_, rfl | rfl⟩ | hR'
            · exact absurd (Finset.mem_singleton_self _) h2
            · exact absurd (Finset.mem_singleton_self _) h3
            · exact hR'
          have hM'deg : ∀ v, M'.degree v ≤ 1 := fun v =>
            le_trans (degree_le_of_le (v := v) (deleteVertsEdges_le M {u})) (hMdeg v)
          have hM'_le_nu : M'.edgeSet.ncard ≤ matchingNum R' :=
            le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun v => by convert hM'deg v, rfl⟩
          have hinc : (M.edgeFinset \ M'.edgeFinset).card ≤ 1 := by
            have hsub : M.edgeFinset \ M'.edgeFinset ⊆
                (M.neighborFinset u).image (fun w => s(u, w)) := by
              intro e he; rcases Finset.mem_sdiff.mp he with ⟨heM, heM'⟩
              induction e using Sym2.ind with | _ a b =>
              have hab := mem_edgeFinset.mp heM
              have hnot : ¬ (a ≠ u ∧ b ≠ u) := fun ⟨ha, hb⟩ =>
                heM' (mem_edgeFinset.mpr ⟨hab, by simp [ha], by simp [hb]⟩)
              by_cases hau : a = u
              · subst hau; exact Finset.mem_image.mpr ⟨b, (mem_neighborFinset ..).mpr hab, rfl⟩
              · have hbu : b = u := by tauto
                subst hbu; exact Finset.mem_image.mpr ⟨a, (mem_neighborFinset ..).mpr hab.symm, Sym2.eq_swap⟩
            calc (M.edgeFinset \ M'.edgeFinset).card
                ≤ ((M.neighborFinset u).image (fun w => s(u, w))).card := Finset.card_le_card hsub
              _ ≤ (M.neighborFinset u).card := Finset.card_image_le
              _ = M.degree u := M.card_neighborFinset_eq_degree u
              _ ≤ 1 := hMdeg u
          have hsubM : M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
            induction e using Sym2.ind with | _ a b =>
            exact mem_edgeFinset.mpr (deleteVertsEdges_le M {u} (mem_edgeFinset.mp he))
          have hcard := Finset.card_sdiff_add_card_eq_card hsubM
          have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
          have hM'eq : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
          omega
        have hsdiff_eq : H \ R = H' \ R' := by
          ext x y
          simp only [sdiff_adj, R, sup_adj, R₀, H', deleteVertsEdges, Finset.mem_singleton]
          tauto
        refine ⟨R, hRle, hRnu, ?_⟩
        rw [hsdiff_eq]
        omega
      · -- No vertex of degree 2: `H` is a matching (`∀ v, H.degree v ≤ 1`)!
        push Not at hex2
        have hdeg1 : ∀ v : Fin N, H.degree v ≤ 1 := fun v => by have := hdegH v; have := hex2 v; omega
        have hne_e : H.edgeFinset.Nonempty := Finset.card_pos.mp (by
          rw [← H.coe_edgeFinset, Set.ncard_coe_finset] at hm_pos; exact Nat.pos_of_ne_zero hm_pos)
        obtain ⟨e₀, he₀⟩ := hne_e
        induction e₀ using Sym2.ind with
        | _ u v =>
          have huv : H.Adj u v := mem_edgeFinset.mp he₀
          let R₀ : SimpleGraph (Fin N) :=
            { Adj := fun x y => (x = u ∧ y = v) ∨ (x = v ∧ y = u)
              symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
              loopless := ⟨fun x h => by
                rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
                · exact huv.ne h2
                · exact huv.ne.symm h2⟩ }
          set H' := H \ R₀
          have hH'_deg : ∀ w : Fin N, H'.degree w ≤ 1 := fun w =>
            le_trans (degree_le_of_le (v := w) (fun _ _ h => h.1)) (hdeg1 w)
          have hH'_deg2 : ∀ w : Fin N, H'.degree w ≤ 2 := fun w => le_trans (hH'_deg w) (by omega)
          have hE_split : H'.edgeSet.ncard + 1 = H.edgeSet.ncard := by
            have hR0_e : R₀.edgeFinset = {s(u, v)} := by
              ext e; induction e using Sym2.ind with | _ a b =>
              simp only [mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff, R₀]
              rfl
            have hsub : R₀.edgeFinset ⊆ H.edgeFinset := by
              rw [hR0_e, Finset.singleton_subset_iff]; exact he₀
            have hH'_e : H'.edgeFinset = H.edgeFinset \ R₀.edgeFinset := by
              ext e; induction e using Sym2.ind with | _ a b =>
              simp only [mem_edgeFinset, Finset.mem_sdiff, H']
              rfl
            have hc := Finset.card_sdiff_add_card_eq_card hsub
            rw [← hH'_e, hR0_e, Finset.card_singleton] at hc
            rw [← H'.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
            exact hc
          have htau0 : tauK H 1 = 0 := by
            have hle : tauK H 1 ≤ (∅ : Finset (Fin N)).card := by
              unfold tauK
              exact Nat.sInf_le ⟨∅, rfl, (hasABColoring_zero_iff _ 1).mpr (fun w => by
                have hEq : deleteVertsEdges H ∅ = H := by ext x y; simp [deleteVertsEdges]
                rw [hEq]; exact hdeg1 w)⟩
            simp at hle; exact hle
          have hnuH : matchingNum H = H.edgeSet.ncard := by
            apply le_antisymm
            · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
              have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
              omega
            · exact le_matchingNum_of_hasMatchingOfSize ⟨H, le_rfl, fun w => by convert hdeg1 w, rfl⟩
          have hnuH' : matchingNum H' = H'.edgeSet.ncard := by
            apply le_antisymm
            · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H'
              have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
              omega
            · exact le_matchingNum_of_hasMatchingOfSize ⟨H', le_rfl, fun w => by convert hH'_deg w, rfl⟩
          obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih H'.edgeSet.ncard (by omega) H' rfl
            (fun w => by convert hH'_deg2 w) (q - 1)
          let R := R₀ ⊔ R'
          have hRle : R ≤ H := sup_le (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm)
            (le_trans hR'le (fun _ _ h => h.1))
          have hRnu : matchingNum R ≤ q := by
            obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R
            let M' : SimpleGraph (Fin N) := M \ R₀
            have hM'le : M' ≤ R' := fun _ _ ⟨h1, h2⟩ => (hMle h1).resolve_left h2
            have hM'deg : ∀ w, M'.degree w ≤ 1 := fun w =>
              le_trans (degree_le_of_le (v := w) (fun _ _ h => h.1)) (hMdeg w)
            have hM'_le_nu : M'.edgeSet.ncard ≤ matchingNum R' :=
              le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun w => by convert hM'deg w, rfl⟩
            have hdiff : (M.edgeFinset \ M'.edgeFinset).card ≤ 1 := by
              have hsub : M.edgeFinset \ M'.edgeFinset ⊆ {s(u, v)} := by
                intro e he; rcases Finset.mem_sdiff.mp he with ⟨heM, heM'⟩
                induction e using Sym2.ind with | _ a b =>
                have hab := mem_edgeFinset.mp heM
                have hR0ab : R₀.Adj a b := by
                  by_contra hno; exact heM' (mem_edgeFinset.mpr ⟨hab, hno⟩)
                simp only [Finset.mem_singleton, Sym2.eq_iff]; exact hR0ab
              calc (M.edgeFinset \ M'.edgeFinset).card ≤ ({s(u, v)} : Finset _).card := Finset.card_le_card hsub
                _ = 1 := Finset.card_singleton _
            have hsubM : M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
              induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
            have hcard := Finset.card_sdiff_add_card_eq_card hsubM
            have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
            have hM'eq : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
            omega
          have hsdiff_eq : H \ R = H' \ R' := by
            ext x y; simp only [sdiff_adj, R, sup_adj, H']; tauto
          refine ⟨R, hRle, hRnu, ?_⟩
          rw [hsdiff_eq, htau0, hnuH]
          omega

/-- Reusable matching extraction from a star forest copy: if `I` is a set of star indices
each using an edge of `H_sub`, then `I.card ≤ matchingNum H_sub`. -/
lemma starForest_hit_le_matchingNum {N : ℕ} {G H_sub : SimpleGraph (Fin N)}
    {b : List ℕ} (c : (starForestL b).Copy G)
    {I : Finset (Fin b.length)}
    (hI : ∀ i ∈ I, ∃ l : Fin b[i], H_sub.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    I.card ≤ matchingNum H_sub := by
  have hex : ∀ i : {i : Fin b.length // i ∈ I},
      ∃ l : Fin b[i.1], H_sub.Adj (c ⟨i.1, 0⟩) (c ⟨i.1, l.succ⟩) :=
    fun ⟨i, hi⟩ => hI i hi
  choose f hf using hex
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ i : {i : Fin b.length // i ∈ I},
        (x = c ⟨i.1, 0⟩ ∧ y = c ⟨i.1, (f i).succ⟩) ∨ (x = c ⟨i.1, (f i).succ⟩ ∧ y = c ⟨i.1, 0⟩)
      symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨i, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact Fin.succ_ne_zero (f i) (eq_of_heq (Sigma.ext_iff.mp (c.injective h2.symm)).2)
        · exact Fin.succ_ne_zero (f i) (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)⟩ }
  have hMle : M ≤ H_sub := by rintro x y ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact hf i; exact (hf i).symm
  have hMdeg : ∀ v : Fin N, M.degree v ≤ 1 := by
    intro v; rw [← M.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
    rw [mem_neighborFinset] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ <;> rcases hw₂ with ⟨i₂, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩
    · have hi : i₁ = i₂ := Subtype.ext (congrArg Sigma.fst (c.injective (h1.symm.trans h2)))
      subst hi; rfl
    · exfalso; have hsig := c.injective (h2.symm.trans h1)
      have hi : i₂ = i₁ := Subtype.ext (congrArg Sigma.fst hsig); subst hi
      exact Fin.succ_ne_zero (f i₂) (eq_of_heq (Sigma.ext_iff.mp hsig).2)
    · exfalso; have hsig := c.injective (h1.symm.trans h2)
      have hi : i₁ = i₂ := Subtype.ext (congrArg Sigma.fst hsig); subst hi
      exact Fin.succ_ne_zero (f i₁) (eq_of_heq (Sigma.ext_iff.mp hsig).2)
    · have hi : i₁ = i₂ := Subtype.ext (congrArg Sigma.fst (c.injective (h1.symm.trans h2)))
      subst hi; rfl
  let efn : {i : Fin b.length // i ∈ I} → Sym2 (Fin N) := fun i => s(c ⟨i.1, 0⟩, c ⟨i.1, (f i).succ⟩)
  have hefn_inj : Function.Injective efn := fun i₁ i₂ hEq => by
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact Subtype.ext (congrArg Sigma.fst (c.injective h0))
    · exact Subtype.ext (congrArg Sigma.fst (c.injective h0))
  have hMcard : I.card ≤ M.edgeSet.ncard := by
    have hsub : Finset.univ.image efn ⊆ M.edgeFinset := fun e he => by
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact mem_edgeFinset.mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hefn_inj, Finset.card_univ, Fintype.card_coe] at hc
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset]; exact hc
  exact le_trans hMcard (le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => by convert hMdeg v, rfl⟩)

set_option maxHeartbeats 400000 in
/-- **Zero-`b*`, Zero-Extra-`U` Blue `b_x` Matching-and-Excess Bound**:
For ANY `R_H ≤ H_2 = deleteVertsEdges H (Us 3)` (with `H_B := H_2 \ R_H`) and
`cB : (starForestL b_x).Copy (G \ R_H)` (where `b_x` is valid with entries `≤ D`, `4 ≤ D`):
`2 * (b_x.length - X.card - (Us 3).card) + (countGe b_x 3 - X.card - (Us 3).card) +
  ∑ h ∈ Icc 3 D, (countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0)) ≤
  K_star.card + 2 * matchingNum H_B`! -/
theorem blue_bx_zero_b_matching_bound {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {R_H : SimpleGraph (Fin N)}
    {b_x : List ℕ} (hb : IsValidSeq b_x) (hb_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (cB : (starForestL b_x).Copy (G \ R_H)) :
    2 * (b_x.length - X.card - (Us 3).card) + (countGe b_x 3 - X.card - (Us 3).card) +
      ∑ h ∈ Finset.Icc 3 D, (countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0)) ≤
      K_star.card + 2 * matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R_H) := by
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  set H_B := deleteVertsEdges H U \ R_H
  let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
  have hUs'3 : Us' 3 = U := by simp only [Us', show 3 ≤ D - 1 by omega, ↓reduceIte, U]
  let starV : Fin b_x.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b_x[i] + 1))).image (fun l => cB ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b_x.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cB.injective hEq)).symm)
  let I_X := (Finset.univ : Finset (Fin b_x.length)).filter (fun i => ¬ Disjoint (starV i) X)
  let I_notX := (Finset.univ : Finset (Fin b_x.length)) \ I_X
  have hIX_le : I_X.card ≤ X.card := by
    have hex : ∀ i ∈ I_X, ∃ w ∈ X, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfX hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_X then f i h else cB ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfX i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  have hInotX_ge : b_x.length - X.card ≤ I_notX.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_X)
    change I_notX.card + I_X.card = (Finset.univ : Finset (Fin b_x.length)).card at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  let I_HB := I_notX.filter (fun i => ∃ l : Fin b_x[i], H_B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
  have hIHB_le : I_HB.card ≤ matchingNum H_B :=
    starForest_hit_le_matchingNum cB (fun _ hi => (Finset.mem_filter.mp hi).2)
  -- Per-star bound for `i ∈ I_notX`:
  let I_U := I_notX.filter (fun i => ¬ Disjoint (starV i) U)
  have hIU_le : I_U.card ≤ U.card := by
    have hex : ∀ i ∈ I_U, ∃ w ∈ U, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfU hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_U then f i h else cB ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfU i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  have hper : ∀ i ∈ I_notX,
      (if i ∉ I_U then 2 else 0) + (if 3 ≤ b_x[i] ∧ Disjoint (starV i) U then 1 else 0) +
        (∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) ≤
      (starV i ∩ K_star).card + (if i ∈ I_HB then 2 else 0) := by
    intro i hi
    have hdisjX : Disjoint (starV i) X := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hnotX : ∀ k : Fin (b_x[i] + 1), cB ⟨i, k⟩ ∉ X := fun k =>
      Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hpos_bi : 1 ≤ b_x[i] := isValidSeq_pos hb i
    have hleD_bi : b_x[i] ≤ D := hb_leD i
    have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N, (deleteVertsEdges H (Us' h)).degree w ≤ h - 1 :=
      fun h hh w => hUs_deg h hh w
    have hnotK_hits : cB ⟨i, 0⟩ ∉ K_star → ∀ h ∈ Finset.Icc 3 D, h ≤ b_x[i] → ¬ Disjoint (starV i) (Us' h) := by
      intro hc0 h hh hbi hdisjU
      have hsub : (Finset.univ : Finset (Fin b_x[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H (Us' h)).neighborFinset (cB ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun r => b_x[r]) i l)
        have h0U : cB ⟨i, 0⟩ ∉ Us' h :=
          Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hlU : cB ⟨i, l.succ⟩ ∉ Us' h :=
          Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
        exact (mem_neighborFinset ..).mpr ⟨⟨⟨hadj.1, fun hint => hc0 hint.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
      have hinj : Function.Injective (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          (deleteVertsEdges H (Us' h)).card_neighborFinset_eq_degree] at hc
      have := hUs'_deg h hh (cB ⟨i, 0⟩); omega
    by_cases hc0K : cB ⟨i, 0⟩ ∈ K_star
    · by_cases hiU : i ∈ I_U
      · -- `i ∈ I_U` (`¬ Disjoint (starV i) U`): first two terms are `0`!
        have hndU : ¬ Disjoint (starV i) U := (Finset.mem_filter.mp hiU).2
        rw [if_neg (not_not.mpr hiU), if_neg (fun h => hndU h.2), zero_add, zero_add]
        set S_ex := (Finset.Icc 3 D).filter (fun h => h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h))
        have hsum_eq : (∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) = S_ex.card := by
          rw [← Finset.sum_filter]; simp [S_ex]
        rw [hsum_eq]
        by_cases hSne : S_ex.Nonempty
        · set h₀ := S_ex.min' hSne
          have hh₀_mem : h₀ ∈ S_ex := Finset.min'_mem S_ex hSne
          have hh₀_icc : h₀ ∈ Finset.Icc 3 D := (Finset.mem_filter.mp hh₀_mem).1
          have hh₀_le : h₀ ≤ b_x[i] := (Finset.mem_filter.mp hh₀_mem).2.1
          have hh₀_disj : Disjoint (starV i) (Us' h₀) := (Finset.mem_filter.mp hh₀_mem).2.2
          have hSex_le : S_ex.card ≤ b_x[i] - h₀ + 1 := by
            have hsub : S_ex ⊆ Finset.Icc h₀ b_x[i] := fun h hh =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le S_ex h hh, (Finset.mem_filter.mp hh).2.1⟩
            have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
          let L_out := (Finset.univ : Finset (Fin b_x[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ K_star)
          have hLout_le : L_out.card ≤ h₀ - 1 := by
            have hsub : L_out.image (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) ⊆
                (deleteVertsEdges H (Us' h₀)).neighborFinset (cB ⟨i, 0⟩) := by
              intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
              have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun r => b_x[r]) i l)
              have h0U : cB ⟨i, 0⟩ ∉ Us' h₀ :=
                Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
              have hlU : cB ⟨i, l.succ⟩ ∉ Us' h₀ :=
                Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
              exact (mem_neighborFinset ..).mpr
                ⟨⟨⟨hadj.1, fun hint => (Finset.mem_filter.mp hl).2 hint.2.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
            have hinj : Function.Injective (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj,
                (deleteVertsEdges H (Us' h₀)).card_neighborFinset_eq_degree] at hc
            have := hUs'_deg h₀ hh₀_icc (cB ⟨i, 0⟩); omega
          let L_in := (Finset.univ : Finset (Fin b_x[i])) \ L_out
          have hLin_sub : insert (cB ⟨i, 0⟩) (L_in.image (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
            · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
              have hlK : cB ⟨i, l.succ⟩ ∈ K_star := by
                by_contra hno; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
              exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
          have hnot0 : cB ⟨i, 0⟩ ∉ L_in.image (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
            exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cB.injective hEq)).2)
          have hK_ge : b_x[i] - (h₀ - 1) + 1 ≤ (starV i ∩ K_star).card := by
            have hinj : Function.Injective (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
            have hc := Finset.card_le_card hLin_sub
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
            have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_out)
            change L_in.card + L_out.card = (Finset.univ : Finset (Fin b_x[i])).card at hpart
            simp only [Finset.card_univ, Fintype.card_fin] at hpart; omega
          have hh₀_ge3 : 3 ≤ h₀ := (Finset.mem_Icc.mp hh₀_icc).1
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Finset.card_empty]; omega
      · -- `i ∉ I_U` (`Disjoint (starV i) U`): `cB ⟨i, 0⟩ ∈ K_star \ U` and NO leaf in `U`!
        have hdisjU : Disjoint (starV i) U := by
          by_contra hnd; exact hiU (Finset.mem_filter.mpr ⟨hi, hnd⟩)
        have hnotU : ∀ k : Fin (b_x[i] + 1), cB ⟨i, k⟩ ∉ U := fun k =>
          Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        let L_HB := (Finset.univ : Finset (Fin b_x[i])).filter (fun l => H_B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
        have hLHB_le : L_HB.card ≤ if i ∈ I_HB then 2 else 0 := by
          split_ifs with hiHB
          · have hsub : L_HB.image (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) ⊆ H_B.neighborFinset (cB ⟨i, 0⟩) := by
              intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
              exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
            have hinj : Function.Injective (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, H_B.card_neighborFinset_eq_degree] at hc
            have hdeg2 : H_B.degree (cB ⟨i, 0⟩) ≤ 2 := by
              have h1 := degree_le_of_le (G := H_B) (H := deleteVertsEdges H U) (v := cB ⟨i, 0⟩) (fun _ _ h => h.1)
              have h2 := hUs'_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (cB ⟨i, 0⟩)
              rw [hUs'3] at h2; omega
            omega
          · have hemp : L_HB = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun l hl =>
              hiHB (Finset.mem_filter.mpr ⟨hi, l, (Finset.mem_filter.mp hl).2⟩))
            rw [hemp, Finset.card_empty]
        have hleaf_cov : ∀ l : Fin b_x[i], l ∉ L_HB → cB ⟨i, l.succ⟩ ∈ K_star := by
          intro l hl
          by_contra hno
          have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun r => b_x[r]) i l)
          have hHB : H_B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
            ⟨⟨⟨⟨hadj.1, fun hint => hno hint.2.1⟩, hnotX 0, hnotX l.succ⟩, hnotU 0, hnotU l.succ⟩, hadj.2⟩
          exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHB⟩)
        have htot_v : 1 + b_x[i] ≤ (starV i ∩ K_star).card + (if i ∈ I_HB then 2 else 0) := by
          have hinj : Function.Injective (fun l : Fin (b_x[i] + 1) => cB ⟨i, l⟩) := fun l₁ l₂ h =>
            eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
          have hcard_sv : (starV i).card = b_x[i] + 1 := by
            dsimp only [starV]
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          have hsub : starV i ⊆ (starV i ∩ K_star) ∪ L_HB.image (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
            refine Fin.cases ?_ (fun l => ?_) k
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩)
            · by_cases hl : l ∈ L_HB
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hleaf_cov l hl⟩)
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
          have hLim : (L_HB.image (fun l : Fin b_x[i] => cB ⟨i, l.succ⟩)).card ≤ L_HB.card := Finset.card_image_le
          omega
        rw [if_pos hiU]
        by_cases hbi3 : 3 ≤ b_x[i]
        · have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) ≤
              b_x[i] - 2 := by
            calc (∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0)
                ≤ ∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] then 1 else 0 :=
                  Finset.sum_le_sum (fun h _ => by split_ifs <;> omega)
              _ = ((Finset.Icc 3 D).filter (fun h => h ≤ b_x[i])).card := by rw [← Finset.sum_filter]; simp
              _ = (Finset.Icc 3 b_x[i]).card := by
                  congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
              _ = b_x[i] - 2 := by rw [Nat.card_Icc]; omega
          rw [if_pos ⟨hbi3, hdisjU⟩]; omega
        · have hz1 : (if 3 ≤ b_x[i] ∧ Disjoint (starV i) U then (1 : ℕ) else 0) = 0 := if_neg (fun h => hbi3 h.1)
          have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
          rw [hz1, hz2]; omega
    · -- Center `cB ⟨i, 0⟩ ∉ K_star`: both excess terms are 0; if `i ∉ I_U` then edge 0 is in `H_B`!
      have hz1 : (if 3 ≤ b_x[i] ∧ Disjoint (starV i) U then (1 : ℕ) else 0) = 0 :=
        if_neg (fun ⟨h3, hdu⟩ => hnotK_hits hc0K 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h3 (hUs'3 ▸ hdu))
      have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun h hh => if_neg (fun ⟨hbi, hdu⟩ => hnotK_hits hc0K h hh hbi hdu))
      rw [hz1, hz2, add_zero, add_zero]
      by_cases hiU : i ∈ I_U
      · rw [if_neg (not_not.mpr hiU)]; exact Nat.zero_le _
      · rw [if_pos hiU]
        have hdisjU : Disjoint (starV i) U := by
          by_contra hnd; exact hiU (Finset.mem_filter.mpr ⟨hi, hnd⟩)
        let l0 : Fin b_x[i] := ⟨0, by omega⟩
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun r => b_x[r]) i l0)
        have h0U : cB ⟨i, 0⟩ ∉ U := Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hlU : cB ⟨i, l0.succ⟩ ∉ U := Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩)
        have hiHB : i ∈ I_HB := Finset.mem_filter.mpr
          ⟨hi, l0, ⟨⟨⟨⟨hadj.1, fun hint => hc0K hint.1⟩, hnotX 0, hnotX l0.succ⟩, h0U, hlU⟩, hadj.2⟩⟩
        rw [if_pos hiHB]; omega
  -- Sum `hper` over `i ∈ I_notX`!
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hS_notU : ∑ i ∈ I_notX, (if i ∉ I_U then (2 : ℕ) else 0) = 2 * (I_notX \ I_U).card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∉ I_U) = I_notX \ I_U by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff], Finset.sum_const, smul_eq_mul, mul_comm]
  have hnotU_ge : b_x.length - X.card - U.card ≤ (I_notX \ I_U).card := by
    have h1 := Finset.le_card_sdiff I_U I_notX; omega
  have hS_K : ∑ i ∈ I_notX, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hS_HB : ∑ i ∈ I_notX, (if i ∈ I_HB then 2 else 0) = 2 * I_HB.card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∈ I_HB) = I_HB by
      ext i; simp only [Finset.mem_filter, I_HB]; tauto, Finset.sum_const, smul_eq_mul, mul_comm]
  have hge_layer : ∀ h : ℕ, ∀ W : Finset (Fin N),
      countGe b_x h - X.card - W.card ≤
        ∑ i ∈ I_notX, if h ≤ b_x[i] ∧ Disjoint (starV i) W then 1 else 0 := by
    intro h W
    let I_h := (Finset.univ : Finset (Fin b_x.length)).filter (fun i => h ≤ b_x[i])
    let I_W := (Finset.univ : Finset (Fin b_x.length)).filter (fun i => ¬ Disjoint (starV i) W)
    have hIh_card : I_h.card = countGe b_x h := (countGe_eq_card_fin b_x h).symm
    have hIW_le : I_W.card ≤ W.card := by
      have hex : ∀ i ∈ I_W, ∃ w ∈ W, w ∈ starV i := fun i hi => by
        obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
        exact ⟨w, hw2, hw1⟩
      choose f hfW hfS using hex
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ I_W then f i hi else cB ⟨i, 0⟩)
        (fun i hi => by
          have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
          exact Finset.mem_coe.mpr (hfW i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
      dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
    have hsub : I_h \ (I_X ∪ I_W) ⊆ I_notX.filter (fun i => h ≤ b_x[i] ∧ Disjoint (starV i) W) := by
      intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hih, hnot⟩
      rw [Finset.mem_union, not_or] at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot.1⟩,
        (Finset.mem_filter.mp hih).2, ?_⟩
      by_contra hnd; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hc := Finset.card_le_card hsub
    have hsum_eq : (∑ i ∈ I_notX, if h ≤ b_x[i] ∧ Disjoint (starV i) W then 1 else 0) =
        (I_notX.filter (fun i => h ≤ b_x[i] ∧ Disjoint (starV i) W)).card := by
      rw [← Finset.sum_filter]; simp
    have hsdiff := Finset.le_card_sdiff (I_X ∪ I_W) I_h
    have hun := Finset.card_union_le I_X I_W
    rw [hsum_eq]; omega
  have hS_3 := hge_layer 3 U
  have hS_icc : ∑ h ∈ Finset.Icc 3 D, (countGe b_x h - X.card - (Us' h).card) ≤
      ∑ i ∈ I_notX, ∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun h _ => hge_layer h (Us' h))
  have hS_icc' : ∑ h ∈ Finset.Icc 3 D, (countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0)) =
      ∑ h ∈ Finset.Icc 3 D, (countGe b_x h - X.card - (Us' h).card) :=
    Finset.sum_congr rfl (fun h _ => by simp only [Us']; split_ifs <;> simp)
  rw [hS_notU, hS_HB] at hsum
  omega

/-- **Refined `layerW F' h` Dichotomy (`h ∈ Icc 3 D`, arbitrary `c_a(2)`)**:
For `Ks = [K_star]`, `Δ = w* + r`, `H = deleteVertsEdges (delIntEdges G K_star) X`,
and `F' = shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0`:
for every `h ∈ Icc 3 D`, EITHER `layerW F' h ≤ W_h.card` (where `Δ(H - W_h) ≤ h - 1`),
OR `Δ + layerW F' h ≤ max (countGe a_top (h - 1)) (countGe a_top 2 - 1)`! -/
theorem layerW_F'_dichotomy {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {K_star X W_h : Finset (Fin N)}
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {x₀ : ℕ} (hx₀S : x₀ ∈ S) {a_top b_top : List ℕ} (hb_val : IsValidSeq b_top)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos hb_val) = 2)
    (hcb2 : countGe b_top 2 = 1)
    {h : ℕ} (hh3 : 3 ≤ h)
    (hWh_deg : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) W_h).degree v ≤ h - 1) :
    let Δ := K_star.card / 2 + X.card
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
    layerW F' h ≤ W_h.card ∨ Δ + layerW F' h ≤ max (countGe a_top (h - 1)) (countGe a_top 2 - 1) := by
  intro Δ F'
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) _ 0
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have htau_le : tauK H (h - 1) ≤ W_h.card := by
    unfold tauK
    exact Nat.sInf_le ⟨W_h, rfl, (hasABColoring_zero_iff (deleteVertsEdges H W_h) (h - 1)).mpr hWh_deg⟩
  by_cases hW0 : layerW F' h = 0
  · left; omega
  · have hne_W : ((Finset.Icc 2 (lenFam F' + 1)).filter (fun k => h ≤ ellFam F' k)).Nonempty :=
      Finset.card_pos.mp (by unfold layerW at hW0; omega)
    obtain ⟨k_max, hk_mem, hk_ge⟩ := Finset.exists_max_image _ id hne_W
    have hk_lb : layerW F' h + 1 ≤ k_max := by
      have hsub : (Finset.Icc 2 (lenFam F' + 1)).filter (fun k => h ≤ ellFam F' k) ⊆ Finset.Icc 2 k_max :=
        fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, hk_ge j hj⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
      change layerW F' h ≤ k_max + 1 - 2 at hc; omega
    have hk_ell : h ≤ ellFam F' k_max := (Finset.mem_filter.mp hk_mem).2
    have hF'_ne : F'.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ellFam F' k_max = 0 := by simp [ellFam, hne]
      omega
    obtain ⟨p, hpF', hp_ell⟩ := Finset.exists_mem_eq_sup F' hF'_ne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 k_max)
    have hp_ell' : h ≤ ellPair p.1 p.2 k_max := by
      change ellFam F' k_max = ellPair p.1 p.2 k_max at hp_ell; omega
    let S_k := (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
      (fun q => q.1.val + 1 + (q.2.val + 1) = k_max)
    have hSk_ne : S_k.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ellPair p.1 p.2 k_max = 0 := by unfold ellPair ell; change S_k.sup _ = 0; rw [hne]; simp
      omega
    obtain ⟨⟨i, j⟩, hij, hij_eq⟩ := Finset.exists_mem_eq_sup S_k hSk_ne (fun q => p.1[q.1] + p.2[q.2] - 1)
    have hk_eq : i.val + 1 + (j.val + 1) = k_max := (Finset.mem_filter.mp hij).2
    have hval : h ≤ p.1[i] + p.2[j] - 1 := by
      change ellPair p.1 p.2 k_max = p.1[i] + p.2[j] - 1 at hij_eq; omega
    have hp1_v := (hF'_val p hpF').1
    have hp2_v := (hF'_val p hpF').2
    by_cases hu_h : h ≤ p.1[i]
    · left
      have hi_lt : i.val < countGe p.1 h := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt h).mp hu_h
      have htau := tauK_ge_of_arrows_left hp2_v (hArr_F' p hpF') (k := h - 1)
        (by rw [show h - 1 + 1 = h by omega]; omega)
      rw [show h - 1 + 1 = h by omega] at htau
      omega
    · by_cases hv_h : h ≤ p.2[j]
      · left
        have hj_lt : j.val < countGe p.2 h := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt h).mp hv_h
        have htau := tauK_ge_of_arrows_right hp1_v (hArr_F' p hpF') (k := h - 1)
          (by rw [show h - 1 + 1 = h by omega]; omega)
        rw [show h - 1 + 1 = h by omega] at htau
        omega
      · right
        have hu2 : 2 ≤ p.1[i] := by omega
        have hv2 : 2 ≤ p.2[j] := by omega
        rcases mem_shiftFam_iff.mp hpF' with ⟨_, z, hz_add, c0, hc0, hp1_eq, hp2_eq⟩
        have hc0z : c0 = 0 := by omega
        subst hc0z
        rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hp1_eq
        rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hp2_eq
        rcases (mem_finsetAdd_iff ..).mp hz_add with ⟨x, hxS, y, hyA, rfl⟩
        have hx_le := hS x hxS
        have hy_le : y ≤ Δ := by
          have := achievableSet_le_delta (Ks := [K_star]) (List.nodup_singleton _) (X := X) hyA
          simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Δ] using this
        have hcb2' : countGe b_top 2 = countGe m 2 - (d - x₀) := by
          rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
        have hcm2 : countGe m 2 = d - x₀ + 1 := by omega
        by_cases hv3 : 3 ≤ p.2[j]
        · have hi_lt : i.val < countGe p.1 2 := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt 2).mp hu2
          have hj_lt : j.val < countGe p.2 3 := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt 3).mp hv3
          have hcp1 : countGe p.1 2 = countGe n 2 - (x + y) := by
            rw [hp1_eq]; exact ns_countGe_drop_antitone hn.2.2 (x + y) 2
          have hcp2 : countGe p.2 3 = countGe m 3 - (d + Δ - (x + y)) := by
            rw [hp2_eq]; exact ns_countGe_drop_antitone hm.2.2 (d + Δ - (x + y)) 3
          have hca2 : countGe a_top 2 = countGe n 2 - x₀ := by
            rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ 2
          have hcb3_0 : countGe b_top 3 = 0 := by
            by_contra hpos
            have h0lt : 0 < b_top.length := isValidSeq_length_pos hb_val
            have hb0_ge3 : 3 ≤ b_top[0]'h0lt :=
              (getElem_ge_iff_lt_countGe hb_val.2.2 h0lt 3).mpr (by omega)
            omega
          have hcm3 : countGe m 3 ≤ d - x₀ := by
            have h1 : countGe b_top 3 = countGe m 3 - (d - x₀) := by
              rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 3
            omega
          have hx₀_le := hS x₀ hx₀S
          omega
        · -- `p.2[j] = 2`, so `h - 1 ≤ p.1[i]`!
          have hu_hm1 : h - 1 ≤ p.1[i] := by omega
          have hi_lt : i.val < countGe p.1 (h - 1) := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt (h - 1)).mp hu_hm1
          have hj_lt : j.val < countGe p.2 2 := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt 2).mp hv2
          have hcp1 : countGe p.1 (h - 1) = countGe n (h - 1) - (x + y) := by
            rw [hp1_eq]; exact ns_countGe_drop_antitone hn.2.2 (x + y) (h - 1)
          have hcp2 : countGe p.2 2 = countGe m 2 - (d + Δ - (x + y)) := by
            rw [hp2_eq]; exact ns_countGe_drop_antitone hm.2.2 (d + Δ - (x + y)) 2
          have hca_hm1 : countGe a_top (h - 1) = countGe n (h - 1) - x₀ := by
            rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ (h - 1)
          have hx₀_le := hS x₀ hx₀S
          omega

/-- Antitonicity helper for `x₀ < x` in `shiftFam n m d S 0`:
`countGe (m.drop (d - x)) 2 = (x - x₀) + 1`, `countGe (m.drop (d - x)) h ≤ x - x₀` for `3 ≤ h`,
and `(n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ (n.drop x₀).length - 1`. -/
lemma shiftFam_gt_x0_antitone {n m : List ℕ} (_hn : IsValidSeq n) (hm : IsValidSeq m)
    {d x₀ x : ℕ} (hx₀ : x₀ ≤ d) (hx : x ≤ d) (hlt : x₀ < x)
    {a_top b_top : List ℕ} (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb_val : IsValidSeq b_top) (hb2 : b_top[0]'(isValidSeq_length_pos hb_val) = 2)
    (hcb2 : countGe b_top 2 = 1)
    (hax_pos : 1 ≤ (n.drop x).length) :
    countGe (m.drop (d - x)) 2 = (x - x₀) + 1 ∧
    (∀ h, 3 ≤ h → countGe (m.drop (d - x)) h ≤ x - x₀) ∧
    (n.drop x).length + (x - x₀) = a_top.length ∧
    (m.drop (d - x)).length = b_top.length + (x - x₀) := by
  have hcb2' : countGe b_top 2 = countGe m 2 - (d - x₀) := by
    rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
  have hcm2 : countGe m 2 = d - x₀ + 1 := by omega
  have hcb3_0 : countGe b_top 3 = 0 := by
    by_contra hpos
    have h0lt : 0 < b_top.length := isValidSeq_length_pos hb_val
    have hb0_ge3 : 3 ≤ b_top[0]'h0lt :=
      (getElem_ge_iff_lt_countGe hb_val.2.2 h0lt 3).mpr (by omega)
    omega
  have hcm3 : countGe m 3 ≤ d - x₀ := by
    have h1 : countGe b_top 3 = countGe m 3 - (d - x₀) := by
      rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 3
    omega
  have h1 : countGe (m.drop (d - x)) 2 = (x - x₀) + 1 := by
    rw [ns_countGe_drop_antitone hm.2.2 (d - x) 2]; omega
  have h2 : ∀ h, 3 ≤ h → countGe (m.drop (d - x)) h ≤ x - x₀ := by
    intro h hh
    have hle := ns_countGe_antitone (m.drop (d - x)) hh
    rw [ns_countGe_drop_antitone hm.2.2 (d - x) 3] at hle; omega
  have h3 : (n.drop x).length + (x - x₀) = a_top.length := by
    rw [ha_eq, List.length_drop]
    rw [List.length_drop] at hax_pos ⊢; omega
  have h4 : (m.drop (d - x)).length = b_top.length + (x - x₀) := by
    have hbt_pos := isValidSeq_length_pos hb_val
    rw [hb_eq, List.length_drop] at hbt_pos ⊢; rw [List.length_drop]; omega
  exact ⟨h1, h2, h3, h4⟩

/-- Complete classification of `layerW (shiftFam n m d S 0) h` for `h ∈ Icc 3 D`:
either `h ∉ C_hit`, or it is achieved at `u = 1, v = h` by some `x ∈ S` (`x₀ < x`),
or it is achieved at `2 ≤ u, 3 ≤ v, u + v = h + 1` by some `x ∈ S` (`x₀ < x`). -/
theorem shiftFam_layerW_h_cases {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d x₀ h : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S)
    {a_top b_top : List ℕ} (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb_val : IsValidSeq b_top) (hb2 : b_top[0]'(isValidSeq_length_pos hb_val) = 2)
    (hcb2 : countGe b_top 2 = 1) (hh3 : 3 ≤ h) :
    let F := shiftFam n m d S 0
    layerW F h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) ∨
    (∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
      1 ≤ countGe (m.drop (d - x)) h ∧
      layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∨
    (∃ x ∈ S, ∃ u v : ℕ, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
      2 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW F h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1) := by
  intro F
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  by_cases hW0 : layerW F h = 0
  · left; omega
  · have hne_W : ((Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k)).Nonempty :=
      Finset.card_pos.mp (by unfold layerW at hW0; omega)
    obtain ⟨k_max, hk_mem, hk_ge⟩ := Finset.exists_max_image _ id hne_W
    have hk_lb : layerW F h + 1 ≤ k_max := by
      have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) ⊆ Finset.Icc 2 k_max :=
        fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, hk_ge j hj⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
      change layerW F h ≤ k_max + 1 - 2 at hc; omega
    have hk_ell : h ≤ ellFam F k_max := (Finset.mem_filter.mp hk_mem).2
    have hF_ne : F.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ellFam F k_max = 0 := by simp [ellFam, hne]
      omega
    obtain ⟨p, hpF, hp_ell⟩ := Finset.exists_mem_eq_sup F hF_ne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 k_max)
    have hp_ell' : h ≤ ellPair p.1 p.2 k_max := by
      change ellFam F k_max = ellPair p.1 p.2 k_max at hp_ell; omega
    let S_k := (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
      (fun q => q.1.val + 1 + (q.2.val + 1) = k_max)
    have hSk_ne : S_k.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ellPair p.1 p.2 k_max = 0 := by unfold ellPair ell; change S_k.sup _ = 0; rw [hne]; simp
      omega
    obtain ⟨⟨i, j⟩, hij, hij_eq⟩ := Finset.exists_mem_eq_sup S_k hSk_ne (fun q => p.1[q.1] + p.2[q.2] - 1)
    have hk_eq : i.val + 1 + (j.val + 1) = k_max := (Finset.mem_filter.mp hij).2
    have hval : h ≤ p.1[i] + p.2[j] - 1 := by
      change ellPair p.1 p.2 k_max = p.1[i] + p.2[j] - 1 at hij_eq; omega
    have hp1_v := (hF_val p hpF).1
    have hp2_v := (hF_val p hpF).2
    rcases mem_shiftFam_iff.mp hpF with ⟨_, x, hxS, c0, hc0, hp1_eq, hp2_eq⟩
    have hc0z : c0 = 0 := by omega
    subst hc0z
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hp1_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hp2_eq
    have hp_mem : (n.drop x, m.drop (d - x)) ∈ F := by
      have : p = (n.drop x, m.drop (d - x)) := Prod.ext hp1_eq hp2_eq
      rwa [← this]
    have hx_le := hS x hxS
    have hx₀_le := hS x₀ hx₀S
    have hcb2' : countGe b_top 2 = countGe m 2 - (d - x₀) := by
      rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
    have hcm2 : countGe m 2 = d - x₀ + 1 := by omega
    have hcb3_0 : countGe b_top 3 = 0 := by
      by_contra hpos
      have h0lt : 0 < b_top.length := isValidSeq_length_pos hb_val
      have hb0_ge3 : 3 ≤ b_top[0]'h0lt :=
        (getElem_ge_iff_lt_countGe hb_val.2.2 h0lt 3).mpr (by omega)
      omega
    have hcm3 : countGe m 3 ≤ d - x₀ := by
      have h1 : countGe b_top 3 = countGe m 3 - (d - x₀) := by
        rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 3
      omega
    -- Case split on `p.2[j]`: `1`, `2`, or `≥ 3`!
    have hp2_pos := isValidSeq_pos hp2_v j
    have hp1_pos := isValidSeq_pos hp1_v i
    by_cases hv1 : p.2[j] = 1
    · left
      have hu_h : h ≤ p.1[i] := by omega
      have hi_lt : i.val < countGe p.1 h := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt h).mp hu_h
      have hcp1 : countGe p.1 h = countGe n h - x := by rw [hp1_eq]; exact ns_countGe_drop_antitone hn.2.2 x h
      have hca_h : countGe a_top h = countGe n h - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ h
      have hp2_len : p.2.length = m.length - (d - x) := by rw [hp2_eq, List.length_drop]
      have hbt_len : b_top.length = m.length - (d - x₀) := by rw [hb_eq, List.length_drop]
      have hbt_pos := isValidSeq_length_pos hb_val
      omega
    · by_cases hv2 : p.2[j] = 2
      · left
        have hu_hm1 : h - 1 ≤ p.1[i] := by omega
        have hi_lt : i.val < countGe p.1 (h - 1) := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt (h - 1)).mp hu_hm1
        have hj_lt : j.val < countGe p.2 2 := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt 2).mp (le_of_eq hv2.symm)
        have hcp1 : countGe p.1 (h - 1) = countGe n (h - 1) - x := by
          rw [hp1_eq]; exact ns_countGe_drop_antitone hn.2.2 x (h - 1)
        have hca_hm1 : countGe a_top (h - 1) = countGe n (h - 1) - x₀ := by
          rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ (h - 1)
        have hcp2 : countGe p.2 2 = countGe m 2 - (d - x) := by
          rw [hp2_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) 2
        omega
      · -- `3 ≤ p.2[j]`, which forces `x₀ < x`!
        have hv3 : 3 ≤ p.2[j] := by omega
        have hj_lt3 : j.val < countGe p.2 3 := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt 3).mp hv3
        have hcp2_3 : countGe p.2 3 = countGe m 3 - (d - x) := by
          rw [hp2_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) 3
        have hx_gt : x₀ < x := by omega
        by_cases hv_h : h ≤ p.2[j]
        · right; left
          have hj_h : j.val < countGe p.2 h := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt h).mp hv_h
          have hlen1 : p.1.length = (n.drop x).length := congrArg List.length hp1_eq
          have hcg2 : countGe p.2 h = countGe (m.drop (d - x)) h := congrArg (fun l => countGe l h) hp2_eq
          have hi_lt : i.val < (n.drop x).length := hlen1 ▸ i.isLt
          rw [hcg2] at hj_h
          exact ⟨x, hxS, hx_gt, hp_mem, by omega, by omega⟩
        · right; right
          have hh4 : 4 ≤ h := by omega
          have hu_ge2 : 2 ≤ p.1[i] := by omega
          set u := min p.1[i] (h - 2)
          set v := h + 1 - u
          have hu2 : 2 ≤ u := by omega
          have hv3' : 3 ≤ v := by omega
          have huv : u + v = h + 1 := by omega
          have hv_le : v ≤ p.2[j] := by omega
          have hu_le : u ≤ p.1[i] := Nat.min_le_left ..
          have hi_u : i.val < countGe p.1 u := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt u).mp hu_le
          have hj_v : j.val < countGe p.2 v := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt v).mp hv_le
          have hcg1 : countGe p.1 u = countGe (n.drop x) u := congrArg (fun l => countGe l u) hp1_eq
          have hcg2 : countGe p.2 v = countGe (m.drop (d - x)) v := congrArg (fun l => countGe l v) hp2_eq
          rw [hcg1] at hi_u; rw [hcg2] at hj_v
          exact ⟨x, hxS, u, v, hx_gt, hp_mem, hu2, hv3', huv, by omega, by omega, by omega⟩

/-- **Branch 0 (`T = ∅`) Closure**: If `∀ h ∈ Icc 1 D, layerW F h ≤ Δ + layerW F' h`,
then `targetLFam F ≤ G.edgeSet.ncard`. -/
lemma gap3_leaf2_T_empty {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hT0 : ∀ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h ≤
      (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := K_star.card / 2 + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) _ 0
  have hodd := oddDegDComp_card_eq hK
  have hw_eq : (K_star.card - 1) / 2 = K_star.card / 2 := by omega
  have hArr_F' : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG [K_star]
      (List.nodup_singleton _) (List.pairwise_singleton ..) X
    simpa [List.map_cons, List.map_nil, hw_eq, delIntEdgesList, F', Δ, H] using h1
  have hS'_le : ∀ z ∈ finsetAdd S (achievableSet [K_star] X), z ≤ d + Δ := fun z hz => by
    rcases (mem_finsetAdd_iff ..).mp hz with ⟨x, hxS, y, hyA, rfl⟩
    have hx := hS x hxS
    have hy := achievableSet_le_delta (Ks := [K_star]) (List.nodup_singleton _) (X := X) hyA
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hy
    omega
  have hlt : targetLFam F' < targetLFam F := by
    have hΔ_pos : 1 ≤ (([K_star] : List (Finset (Fin N))).map (fun K => (K.card - 1) / 2)).sum + X.card := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq]
      have hK3 := hK.hge; omega
    have h1 := targetLFam_shiftFam_extract_lt (by omega) hn hm hS hell
      (List.nodup_singleton K_star) (fun K hK' => by rw [List.mem_singleton.mp hK']; exact hK) hΔ_pos
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] using h1
  have hIH_H : targetLFam F' ≤ H.edgeSet.ncard := hIH le_rfl hn hm hS'_le hArr_F' hlt
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ + ∑ h ∈ Finset.Icc 1 D, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 D, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 D, (Δ + layerW F' h) := Finset.sum_le_sum hT0
      _ = D * Δ + ∑ h ∈ Finset.Icc 1 D, layerW F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          simp only [Nat.add_sub_cancel]
  have hF'_sum_le : ∑ h ∈ Finset.Icc 1 D, layerW F' h ≤ targetLFam F' := by
    rw [targetLFam_eq_sum_layerW hF'_val]
    have hzero : ∀ h, ellFam F' 2 < h → layerW F' h = 0 := fun h hh => by
      unfold layerW
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, hkell⟩
      have hmono := ellFam_antitone hF'_val (k₁ := 2) (k₂ := k) le_rfl (Finset.mem_Icc.mp hkI).1
      omega
    have hsub : (Finset.Icc 1 D).filter (fun h => h ≤ ellFam F' 2) ⊆ Finset.Icc 1 (ellFam F' 2) :=
      fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
    calc ∑ h ∈ Finset.Icc 1 D, layerW F' h
        = ∑ h ∈ (Finset.Icc 1 D).filter (fun h => h ≤ ellFam F' 2), layerW F' h := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun h => h ≤ ellFam F' 2)]
          have hz : ∑ h ∈ (Finset.Icc 1 D).filter (fun h => ¬ h ≤ ellFam F' 2), layerW F' h = 0 :=
            Finset.sum_eq_zero (fun h hh => hzero h (by have := (Finset.mem_filter.mp hh).2; omega))
          rw [hz, add_zero]
      _ ≤ ∑ h ∈ Finset.Icc 1 (ellFam F' 2), layerW F' h := Finset.sum_le_sum_of_subset hsub
  linarith only [hLF_eq, hsum_le, hF'_sum_le, hIH_H, hWtop, hG_lb]

set_option maxHeartbeats 400000 in
/-- **Unified Zero-`b*` `C_hit ∩ T ≠ ∅` (`u = 1`) Closure for Case 1 (`a_x.length - 1 ≤ ν(H_2)`)
and Case A (`ν(H_2) < a_x.length - 1 ≤ r + U.card + ν(H_2)`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` whenever `W_2 ≤ Δ + U.card + tauK H_2 1`,
every `h ∈ Icc 3 D \ C_T` satisfies `W_h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0)`,
every `h ∈ C_T` satisfies `W_h ≤ a_x.length + countGe b_x h - 1`, and
`a_x.length - 1 ≤ X.card + U.card + matchingNum H_2`! -/
theorem gap3_leaf2_u1_case1_and_A {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    (hArr_F : ArrowsFam G F)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {a_x b_x : List ℕ} (hmem : (a_x, b_x) ∈ F)
    (hb_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hW1 : layerW F 1 ≤ a_x.length + b_x.length - 1)
    (hW2 : layerW F 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW F h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  set H_2 := deleteVertsEdges H U
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have ha : IsValidSeq a_x := (hF_val _ hmem).1
  have hb : IsValidSeq b_x := (hF_val _ hmem).2
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  -- Step 1: Exact zero-`b*` upper bound on `e_h := countGe b_x h - r - (Us' h).card` for EVERY `h ∈ C_T`!
  let e_val : ℕ → ℕ := fun h => countGe b_x h - r - (if h ≤ D - 1 then (Us h).card else 0)
  have he_ub : ∀ h ∈ Finset.Icc 3 D, e_val h ≤ 2 * (w_star - a_x.length + 1) := by
    intro h hh
    have hq_le : 2 * a_x.length - 1 ≤ K_star.card := by omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hq_le
    have hnuQ : matchingNum (inducedOn G Q) < a_x.length := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (inducedOn G Q)
      have hsum_deg : ∑ v : Fin N, M.degree v ≤ Q.card := by
        have hout : ∀ v ∉ Q, M.degree v = 0 := fun v hv => by
          rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hv (hMle ((mem_neighborFinset ..).mp hw)).1
        rw [← Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv => hout v hv)]
        calc ∑ v ∈ Q, M.degree v ≤ ∑ _v ∈ Q, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
          _ = Q.card := by simp
      have hhs := M.sum_degrees_eq_twice_card_edges
      have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hcB_ex : starForestL b_x ⊑ G \ inducedOn G Q := by
      rcases hArr_F _ hmem (inducedOn G Q) (fun _ _ h => h.2.2) with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hnuQ)
      · exact hblue
    obtain ⟨cBQ⟩ := hcB_ex
    have hcb := clique_red_blue_vstar_bound_exact hQsub le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
      (hUs_deg h hh) cBQ
    dsimp only [e_val]
    by_cases hD1 : h ≤ D - 1
    · rw [if_pos hD1] at hcb ⊢; omega
    · rw [if_neg hD1] at hcb ⊢; simp at hcb; omega
  have hclose : layerW F 1 + tauK H_2 1 + ∑ h ∈ C_T, e_val h ≤
      Δ + U.card + H_2.edgeSet.ncard + C_T.card * (w_star - a_x.length + 1) := by
    -- Helper to combine `2 * A + e_3 + ∑_{3..D} e_h ≤ 2 * w* + 1 + 2 * B` with `he_ub`!
    have hhalve : ∀ A B : ℕ,
        2 * A + e_val 3 + ∑ h ∈ Finset.Icc 3 D, e_val h ≤ 2 * w_star + 1 + 2 * B →
        A + ∑ h ∈ C_T, e_val h ≤ w_star + B + (C_T.erase 3).card * (w_star - a_x.length + 1) := by
      intro A B hmain
      have hCT_le : ∑ h ∈ C_T, e_val h ≤ ∑ h ∈ Finset.Icc 3 D, e_val h :=
        Finset.sum_le_sum_of_subset hCT_sub
      have herase_ub : ∑ h ∈ C_T.erase 3, e_val h ≤
          (C_T.erase 3).card * (2 * (w_star - a_x.length + 1)) := by
        calc ∑ h ∈ C_T.erase 3, e_val h
            ≤ ∑ _h ∈ C_T.erase 3, (2 * (w_star - a_x.length + 1)) :=
              Finset.sum_le_sum (fun h hh => he_ub h (hCT_sub (Finset.mem_of_mem_erase hh)))
          _ = (C_T.erase 3).card * (2 * (w_star - a_x.length + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      have h2sum : 2 * ∑ h ∈ C_T, e_val h ≤ e_val 3 + (∑ h ∈ Finset.Icc 3 D, e_val h) +
          ∑ h ∈ C_T.erase 3, e_val h := by
        by_cases h3 : 3 ∈ C_T
        · have hsp := Finset.add_sum_erase C_T e_val h3; linarith only [hsp, hCT_le]
        · have heq : C_T.erase 3 = C_T := Finset.erase_eq_of_notMem h3
          rw [heq]; linarith only [hCT_le]
      have h2tot : 2 * (A + ∑ h ∈ C_T, e_val h) ≤
          2 * (w_star + B + (C_T.erase 3).card * (w_star - a_x.length + 1)) + 1 := by
        have hmul : (C_T.erase 3).card * (2 * (w_star - a_x.length + 1)) =
            2 * ((C_T.erase 3).card * (w_star - a_x.length + 1)) := by ring
        linarith only [hmain, h2sum, herase_ub, hmul]
      omega
    have herase_le : (C_T.erase 3).card ≤ C_T.card := Finset.card_le_card (Finset.erase_subset 3 C_T)
    have hmul_le : (C_T.erase 3).card * (w_star - a_x.length + 1) ≤ C_T.card * (w_star - a_x.length + 1) :=
      Nat.mul_le_mul_right _ herase_le
    by_cases hcase1 : a_x.length - 1 ≤ matchingNum H_2
    · -- **Case 1**: `a_x.length - 1 ≤ matchingNum H_2`!
      obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 (a_x.length - 1)
      have hmin_eq : min (a_x.length - 1) (matchingNum H_2) = a_x.length - 1 := Nat.min_eq_left hcase1
      rw [hmin_eq] at hRH_bd
      have hRH_le_G : R_H ≤ G := fun _ _ h => (hRH_le h).1.1.1
      have hcB_ex : starForestL b_x ⊑ G \ R_H := by
        rcases hArr_F _ hmem R_H hRH_le_G with hred | hblue
        · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha (by change matchingNum R_H < a_x.length; omega))
        · exact hblue
      obtain ⟨cB⟩ := hcB_ex
      have hbb := blue_bx_zero_b_matching_bound hD hUs_deg hb hb_leD cB
      have he3_eq : e_val 3 = countGe b_x 3 - r - U.card := by
        dsimp only [e_val]; rw [if_pos (by omega : 3 ≤ D - 1)]
      have hbb' : 2 * (b_x.length - r - U.card) + e_val 3 + ∑ h ∈ Finset.Icc 3 D, e_val h ≤
          2 * w_star + 1 + 2 * matchingNum (H_2 \ R_H) := by
        rw [he3_eq, ← hK_card]; exact hbb
      have hh := hhalve (b_x.length - r - U.card) (matchingNum (H_2 \ R_H)) hbb'
      have hW1_split : layerW F 1 ≤ r + U.card + (a_x.length - 1) + (b_x.length - r - U.card) := by omega
      have hΔ_eq : Δ = w_star + r := rfl
      linarith only [hW1_split, hh, hRH_bd, hmul_le, hΔ_eq]
    · -- **Case A**: `matchingNum H_2 < a_x.length - 1 ≤ r + U.card + matchingNum H_2`!
      push Not at hcase1
      set k_S := (a_x.length - 1) - matchingNum H_2
      -- Split `k_S` between `X` (`S_X ⊆ X`) and `U` (`S_U ⊆ U`) so `|S_X| + |S_U| = k_S`!
      have hkS_le : k_S ≤ X.card + U.card := by omega
      have hSX_le : min k_S X.card ≤ X.card := Nat.min_le_right ..
      have hSU_le : k_S - min k_S X.card ≤ U.card := by omega
      obtain ⟨S_X, hSX_sub, hSX_card⟩ := Finset.exists_subset_card_eq hSX_le
      obtain ⟨S_U, hSU_sub, hSU_card⟩ := Finset.exists_subset_card_eq hSU_le
      set S_tot := S_X ∪ S_U
      have hStot_card : S_tot.card ≤ k_S := by
        have h1 : S_tot.card ≤ S_X.card + S_U.card := Finset.card_union_le S_X S_U
        omega
      let R_S : SimpleGraph (Fin N) :=
        { Adj := fun x y => H_2.Adj x y ∨ (G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot))
          symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
          loopless := ⟨fun x h => h.elim (H_2.loopless.irrefl x) (fun h1 => G.loopless.irrefl x h1.1)⟩ }
      have hRS_le_G : R_S ≤ G := fun _ _ h => h.elim (fun h1 => h1.1.1.1) (fun h1 => h1.1)
      have hRS_nu : matchingNum R_S < a_x.length := by
        obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_S
        let M_H : SimpleGraph (Fin N) := deleteVertsEdges M S_tot
        have hMH_le : M_H ≤ H_2 := fun x y ⟨hM, hx, hy⟩ => by
          rcases hMle hM with h1 | ⟨_, hx' | hy'⟩
          · exact h1
          · exact absurd hx' hx
          · exact absurd hy' hy
        have hMH_deg : ∀ v, M_H.degree v ≤ 1 := fun v =>
          le_trans (degree_le_of_le (v := v) (deleteVertsEdges_le M S_tot)) (hMdeg v)
        have hMH_nu : M_H.edgeSet.ncard ≤ matchingNum H_2 :=
          le_matchingNum_of_hasMatchingOfSize ⟨M_H, hMH_le, fun v => by convert hMH_deg v, rfl⟩
        have hdiff_le : (M.edgeFinset \ M_H.edgeFinset).card ≤ S_tot.card := by
          let E_hit := M.edgeFinset \ M_H.edgeFinset
          have hex : ∀ e ∈ E_hit, ∃ v ∈ S_tot, v ∈ e := fun e he => by
            rcases Finset.mem_sdiff.mp he with ⟨heM, heMH⟩
            induction e using Sym2.ind with | _ a b =>
            have hab := mem_edgeFinset.mp heM
            by_contra hno; push Not at hno
            exact heMH (mem_edgeFinset.mpr ⟨hab, fun ha => hno a ha (Sym2.mem_mk_left ..),
              fun hb => hno b hb (Sym2.mem_mk_right ..)⟩)
          choose f hfS hfe using hex
          by_cases hEne : E_hit.Nonempty
          · obtain ⟨e0, he0⟩ := hEne
            refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ E_hit then f e h else f e0 he0)
              (fun e he => by
                have he' := Finset.mem_coe.mp he; dsimp only; rw [dif_pos he']
                exact Finset.mem_coe.mpr (hfS e he')) ?_
            intro e₁ he₁ e₂ he₂ hEq
            have he₁' := Finset.mem_coe.mp he₁; have he₂' := Finset.mem_coe.mp he₂
            dsimp only at hEq; rw [dif_pos he₁', dif_pos he₂'] at hEq
            set v := f e₁ he₁'
            have hv1 : v ∈ e₁ := hfe e₁ he₁'
            have hv2 : v ∈ e₂ := hEq ▸ hfe e₂ he₂'
            obtain ⟨w₁, he1⟩ := Sym2.mem_iff_exists.mp hv1
            obtain ⟨w₂, he2⟩ := Sym2.mem_iff_exists.mp hv2
            have hM1 := M.mem_edgeFinset.mp (Finset.mem_sdiff.mp he₁').1
            have hM2 := M.mem_edgeFinset.mp (Finset.mem_sdiff.mp he₂').1
            rw [he1] at hM1; rw [he2] at hM2
            have hw12 : w₁ = w₂ := Finset.card_le_one.mp (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v)
              w₁ ((mem_neighborFinset ..).mpr hM1) w₂ ((mem_neighborFinset ..).mpr hM2)
            rw [he1, he2, hw12]
          · rw [Finset.not_nonempty_iff_eq_empty] at hEne; change E_hit.card ≤ _; rw [hEne]; simp
        have hsubM : M_H.edgeFinset ⊆ M.edgeFinset := fun e he => by
          induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
        have hcard := Finset.card_sdiff_add_card_eq_card hsubM
        have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
        have hMHeq : M_H.edgeFinset.card = M_H.edgeSet.ncard := by rw [← M_H.coe_edgeFinset, Set.ncard_coe_finset]
        omega
      have hcB_ex : starForestL b_x ⊑ G \ R_S := by
        rcases hArr_F _ hmem R_S hRS_le_G with hred | hblue
        · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hRS_nu)
        · exact hblue
      obtain ⟨cB⟩ := hcB_ex
      -- Every edge of the blue copy avoids `S_tot`, so we can remove `S_X` and `S_U` from the deleted sets.
      set G' := G \ R_S
      set X' := X \ S_X
      let Us' : ℕ → Finset (Fin N) := fun h => Us h \ S_U
      have hG'_notS : ∀ x y, G'.Adj x y → x ∉ S_tot ∧ y ∉ S_tot := fun x y ⟨hGxy, hnotR⟩ =>
        ⟨fun hx => hnotR (Or.inr ⟨hGxy, Or.inl hx⟩), fun hy => hnotR (Or.inr ⟨hGxy, Or.inr hy⟩)⟩
      have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
          (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X')
            (if h ≤ D - 1 then Us' h else ∅)).degree w ≤ h - 1 := by
        intro h hh w
        refine le_trans (degree_le_of_le (v := w) ?_) (hUs_deg h hh w)
        intro x y hxy
        have hG'xy : G'.Adj x y := hxy.1.1.1
        have hnotS := hG'_notS x y hG'xy
        have hxX : x ∉ X := fun hx => by
          by_cases hxS : x ∈ S_X
          · exact hnotS.1 (Finset.mem_union_left _ hxS)
          · exact hxy.1.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        have hyX : y ∉ X := fun hy => by
          by_cases hyS : y ∈ S_X
          · exact hnotS.2 (Finset.mem_union_left _ hyS)
          · exact hxy.1.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
        have hdelK : (delIntEdges G K_star).Adj x y :=
          ⟨hG'xy.1, fun hint => hxy.1.1.2 ⟨hint.1, hint.2.1, hG'xy⟩⟩
        refine ⟨⟨hdelK, hxX, hyX⟩, ?_, ?_⟩
        · by_cases hD1 : h ≤ D - 1
          · rw [if_pos hD1] at hxy ⊢; intro hxU
            by_cases hxS : x ∈ S_U
            · exact hnotS.1 (Finset.mem_union_right _ hxS)
            · exact hxy.2.1 (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩)
          · rw [if_neg hD1]; simp
        · by_cases hD1 : h ≤ D - 1
          · rw [if_pos hD1] at hxy ⊢; intro hyU
            by_cases hyS : y ∈ S_U
            · exact hnotS.2 (Finset.mem_union_right _ hyS)
            · exact hxy.2.2 (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩)
          · rw [if_neg hD1]; simp
      have hG'_sdiff : G' \ ⊥ = G' := by ext x y; simp
      have hcB' : (starForestL b_x).Copy (G' \ ⊥) := by rw [hG'_sdiff]; exact cB
      have hH2'_bot : deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ ⊥ = ⊥ := by
        ext x y; simp only [sdiff_adj, bot_adj, not_false_eq_true, and_true, iff_false]
        intro hxy
        have hG'xy : G'.Adj x y := hxy.1.1.1
        have hnotS := hG'_notS x y hG'xy
        have hxX : x ∉ X := fun hx => by
          by_cases hxS : x ∈ S_X; exact hnotS.1 (Finset.mem_union_left _ hxS)
          exact hxy.1.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        have hyX : y ∉ X := fun hy => by
          by_cases hyS : y ∈ S_X; exact hnotS.2 (Finset.mem_union_left _ hyS)
          exact hxy.1.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
        have hxU : x ∉ U := fun hx => by
          by_cases hxS : x ∈ S_U; exact hnotS.1 (Finset.mem_union_right _ hxS)
          exact hxy.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        have hyU : y ∉ U := fun hy => by
          by_cases hyS : y ∈ S_U; exact hnotS.2 (Finset.mem_union_right _ hyS)
          exact hxy.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
        have hH2xy : H_2.Adj x y :=
          ⟨⟨⟨hG'xy.1, fun hint => hxy.1.1.2 ⟨hint.1, hint.2.1, hG'xy⟩⟩, hxX, hyX⟩, hxU, hyU⟩
        exact hG'xy.2 (Or.inl hH2xy)
      have hnu_bot : matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ ⊥) = 0 := by
        rw [hH2'_bot]
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        simp at this; omega
      have hbb := blue_bx_zero_b_matching_bound hD hUs'_deg hb hb_leD hcB'
      rw [hnu_bot, mul_zero, add_zero, hK_card] at hbb
      have hX'_card : X'.card = r - S_X.card := Finset.card_sdiff_of_subset hSX_sub
      have hU'_card : (Us' 3).card = U.card - S_U.card := Finset.card_sdiff_of_subset hSU_sub
      have hXU_card : X'.card + (Us' 3).card = r + U.card - k_S := by omega
      have hW1_splitA : layerW F 1 ≤ r + U.card + matchingNum H_2 + (b_x.length - X'.card - (Us' 3).card) := by omega
      have he_le : ∀ h ∈ Finset.Icc 3 D, e_val h ≤ countGe b_x h - X'.card - (if h ≤ D - 1 then (Us' h).card else 0) := by
        intro h _
        dsimp only [e_val]
        have hXle : X'.card ≤ r := Finset.card_le_card Finset.sdiff_subset
        split_ifs
        · have hUle : (Us' h).card ≤ (Us h).card := Finset.card_le_card Finset.sdiff_subset; omega
        · omega
      have he3_le : e_val 3 ≤ countGe b_x 3 - X'.card - (Us' 3).card := by
        have h := he_le 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        rwa [if_pos (by omega : 3 ≤ D - 1)] at h
      have hsum_le := Finset.sum_le_sum he_le
      have hbb' : 2 * (b_x.length - X'.card - (Us' 3).card) + e_val 3 + ∑ h ∈ Finset.Icc 3 D, e_val h ≤
          2 * w_star + 1 + 2 * 0 := by linarith only [hbb, he3_le, hsum_le]
      have hh := hhalve (b_x.length - X'.card - (Us' 3).card) 0 hbb'
      have hnt := matchingNum_add_tauK_one_le_edges H_2
      have hΔ_eq : Δ = w_star + r := rfl
      linarith only [hW1_splitA, hh, hnt, hmul_le, hΔ_eq]
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h + ∑ h ∈ C_T, layerW F h := by
    have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hCT_sub
    omega
  have hsum_out : ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤
      (Finset.Icc 3 D \ C_T).card * Δ +
      ∑ h ∈ Finset.Icc 3 D \ C_T, (if h ≤ D - 1 then (Us h).card else 0) := by
    calc ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h
        ≤ ∑ h ∈ Finset.Icc 3 D \ C_T, (Δ + (if h ≤ D - 1 then (Us h).card else 0)) :=
          Finset.sum_le_sum hWh_out
      _ = (Finset.Icc 3 D \ C_T).card * Δ +
          ∑ h ∈ Finset.Icc 3 D \ C_T, (if h ≤ D - 1 then (Us h).card else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_in : ∑ h ∈ C_T, layerW F h + C_T.card * (w_star - a_x.length + 1) ≤
      C_T.card * Δ + (∑ h ∈ C_T, (if h ≤ D - 1 then (Us h).card else 0)) + ∑ h ∈ C_T, e_val h := by
    have hpt : ∀ h ∈ C_T, layerW F h + (w_star - a_x.length + 1) ≤
        Δ + (if h ≤ D - 1 then (Us h).card else 0) + e_val h := fun h hh => by
      have h1 := hWh_in h hh
      dsimp only [e_val]
      omega
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    exact hs
  have hUs_tot : (∑ h ∈ Finset.Icc 3 D \ C_T, (if h ≤ D - 1 then (Us h).card else 0)) +
      (∑ h ∈ C_T, (if h ≤ D - 1 then (Us h).card else 0)) =
      ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    rw [Finset.sum_sdiff (f := fun h => if h ≤ D - 1 then (Us h).card else 0) hCT_sub]
    rw [show Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega)]
    rw [if_neg (by omega : ¬ (D ≤ D - 1)), zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hcard_tot : (Finset.Icc 3 D \ C_T).card + C_T.card = D - 2 := by
    have := Finset.card_sdiff_add_card_eq_card hCT_sub; rw [Nat.card_Icc] at this; omega
  have hDΔ : D * Δ = 2 * Δ + (Finset.Icc 3 D \ C_T).card * Δ + C_T.card * Δ := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  have hW2' : layerW F 2 ≤ Δ + U.card + tauK H_2 1 := hW2
  have hUs_e' : 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard ≤ H.edgeSet.ncard := hUs_e
  have hG_lb' : D * Δ + (D - bdryDef G D K_star) / 2 + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb
  linarith only [hLF_eq, hsum_1D, hsum_out, hsum_in, hUs_tot, hDΔ,
    hW2', hclose, hUs_e', hG_lb', hWtop]

/-- If `starForestL a` embeds into `inducedOn G V_sub`, then `excessSum a + 2 * a.length ≤ V_sub.card`. -/
lemma starForest_copy_inducedOn_card_lb {N : ℕ} {G : SimpleGraph (Fin N)}
    {V_sub : Finset (Fin N)} {a : List ℕ} (ha : IsValidSeq a)
    (c : (starForestL a).Copy (inducedOn G V_sub)) :
    excessSum a + 2 * a.length ≤ V_sub.card := by
  have hmaps : ∀ u : Σ i : Fin a.length, Fin (a[i] + 1), c.toEmbedding u ∈ V_sub := by
    intro u
    rcases u with ⟨i, j⟩
    by_cases hj : j.val = 0
    · have h0_eq : j = 0 := Fin.ext hj
      subst h0_eq
      have hpos : 0 < a[i] := by have := ha.2.1 a[i] (List.getElem_mem i.isLt); omega
      have hadj := starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, hpos⟩
      exact (c.toHom.map_rel hadj).1
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      have hj_eq : j = (⟨j.val - 1, by omega⟩ : Fin a[i]).succ := Fin.ext (by simp; omega)
      rw [hj_eq]
      have hadj := starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨j.val - 1, by omega⟩
      exact (c.toHom.map_rel hadj).2.1
  have hcard_le : Fintype.card (Σ i : Fin a.length, Fin (a[i] + 1)) ≤ V_sub.card := by
    have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Σ i : Fin a.length, Fin (a[i] + 1))))
      (fun u => c.toEmbedding u)
      (fun u _ => Finset.mem_coe.mpr (hmaps u))
      (fun _ _ _ _ h => c.toEmbedding.injective h)
    simpa using h1
  have hcard_eq : Fintype.card (Σ i : Fin a.length, Fin (a[i] + 1)) = excessSum a + 2 * a.length := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum : ∑ i : Fin a.length, (a[i] + 1) = (∑ i : Fin a.length, (a[i] - 1)) + 2 * a.length := by
      have hpt : ∀ i : Fin a.length, a[i] + 1 = (a[i] - 1) + 2 := fun i => by
        have := ha.2.1 a[i] (List.getElem_mem i.isLt); omega
      calc ∑ i : Fin a.length, (a[i] + 1)
          = ∑ i : Fin a.length, ((a[i] - 1) + 2) := Finset.sum_congr rfl (fun i _ => hpt i)
        _ = (∑ i : Fin a.length, (a[i] - 1)) + ∑ _i : Fin a.length, 2 := Finset.sum_add_distrib
        _ = (∑ i : Fin a.length, (a[i] - 1)) + 2 * a.length := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hsum]
    have hex : excessSum a = ∑ i : Fin a.length, (a[i] - 1) := by
      unfold excessSum; rw [← List.sum_ofFn (f := fun i : Fin a.length => a[i] - 1)]
    rw [hex]
  omega

set_option maxHeartbeats 600000 in
/-- **Branch 1 (`1 ∈ T`, i.e., `r < s ≤ w*` and `r < t ≤ w*`, `D ≥ 4`, `C_hit ≠ ∅`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` whenever `a.length ≤ w*` and `r < b.length ≤ w*`
and `hChit` holds. -/
theorem gap3_leaf2_1_in_T {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    {a b : List ℕ} (hmem : (a, b) ∈ F)
    (haD : a[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = D)
    (hArr_F : ArrowsFam G F)
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hs_le : a.length ≤ K_star.card / 2)
    (ht_pos : X.card < b.length)
    (ht_le : b.length ≤ K_star.card / 2)
    (hW1 : layerW F 1 ≤ a.length + b.length - 1)
    (hW2 : layerW F 2 ≤ max (countGe a 2 + b.length - 1) a.length)
    (hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a h + b.length - 1) (countGe a (h - 1))) (a.length - 1))
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a h + b.length - 1) (countGe a (h - 1)) < layerW F h) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have ha : IsValidSeq a := (hF_val _ hmem).1
  have hb : IsValidSeq b := (hF_val _ hmem).2
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set t' := b.length - r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hArr : Arrows G (starForestL a) (starForestL b) := hArr_F (a, b) hmem
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have ht'_pos : 1 ≤ t' := by omega
  have ht'_le : t' ≤ w_star := by omega
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb' : D * Δ + layerW F (D + 1) + H.edgeSet.ncard ≤ G.edgeSet.ncard := by omega
  -- `excessSum a ≥ D - 1` since `a[0] = D`!
  have hex_ge_D : D - 1 ≤ excessSum a := by
    have h0 : a[0]'(isValidSeq_length_pos ha) - 1 ≤ ∑ i : Fin a.length, (a[i] - 1) :=
      Finset.single_le_sum (f := fun i : Fin a.length => a[i] - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ⟨0, isValidSeq_length_pos ha⟩)
    have hex : excessSum a = ∑ i : Fin a.length, (a[i] - 1) := by
      unfold excessSum; rw [← List.sum_ofFn (f := fun i : Fin a.length => a[i] - 1)]
    have hD0 : D - 1 = a[0]'(isValidSeq_length_pos ha) - 1 := congrArg (· - 1) haD.symm
    rw [hex, hD0]; exact h0
  -- `h0 ∈ Icc 3 D` witnesses `c_a(h0) + b.length - 1 < a.length - 1` and `W_{h0} ≤ a.length - 1`!
  obtain ⟨h0, hh0I, hh0_gt⟩ := hChit
  have hh0_lt : countGe a h0 + b.length - 1 < a.length - 1 := by
    have := hWh_ub h0 hh0I; omega
  have hWh0_le : layerW F h0 ≤ a.length - 1 := by
    have := hWh_ub h0 hh0I; omega
  have hs_ge2 : 2 ≤ a.length := by omega
  have hW1' : layerW F 1 ≤ a.length + (b.length - 1) := by omega
  -- Partition `Icc 3 D` into `A_sub := {h | a.length ≤ c_a(h) + b.length - 1}` and its complement `B_sub` (note `h0 ∈ B_sub`)!
  set A_sub := (Finset.Icc 3 D).filter (fun h => a.length ≤ countGe a h + b.length - 1)
  set B_sub := (Finset.Icc 3 D) \ A_sub
  have hh0_B : h0 ∈ B_sub := Finset.mem_sdiff.mpr ⟨hh0I, fun hA => by have := (Finset.mem_filter.mp hA).2; omega⟩
  have hB_pos : 1 ≤ B_sub.card := Finset.card_pos.mpr ⟨h0, hh0_B⟩
  have hA_sub : A_sub ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hcard_AB : A_sub.card + B_sub.card = D - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
    change B_sub.card + A_sub.card = (Finset.Icc 3 D).card at h1
    rw [Nat.card_Icc] at h1; omega
  have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      layerW F 1 + layerW F 2 + ∑ h ∈ A_sub, layerW F h + ∑ h ∈ B_sub, layerW F h := by
    have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hA_sub
    change (∑ h ∈ B_sub, layerW F h) + ∑ h ∈ A_sub, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h at h2
    linarith only [h1, h2]
  have hsum_A : ∑ h ∈ A_sub, layerW F h ≤ (∑ h ∈ A_sub, countGe a h) + A_sub.card * (b.length - 1) := by
    calc ∑ h ∈ A_sub, layerW F h
        ≤ ∑ h ∈ A_sub, (countGe a h + (b.length - 1)) := by
          refine Finset.sum_le_sum (fun h hA => ?_)
          have hI := (Finset.mem_filter.mp hA).1
          have hge := (Finset.mem_filter.mp hA).2
          have hub := hWh_ub h hI
          have hca_le : countGe a (h - 1) ≤ a.length := List.length_filter_le ..
          omega
      _ = (∑ h ∈ A_sub, countGe a h) + A_sub.card * (b.length - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_B : ∑ h ∈ B_sub, layerW F h + 1 ≤ B_sub.card * a.length := by
    have hpt : ∀ h ∈ B_sub, layerW F h ≤ a.length := fun h hB => by
      have hI := (Finset.mem_sdiff.mp hB).1
      have hnotA := (Finset.mem_sdiff.mp hB).2
      have hub := hWh_ub h hI
      have hca_le : countGe a (h - 1) ≤ a.length := List.length_filter_le ..
      have hlt : countGe a h + b.length - 1 < a.length := by
        by_contra hge; exact hnotA (Finset.mem_filter.mpr ⟨hI, by omega⟩)
      omega
    have hs1 : ∑ h ∈ B_sub.erase h0, layerW F h ≤ (B_sub.erase h0).card * a.length := by
      calc ∑ h ∈ B_sub.erase h0, layerW F h
          ≤ ∑ _h ∈ B_sub.erase h0, a.length := Finset.sum_le_sum (fun h hh => hpt h (Finset.mem_of_mem_erase hh))
        _ = (B_sub.erase h0).card * a.length := by rw [Finset.sum_const, smul_eq_mul]
    have hsp := Finset.add_sum_erase B_sub (fun h => layerW F h) hh0_B
    have hce := Finset.card_erase_of_mem hh0_B
    have hmul : (B_sub.card - 1) * a.length + a.length = B_sub.card * a.length := by
      have : (B_sub.card - 1) + 1 = B_sub.card := Nat.sub_add_cancel hB_pos
      rw [← Nat.add_one_mul, this]
    have hsub : (a.length - 1) + 1 = a.length := by omega
    rw [hce] at hs1
    linarith only [hsp, hs1, hWh0_le, hmul, hsub]
  have hex_ge : countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤ excessSum a := by
    have hleD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
      have h0' : a[i] ≤ a[0]'(isValidSeq_length_pos ha) :=
        isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
      omega
    have htot := sum_countGe_eq_excessSum_add_len ha hleD
    have hc1 := ns_countGe_one_eq_length ha
    have hsplit : ∑ h ∈ Finset.Icc 1 D, countGe a h = countGe a 1 + countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hA_le := Finset.sum_le_sum_of_subset (f := fun h => countGe a h) hA_sub
    omega
  -- Helper: given `W_B` with `W_B.card ≤ t' - 1`, get red `a ⊑ K_star ∪ (H - W_B)`.
  have hred_of : ∀ (W_B : Finset (Fin N)), W_B.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y) ∧
        Nonempty ((starForestL a).Copy R) := by
    intro W_B hWc
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ X ∨ y ∈ X ∨ x ∈ W_B ∨ y ∈ W_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_contra hno; push Not at hno
        rcases hno with ⟨_, hxX, hyX, hxW, hyW, _⟩
        by_cases hKxy : x ∈ K_star ∧ y ∈ K_star
        · exact hnotR ⟨hGxy, Or.inl hKxy⟩
        · exact hnotR ⟨hGxy, Or.inr ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxW, hyW⟩⟩
      have hle := blue_starForest_le_starCover hb hB_cov cB
      simp only [Finset.sum_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hle
      omega
  -- Greedy peel `U_2` from `H` at `d_min = 2` up to `t' - 1` steps!
  obtain ⟨U_2, hU2_le, _, hU2_e, hU2_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
  set H_mid := deleteVertsEdges H U_2
  have hHmid_e : 2 * U_2.card + H_mid.edgeSet.ncard ≤ H.edgeSet.ncard := hU2_e
  -- Split on whether `c_a(2) + b.length - 1 < a.length` (so `A_sub = ∅` and `W_2 ≤ a.length`)!
  by_cases hW2_lt : countGe a 2 + b.length - 1 < a.length
  · have hA_emp : A_sub = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun h hA => by
      have hI := (Finset.mem_filter.mp hA).1; have hge := (Finset.mem_filter.mp hA).2
      have hanti := ns_countGe_antitone a (show 2 ≤ h by have := (Finset.mem_Icc.mp hI).1; omega)
      omega)
    have hB_card : B_sub.card = D - 2 := by rw [hA_emp, Finset.card_empty, zero_add] at hcard_AB; exact hcard_AB
    have hsum_A0 : ∑ h ∈ A_sub, layerW F h = 0 := by rw [hA_emp]; simp
    have hW2_s : layerW F 2 ≤ a.length := by omega
    have hsum_tot : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * a.length + (b.length - 1) := by
      have hmul : (D - 2) * a.length + 2 * a.length = D * a.length := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hB_card] at hsum_B
      linarith only [hsum_1D, hW1', hW2_s, hsum_A0, hsum_B, hmul]
    have hDr : r ≤ D * r := Nat.le_mul_of_pos_left r (by omega)
    rcases hU2_end with hU2_full | hU2_deg1
    · have hD_le : D * a.length ≤ D * w_star := Nat.mul_le_mul_left D hs_le
      have hDΔ : D * Δ = D * w_star + D * r := Nat.mul_add ..
      have hbr : b.length - 1 = r + (t' - 1) := by omega
      linarith only [hLF_eq, hG_lb', hsum_tot, hD_le, hDr, hDΔ, hbr, hU2_full, hHmid_e]
    · set k₁ := (t' - 1) - U_2.card
      by_cases hk₁_le : k₁ ≤ H_mid.edgeSet.ncard
      · have hD_le : D * a.length ≤ D * w_star := Nat.mul_le_mul_left D hs_le
        have hDΔ : D * Δ = D * w_star + D * r := Nat.mul_add ..
        have hbr : b.length - 1 = r + U_2.card + k₁ := by omega
        linarith only [hLF_eq, hG_lb', hsum_tot, hD_le, hDr, hDΔ, hbr, hk₁_le, hHmid_e]
      · push Not at hk₁_le
        set q := k₁ - H_mid.edgeSet.ncard
        have hq_le : q ≤ K_star.card := by omega
        obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hq_le
        let R_Q : SimpleGraph (Fin N) := inducedOn G (K_star \ Q)
        rcases hArr R_Q (fun _ _ h => h.2.2) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
        · have hc_lb := starForest_copy_inducedOn_card_lb ha cA
          have hcard_sdiff : (K_star \ Q).card = K_star.card - Q.card := Finset.card_sdiff_of_subset hQ_sub
          have h2s : 2 * a.length + k₁ ≤ 2 * w_star + H_mid.edgeSet.ncard := by
            rw [hcard_sdiff, hK_card, hQ_card] at hc_lb; omega
          have hD2 : (D - 2) * a.length ≤ (D - 2) * w_star := Nat.mul_le_mul_left (D - 2) hs_le
          have hDa : D * a.length = (D - 2) * a.length + 2 * a.length := by rw [← Nat.add_mul]; congr 1; omega
          have hDw : D * w_star = (D - 2) * w_star + 2 * w_star := by rw [← Nat.add_mul]; congr 1; omega
          have hDΔ : D * Δ = D * w_star + D * r := Nat.mul_add ..
          have hbr : b.length - 1 = r + U_2.card + k₁ := by omega
          linarith only [hLF_eq, hG_lb', hsum_tot, h2s, hD2, hDa, hDw, hDr, hDΔ, hbr, hHmid_e]
        · exfalso
          have hB_cov : ∀ x y, (G \ R_Q).Adj x y →
              (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
              x ∈ X ∨ y ∈ X ∨ x ∈ U_2 ∪ Q ∨ y ∈ U_2 ∪ Q ∨ H_mid.Adj x y := by
            intro x y ⟨hGxy, hnotR⟩
            by_contra hno; push Not at hno
            rcases hno with ⟨_, hxX, hyX, hxUQ, hyUQ, hnotM⟩
            have hKxy : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hxK, hyK⟩ =>
              hnotR ⟨Finset.mem_sdiff.mpr ⟨hxK, fun h => hxUQ (Finset.mem_union_right _ h)⟩,
                Finset.mem_sdiff.mpr ⟨hyK, fun h => hyUQ (Finset.mem_union_right _ h)⟩, hGxy⟩
            exact hnotM ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩,
              fun h => hxUQ (Finset.mem_union_left _ h), fun h => hyUQ (Finset.mem_union_left _ h)⟩
          have hle := blue_starForest_le_starCover hb hB_cov cB
          simp only [Finset.sum_empty] at hle
          have hcu := Finset.card_union_le U_2 Q; omega
  · -- Now `a.length ≤ countGe a 2 + b.length - 1`!
    push Not at hW2_lt
    have hW2_ca : layerW F 2 ≤ countGe a 2 + (b.length - 1) := by omega
    have hA_mul : (2 + A_sub.card) * (b.length - 1) = (2 + A_sub.card) * r + (2 + A_sub.card) * (t' - 1) := by
      have : b.length - 1 = r + (t' - 1) := by omega
      rw [this, Nat.mul_add]
    have h2A_b : (2 + A_sub.card) * (b.length - 1) = 2 * (b.length - 1) + A_sub.card * (b.length - 1) := Nat.add_mul ..
    have hA_t' : A_sub.card * (t' - 1) ≤ A_sub.card * w_star := Nat.mul_le_mul_left _ (by omega)
    have h2A_t' : (2 + A_sub.card) * (t' - 1) = 2 * (t' - 1) + A_sub.card * (t' - 1) := Nat.add_mul ..
    have hB_s : B_sub.card * a.length ≤ (B_sub.card - 1) * w_star + a.length := by
      have h1 : B_sub.card * a.length = (B_sub.card - 1) * a.length + a.length := by
        have : (B_sub.card - 1) + 1 = B_sub.card := Nat.sub_add_cancel hB_pos
        rw [← Nat.add_one_mul, this]
      have h2 : (B_sub.card - 1) * a.length ≤ (B_sub.card - 1) * w_star := Nat.mul_le_mul_left _ hs_le
      omega
    have hD_w : (2 + A_sub.card) * w_star + B_sub.card * w_star = D * w_star := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2A_w : (2 + A_sub.card) * w_star = 2 * w_star + A_sub.card * w_star := Nat.add_mul ..
    have hB_w : B_sub.card * w_star = (B_sub.card - 1) * w_star + w_star := by
      have : (B_sub.card - 1) + 1 = B_sub.card := Nat.sub_add_cancel hB_pos
      rw [← Nat.add_one_mul, this]
    have hD_r : (2 + A_sub.card) * r ≤ D * r := Nat.mul_le_mul_right r (by omega)
    have hDΔ : D * Δ = D * w_star + D * r := Nat.mul_add ..
    have hclose_2s : 2 * a.length + excessSum a + 2 * (t' - 1) ≤ 3 * w_star + 1 + H.edgeSet.ncard →
        targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
      linarith only [hLF_eq, hG_lb', hsum_1D, hW1', hW2_ca, hsum_A, hsum_B, hex_ge,
        hA_mul, h2A_b, hA_t', h2A_t', hB_s, hD_w, h2A_w, hB_w, hD_r, hDΔ, hcore]
    have hclose_1s : a.length + excessSum a + 2 * (t' - 1) ≤ 2 * w_star + H.edgeSet.ncard →
        targetLFam F ≤ G.edgeSet.ncard := fun hcore => hclose_2s (by omega)
    rcases hU2_end with hU2_full | hU2_deg1
    · obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of U_2 hU2_le
      have h1 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star) (H_R := H_mid)
        (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
      simp only [Finset.sum_empty, List.drop_zero] at h1
      have h1' : excessSum a + a.length ≤ 2 * w_star + H_mid.edgeSet.ncard := h1
      apply hclose_1s; linarith only [h1', hU2_full, hHmid_e]
    · set k₁ := (t' - 1) - U_2.card
      have hHmid_le_G : H_mid ≤ G := fun _ _ h => h.1.1.1
      by_cases hk₁_gt : H_mid.edgeSet.ncard < k₁
      · set q := k₁ - H_mid.edgeSet.ncard
        have hq_le : q ≤ K_star.card := by omega
        obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hq_le
        let R_Q : SimpleGraph (Fin N) := inducedOn G (K_star \ Q)
        rcases hArr R_Q (fun _ _ h => h.2.2) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
        · have hc_lb := starForest_copy_inducedOn_card_lb ha cA
          have hcard_sdiff : (K_star \ Q).card = K_star.card - Q.card := Finset.card_sdiff_of_subset hQ_sub
          rw [hcard_sdiff, hK_card, hQ_card] at hc_lb
          apply hclose_2s; omega
        · exfalso
          have hB_cov : ∀ x y, (G \ R_Q).Adj x y →
              (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
              x ∈ X ∨ y ∈ X ∨ x ∈ U_2 ∪ Q ∨ y ∈ U_2 ∪ Q ∨ H_mid.Adj x y := by
            intro x y ⟨hGxy, hnotR⟩
            by_contra hno; push Not at hno
            rcases hno with ⟨_, hxX, hyX, hxUQ, hyUQ, hnotM⟩
            have hKxy : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hxK, hyK⟩ =>
              hnotR ⟨Finset.mem_sdiff.mpr ⟨hxK, fun h => hxUQ (Finset.mem_union_right _ h)⟩,
                Finset.mem_sdiff.mpr ⟨hyK, fun h => hyUQ (Finset.mem_union_right _ h)⟩, hGxy⟩
            exact hnotM ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩,
              fun h => hxUQ (Finset.mem_union_left _ h), fun h => hyUQ (Finset.mem_union_left _ h)⟩
          have hle := blue_starForest_le_starCover hb hB_cov cB
          simp only [Finset.sum_empty] at hle
          have hcu := Finset.card_union_le U_2 Q; omega
      · push Not at hk₁_gt
        obtain ⟨U₁, hU₁_card, hHR_sum, hsmart⟩ := smart_u1_matching_bound_allKs hHmid_le_G hU2_deg1
          (Ks := [K_star]) (List.nodup_singleton K_star) (List.pairwise_singleton ..)
          (fun K hK' => by rw [List.mem_singleton.mp hK']; exact hnuK) hk₁_gt
        set H_R := deleteVertsEdges H_mid U₁
        have hVall : ([K_star] : List (Finset (Fin N))).toFinset.biUnion id = K_star := by simp
        rw [hVall] at hsmart
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsmart
        have hdel_union : deleteVertsEdges H (U_2 ∪ U₁) = H_R := by
          ext x y; simp only [H_R, H_mid, deleteVertsEdges, Finset.mem_union, not_or]; tauto
        have hUc : (U_2 ∪ U₁).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
        obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U_2 ∪ U₁) hUc
        have h2 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
          (H_R := deleteVertsEdges H (U_2 ∪ U₁))
          (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).2
          (fun v => by rw [hdel_union]; exact le_trans (degree_le_of_le (deleteVertsEdges_le H_mid U₁)) (hU2_deg1 v))
        simp only [Finset.sum_empty, List.drop_zero, hdel_union] at h2
        have hbdry_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
          unfold bdryEdgeCount; rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
          exact Finset.card_le_card (Finset.filter_subset ..)
        have h2' : excessSum a + 2 * a.length + bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
          rw [hK_card] at h2
          have h2b : bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by linarith only [hbdry_le]
          have hsub := Nat.sub_add_cancel h2b
          linarith only [h2, hsub]
        have hk1_eq : U_2.card + k₁ = t' - 1 := Nat.add_sub_of_le hU2_le
        have hHR_sum' : H_R.edgeSet.ncard + k₁ = H_mid.edgeSet.ncard := hHR_sum
        rcases hsmart with hmatch | hbdry_eq
        · have hmatch' : w_star + k₁ + H_R.edgeSet.ncard ≤ a.length + (b.length - 1) - 1 + bdryEdgeCount H_R K_star := by
            have hsub : w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star ≤ matchingNum G := hmatch
            have hbp : 1 ≤ b.length := isValidSeq_length_pos hb
            have hnu1 : a.length + b.length - 2 = a.length + (b.length - 1) - 1 := by
              have h1 := Nat.sub_add_cancel hbp
              have h2 : a.length + (b.length - 1) + 1 = a.length + b.length := by linarith only [h1]
              rw [← h2]; simp
            have hnu' : matchingNum G ≤ a.length + (b.length - 1) - 1 := by rw [← hnu1]; exact hnu
            have hle_tot : w_star + k₁ + H_R.edgeSet.ncard ≤
                (w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star) + bdryEdgeCount H_R K_star :=
              Nat.le_add_of_sub_le le_rfl
            linarith only [hsub, hnu', hle_tot]
          have hex_le : excessSum a + a.length + k₁ ≤ w_star + (b.length - 1) + H_R.edgeSet.ncard := by
            have h1m : a.length + (b.length - 1) - 1 + 1 = a.length + (b.length - 1) :=
              Nat.sub_add_cancel (by linarith only [hs_ge2])
            linarith only [h2', hmatch', h1m]
          have hb_le : b.length - 1 ≤ w_star := le_trans (Nat.sub_le b.length 1) ht_le
          apply hclose_1s
          linarith only [hex_le, hb_le, hk1_eq, hHR_sum', hHmid_e]
        · have hbdry_eq' : bdryEdgeCount H_R K_star = H_R.edgeSet.ncard := hbdry_eq
          rw [hbdry_eq'] at h2'
          have h2s_le : excessSum a + 2 * a.length ≤ 2 * w_star + 1 + H_R.edgeSet.ncard := by
            have htw : 2 * w_star + 1 + 2 * H_R.edgeSet.ncard = (2 * w_star + 1 + H_R.edgeSet.ncard) + H_R.edgeSet.ncard := by ring
            rw [htw] at h2'
            exact Nat.le_of_add_le_add_right h2'
          have ht1_le : t' - 1 ≤ w_star := le_trans (Nat.sub_le t' 1) ht'_le
          apply hclose_2s
          have he1 : 2 * (t' - 1) ≤ w_star + (U_2.card + k₁) := by
            rw [hk1_eq, two_mul]; exact Nat.add_le_add_right ht1_le (t' - 1)
          have he2 : H_R.edgeSet.ncard + k₁ + 2 * U_2.card ≤ H.edgeSet.ncard := by
            rw [hHR_sum', add_comm]; exact hHmid_e
          have he3 : (excessSum a + 2 * a.length) + 2 * (t' - 1) ≤ 3 * w_star + 1 + H.edgeSet.ncard := by
            calc (excessSum a + 2 * a.length) + 2 * (t' - 1)
                ≤ (2 * w_star + 1 + H_R.edgeSet.ncard) + (w_star + (U_2.card + k₁)) := Nat.add_le_add h2s_le he1
              _ ≤ 3 * w_star + 1 + (H_R.edgeSet.ncard + k₁ + 2 * U_2.card) := by
                  have hU : U_2.card ≤ 2 * U_2.card := Nat.le_mul_of_pos_left _ (by decide)
                  linarith only [hU]
              _ ≤ 3 * w_star + 1 + H.edgeSet.ncard := Nat.add_le_add_left he2 _
          rw [add_comm (2 * a.length)]; exact he3

set_option maxHeartbeats 400000 in
/-- **Star-Forest Excess + 2-Matching Bound (`red_Kstar_SR_RH_ET_bound`)**:
If `R ≤ G` is covered by `K_star`, edges touching `S_R`, and a subgraph `R_H ≤ H_2` (`Δ(R_H) ≤ 2`),
and `cA : (starForestL a).Copy R`, then for any `T ⊆ Finset.Icc 3 (D - 1)`:
letting `E_T := ∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card)`,
if `1 ≤ E_T`, then
`2 * a.length + E_T + 2 ≤ 2 * (K_star.card / 2) + 2 * S_R.card + 2 * matchingNum R_H`! -/
theorem red_Kstar_SR_RH_ET_bound {N D : ℕ} (_hD : 4 ≤ D) {G R R_H : SimpleGraph (Fin N)}
    {K_star X S_R : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    (hRG : R ≤ G)
    (hRH_deg2 : ∀ v : Fin N, R_H.degree v ≤ 2)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∨ y ∈ S_R ∨ R_H.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (cA : (starForestL a).Copy R)
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Icc 3 (D - 1))
    (hET_pos : 1 ≤ ∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card)) :
    2 * a.length + (∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card)) + 2 ≤
      2 * (K_star.card / 2) + 2 * S_R.card + 2 * matchingNum R_H := by
  set w_star := K_star.card / 2
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  let t_set : Fin a.length → Finset ℕ := fun i =>
    T.filter (fun h => h ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h))
  let t_i : Fin a.length → ℕ := fun i => (t_set i).card
  let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
  let s_i : Fin a.length → ℕ := fun i => (starV i ∩ S_R).card
  -- For each `i`, define `rh_leaves i := {l : Fin a[i] | R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩)}`.
  let rh_leaves : (i : Fin a.length) → Finset (Fin a[i]) := fun i =>
    (Finset.univ : Finset (Fin a[i])).filter (fun l => R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
  have hrh_le2 : ∀ i : Fin a.length, (rh_leaves i).card ≤ 2 := fun i => by
    have hsub : (rh_leaves i).image (fun l : Fin a[i] => cA ⟨i, l.succ⟩) ⊆ R_H.neighborFinset (cA ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
    have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, R_H.card_neighborFinset_eq_degree] at hc
    exact le_trans hc (hRH_deg2 _)
  -- Partition `Fin a.length` into `I_H` (stars with `s_i = 0` and `k_i = 0`, all edges in `R_H`) and `I_KS` (rest).
  let I_H := (Finset.univ : Finset (Fin a.length)).filter (fun i => s_i i = 0 ∧ k_i i = 0)
  let b_i : Fin a.length → ℕ := fun i => if i ∈ I_H then 2 else if s_i i = 0 then (rh_leaves i).card else 0
  -- Step 1: Per-star inequality `2 + t_i i + (if 1 ≤ t_i i then 1 else 0) ≤ k_i i + 2 * s_i i + b_i i`!
  have hstar_bd : ∀ i : Fin a.length,
      2 + t_i i + (if 1 ≤ t_i i then 1 else 0) ≤ k_i i + 2 * s_i i + b_i i := by
    intro i
    have hai_pos : 1 ≤ a[i] := isValidSeq_pos ha i
    by_cases hti : 1 ≤ t_i i
    · rw [if_pos hti]
      have hne : (t_set i).Nonempty := Finset.card_pos.mp hti
      set h₁ := (t_set i).min' hne
      have hh₁_mem : h₁ ∈ t_set i := Finset.min'_mem _ hne
      have hh₁T : h₁ ∈ T := (Finset.mem_filter.mp hh₁_mem).1
      have hh₁I : h₁ ∈ Finset.Icc 3 (D - 1) := hT_sub hh₁T
      have hh₁_le : h₁ ≤ a[i] := (Finset.mem_filter.mp hh₁_mem).2.1
      have hdisj_h₁ : Disjoint (starV i) (X ∪ Us h₁) := (Finset.mem_filter.mp hh₁_mem).2.2
      have hti_le : t_i i ≤ a[i] - h₁ + 1 := by
        have hsub : t_set i ⊆ Finset.Icc h₁ a[i] := fun h hh =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ h hh, (Finset.mem_filter.mp hh).2.1⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
        change t_i i ≤ a[i] + 1 - h₁ at hc; omega
      have hh1_3 : 3 ≤ h₁ := (Finset.mem_Icc.mp hh₁I).1
      -- Center `cA ⟨i, 0⟩` MUST be in `K_star`!
      set H_h1 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h₁)
      have hnot_XU : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ X ∧ cA ⟨i, k⟩ ∉ Us h₁ := fun k => by
        have hm := Finset.disjoint_left.mp hdisj_h₁ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        exact not_or.mp (by simpa [Finset.mem_union] using hm)
      have hc0K : cA ⟨i, 0⟩ ∈ K_star := by
        by_contra hnotK
        have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => cA ⟨i, l.succ⟩) ⊆
            H_h1.neighborFinset (cA ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr
            ⟨⟨⟨hRG hRadj, fun hint => hnotK hint.1⟩, (hnot_XU 0).1, (hnot_XU l.succ).1⟩,
             (hnot_XU 0).2, (hnot_XU l.succ).2⟩
        have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            H_h1.card_neighborFinset_eq_degree] at hc
        have hdeg : H_h1.degree (cA ⟨i, 0⟩) ≤ h₁ - 1 := hUs_deg h₁ hh₁I (cA ⟨i, 0⟩)
        omega
      have hki_pos : 1 ≤ k_i i := Finset.card_pos.mpr ⟨cA ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩⟩
      by_cases hsi0 : s_i i = 0
      · -- `s_i i = 0`, `k_i i ≥ 1` → `i ∉ I_H`, `b_i i = (rh_leaves i).card`, every leaf ∉ K_star is in `rh_leaves i`!
        have hnotIH : i ∉ I_H := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
        have hbi_eq : b_i i = (rh_leaves i).card := by dsimp only [b_i]; rw [if_neg hnotIH, if_pos hsi0]
        have hnotSR : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S_R := fun k hk => by
          have hpos : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        have hleaves_cov : a[i] ≤ (k_i i - 1) + (rh_leaves i).card := by
          let L_K := (Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ K_star)
          have hsub_u : (Finset.univ : Finset (Fin a[i])) ⊆ L_K ∪ rh_leaves i := by
            intro l _
            by_cases hlK : cA ⟨i, l.succ⟩ ∈ K_star
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlK⟩)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
              rcases hR_cov _ _ hRadj with ⟨_, h2⟩ | h0 | hl | hRH
              · exact absurd h2 hlK
              · exact absurd h0 (hnotSR 0)
              · exact absurd hl (hnotSR l.succ)
              · exact hRH
          have hLK_le : L_K.card + 1 ≤ k_i i := by
            have hsubK : insert (cA ⟨i, 0⟩) (L_K.image (fun l : Fin a[i] => cA ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
              · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
                exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
            have hnot0 : cA ⟨i, 0⟩ ∉ L_K.image (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsubK
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
            exact hc
          have hcu := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le ..)
          rw [Finset.card_univ, Fintype.card_fin] at hcu; omega
        omega
      · -- `1 ≤ s_i i`: every leaf ∉ K_star is in `H_h1.neighborFinset (cA ⟨i, 0⟩)`, so `≤ h₁ - 1` such leaves!
        have hleaves_cov : a[i] ≤ (k_i i - 1) + (h₁ - 1) := by
          let L_K := (Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ K_star)
          let L_out := (Finset.univ : Finset (Fin a[i])) \ L_K
          have hLK_le : L_K.card + 1 ≤ k_i i := by
            have hsubK : insert (cA ⟨i, 0⟩) (L_K.image (fun l : Fin a[i] => cA ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
              · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
                exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
            have hnot0 : cA ⟨i, 0⟩ ∉ L_K.image (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsubK
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
            exact hc
          have hLout_le : L_out.card ≤ h₁ - 1 := by
            have hsubN : L_out.image (fun l : Fin a[i] => cA ⟨i, l.succ⟩) ⊆ H_h1.neighborFinset (cA ⟨i, 0⟩) := by
              intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
              have hlnotK : cA ⟨i, l.succ⟩ ∉ K_star := fun hK' =>
                (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)
              have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
              exact (mem_neighborFinset ..).mpr
                ⟨⟨⟨hRG hRadj, fun hint => hlnotK hint.2.1⟩, (hnot_XU 0).1, (hnot_XU l.succ).1⟩,
                 (hnot_XU 0).2, (hnot_XU l.succ).2⟩
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsubN
            rw [Finset.card_image_of_injective _ hinj, H_h1.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (hUs_deg h₁ hh₁I _)
          have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_K)
          rw [Finset.card_univ, Fintype.card_fin] at hpart
          change L_out.card + L_K.card = a[i] at hpart; omega
        omega
    · -- `t_i i = 0`: need `2 ≤ k_i i + 2 * s_i i + b_i i`!
      rw [if_neg hti]
      have hti0 : t_i i = 0 := by omega
      by_cases hsi0 : s_i i = 0
      · by_cases hki0 : k_i i = 0
        · have hiIH : i ∈ I_H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi0, hki0⟩
          have hbi_eq : b_i i = 2 := by dsimp only [b_i]; rw [if_pos hiIH]
          omega
        · have hnotIH : i ∉ I_H := fun h => hki0 (Finset.mem_filter.mp h).2.2
          have hbi_eq : b_i i = (rh_leaves i).card := by dsimp only [b_i]; rw [if_neg hnotIH, if_pos hsi0]
          have hnotSR : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S_R := fun k hk => by
            have hpos : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
              Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
            omega
          by_cases hki2 : 2 ≤ k_i i
          · omega
          · -- `k_i i = 1`: star `i` has an edge `(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩)` with ≤ 1 endpoint in `K_star`, so in `R_H`!
            have hki1 : k_i i = 1 := by omega
            let l0 : Fin a[i] := ⟨0, hai_pos⟩
            have hex_rh : 1 ≤ (rh_leaves i).card := by
              by_cases hc0K : cA ⟨i, 0⟩ ∈ K_star
              · have hlnotK : cA ⟨i, l0.succ⟩ ∉ K_star := by
                  intro hlK
                  have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
                    Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
                  have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
                    intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
                    · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
                    · rw [Finset.mem_singleton.mp h2]
                      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hlK⟩
                  have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
                  change 2 ≤ k_i i at hc; omega
                refine Finset.card_pos.mpr ⟨l0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
                rcases hR_cov _ _ hRadj with ⟨_, h2⟩ | h0 | hl | hRH
                · exact absurd h2 hlnotK
                · exact absurd h0 (hnotSR 0)
                · exact absurd hl (hnotSR l0.succ)
                · exact hRH
              · refine Finset.card_pos.mpr ⟨l0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
                rcases hR_cov _ _ hRadj with ⟨h1, _⟩ | h0 | hl | hRH
                · exact absurd h1 hc0K
                · exact absurd h0 (hnotSR 0)
                · exact absurd hl (hnotSR l0.succ)
                · exact hRH
            rw [hbi_eq, hti0]; omega
      · omega
  -- Step 2: 2-matching bound `∑ i, b_i i ≤ 2 * matchingNum R_H`!
  have hsum_bi : ∑ i : Fin a.length, b_i i ≤ 2 * matchingNum R_H := by
    have hIH_rh : ∀ i ∈ I_H, 1 ≤ (rh_leaves i).card := fun i hi => by
      have hai_pos : 1 ≤ a[i] := isValidSeq_pos ha i
      have hsi0 : s_i i = 0 := (Finset.mem_filter.mp hi).2.1
      have hki0 : k_i i = 0 := (Finset.mem_filter.mp hi).2.2
      refine Finset.card_pos.mpr ⟨⟨0, hai_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, hai_pos⟩)
      rcases hR_cov _ _ hRadj with ⟨h1, _⟩ | h0 | hl | hRH
      · have : 1 ≤ k_i i := Finset.card_pos.mpr ⟨cA ⟨i, 0⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h1⟩⟩; omega
      · have : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, 0⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0⟩⟩; omega
      · have : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, (⟨0, hai_pos⟩ : Fin a[i]).succ⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hl⟩⟩; omega
      · exact hRH
    let I_1 := (Finset.univ : Finset (Fin a.length)).filter (fun i => i ∈ I_H ∨ (s_i i = 0 ∧ 1 ≤ (rh_leaves i).card))
    let I_2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => i ∈ I_H ∨ (s_i i = 0 ∧ 2 ≤ (rh_leaves i).card))
    have hI1_le : I_1.card ≤ matchingNum R_H := by
      refine starForest_hit_le_matchingNum cA (fun i hi => ?_)
      have hpos : 1 ≤ (rh_leaves i).card := by
        rcases (Finset.mem_filter.mp hi).2 with h1 | ⟨_, h2⟩
        · exact hIH_rh i h1
        · exact h2
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      exact ⟨l, (Finset.mem_filter.mp hl).2⟩
    have hI2_le : I_2.card ≤ matchingNum R_H := by
      refine starForest_hit_le_matchingNum cA (fun i hi => ?_)
      have hpos : 1 ≤ (rh_leaves i).card := by
        rcases (Finset.mem_filter.mp hi).2 with h1 | ⟨_, h2⟩
        · exact hIH_rh i h1
        · omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      exact ⟨l, (Finset.mem_filter.mp hl).2⟩
    have hpt : ∀ i : Fin a.length, b_i i ≤ (if i ∈ I_1 then 1 else 0) + (if i ∈ I_2 then 1 else 0) := fun i => by
      have hle2 := hrh_le2 i
      dsimp only [b_i, I_1, I_2]
      by_cases h1 : i ∈ I_H
      · simp [h1]
      · by_cases h2 : s_i i = 0
        · rw [if_neg h1, if_pos h2]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, false_or, h2]
          split_ifs <;> omega
        · simp [h1, h2]
    calc ∑ i : Fin a.length, b_i i
        ≤ ∑ i : Fin a.length, ((if i ∈ I_1 then 1 else 0) + (if i ∈ I_2 then 1 else 0)) :=
          Finset.sum_le_sum (fun i _ => hpt i)
      _ = I_1.card + I_2.card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]; simp
      _ ≤ 2 * matchingNum R_H := by omega
  -- Step 3: Sum `k_i`, `s_i`, `t_i`, and `#{i | 1 ≤ t_i i}`!
  have hsum_ki : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_si : ∑ i : Fin a.length, s_i i ≤ S_R.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  -- Lower bound `∑ i, t_i i` and `#{i | 1 ≤ t_i i}` via double counting!
  have hswap : ∑ i : Fin a.length, t_i i =
      ∑ h ∈ T, ((Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h))).card := by
    simp only [t_i, t_set, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hhit_XU : ∀ h ∈ T,
      countGe a h - X.card - (Us h).card ≤
        ((Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h))).card := by
    intro h _
    let I_a := (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i])
    let I_hit := I_a.filter (fun i => ¬ Disjoint (starV i) (X ∪ Us h))
    have hhit_le : I_hit.card ≤ (X ∪ Us h).card := by
      have hex : ∀ i ∈ I_hit, ∃ w ∈ X ∪ Us h, w ∈ starV i := fun i hi => by
        obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
        exact ⟨w, hw2, hw1⟩
      choose f hfS hfSV using hex
      refine Finset.card_le_card_of_injOn (fun i => if h' : i ∈ I_hit then f i h' else cA ⟨i, 0⟩)
        (fun i hi => by
          have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
          exact Finset.mem_coe.mpr (hfS i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
      dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfSV i₁ hi₁') (hEq ▸ hfSV i₂ hi₂')
    have hsub : I_a \ I_hit = (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h)) := by
      ext i; simp only [I_a, I_hit, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => ¬ Disjoint (starV i) (X ∪ Us h)) I_a)
    rw [hsub] at hpart
    change ((Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h))).card +
      I_hit.card = I_a.card at hpart
    have hIa : I_a.card = countGe a h := (countGe_eq_card_fin a h).symm
    have hcu := Finset.card_union_le X (Us h)
    omega
  -- Pick `h1 ∈ T` with `1 ≤ countGe a h1 - 1 - X.card - (Us h1).card` (exists since `1 ≤ E_T`)!
  have hex_h1 : ∃ h1 ∈ T, 1 ≤ countGe a h1 - 1 - X.card - (Us h1).card := by
    by_contra hall; push Not at hall
    have hz : ∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card) = 0 :=
      Finset.sum_eq_zero (fun h hh => by have := hall h hh; omega)
    omega
  obtain ⟨h1, hh1T, hh1_pos⟩ := hex_h1
  have hsum_ti : (∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card)) + 1 ≤ ∑ i : Fin a.length, t_i i := by
    rw [hswap]
    have hpt : ∀ h ∈ T, (countGe a h - 1 - X.card - (Us h).card) + (if h = h1 then 1 else 0) ≤
        ((Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h))).card := by
      intro h hh
      have hle := hhit_XU h hh
      split_ifs with heq
      · subst heq; omega
      · omega
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T h1, if_pos hh1T] at hs
    exact hs
  have hcnt_pos : 2 ≤ ∑ i : Fin a.length, (if 1 ≤ t_i i then 1 else 0) := by
    have hsub : (Finset.univ : Finset (Fin a.length)).filter (fun i => h1 ≤ a[i] ∧ Disjoint (starV i) (X ∪ Us h1)) ⊆
        (Finset.univ : Finset (Fin a.length)).filter (fun i => 1 ≤ t_i i) := fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨_, ha1, hd1⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨h1, Finset.mem_filter.mpr ⟨hh1T, ha1, hd1⟩⟩⟩
    have hc := Finset.card_le_card hsub
    have h1 := hhit_XU h1 hh1T
    rw [Finset.sum_boole]; simp only [Nat.cast_id]
    omega
  -- Sum `hstar_bd` over all `i : Fin a.length`!
  have htot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstar_bd i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum] at htot
  have h2a : a.length * 2 = 2 * a.length := mul_comm ..
  linarith only [htot, h2a, hsum_ki, hsum_si, hsum_bi, hsum_ti, hcnt_pos, hK_card]

/-- Reusable matching-cover bound: if every edge of `G₀` is in `K_star` (optional via `useK`),
touches `S`, or lies in `H₀`, and `c : (starForestL a).Copy G₀`, then
`a.length ≤ (if useK then K_star.card / 2 else 0) + S.card + matchingNum H₀`. -/
lemma starForest_len_le_cover_matching {N : ℕ} {G₀ H₀ : SimpleGraph (Fin N)}
    {K_star S : Finset (Fin N)} (useK : Bool)
    (hcov : ∀ x y, G₀.Adj x y → (useK = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ H₀.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy G₀) :
    a.length ≤ (if useK then K_star.card / 2 else 0) + S.card + matchingNum H₀ := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  let I_S := (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starV i) S)
  let I_K := (Finset.univ \ I_S).filter (fun i => useK = true ∧ ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)
  let I_H := (Finset.univ \ I_S) \ I_K
  have hIS_le : I_S.card ≤ S.card := by
    have hex : ∀ i ∈ I_S, ∃ w ∈ S, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfS hfSV using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_S then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfS i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfSV i₁ hi₁') (hEq ▸ hfSV i₂ hi₂')
  have hIK_le : I_K.card ≤ if useK then K_star.card / 2 else 0 := by
    cases useK with
    | false =>
      have hemp : I_K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by
        have := (Finset.mem_filter.mp hi).2.1; simp at this)
      rw [hemp]; simp
    | true =>
      simp only [↓reduceIte]
      have hge2 : ∀ i ∈ I_K, 2 ≤ (starV i ∩ K_star).card := fun i hi => by
        rcases (Finset.mem_filter.mp hi).2.2 with ⟨l, h0, hl⟩
        have hne : c ⟨i, 0⟩ ≠ c ⟨i, l.succ⟩ := fun h =>
          Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective h.symm)).2)
        have hsub : ({c ⟨i, 0⟩, c ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0⟩
          · rw [Finset.mem_singleton.mp h2]
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hl⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
      have h2IK : 2 * I_K.card ≤ K_star.card := by
        calc 2 * I_K.card = ∑ _i ∈ I_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ I_K, (starV i ∩ K_star).card := Finset.sum_le_sum hge2
          _ = (I_K.biUnion (fun i => starV i ∩ K_star)).card := (Finset.card_biUnion (fun i _ j _ hij =>
                Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))).symm
          _ ≤ K_star.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      omega
  have hIH_le : I_H.card ≤ matchingNum H₀ := by
    refine starForest_hit_le_matchingNum c (fun i hi => ?_)
    have hai_pos : 1 ≤ a[i] := isValidSeq_pos ha i
    let l0 : Fin a[i] := ⟨0, hai_pos⟩
    have hnotS : i ∉ I_S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotK : i ∉ I_K := (Finset.mem_sdiff.mp hi).2
    have hdisjS : Disjoint (starV i) S := by
      by_contra hnd; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hRadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
    rcases hcov _ _ hRadj with ⟨hu, h0, hl⟩ | hx | hy | hH
    · exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hu, ⟨l0, h0, hl⟩⟩) hnotK
    · exact absurd hx (Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
    · exact absurd hy (Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩))
    · exact ⟨l0, hH⟩
  have hp1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => ¬ Disjoint (starV i) S) Finset.univ)
  have hp2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun i => useK = true ∧ ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star) (Finset.univ \ I_S))
  simp only [Finset.card_univ, Fintype.card_fin] at hp1
  change (Finset.univ \ I_S).card + I_S.card = a.length at hp1
  change I_H.card + I_K.card = (Finset.univ \ I_S).card at hp2
  omega

set_option maxHeartbeats 600000 in
/-- **Branch 2c Subcase 5a (`C_hit ∩ T = ∅, 2 ∉ T, Δ + 2 ≤ a.length`, `hWh_out` holds)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` unconditionally for ALL `D ≥ 4`, ALL `r ≥ 0`
via `red_Kstar_SR_RH_ET_bound` (Case A: `W_2 ≤ a.length`) and `Gap3CaseIIC2NotInT` peeling
(Case B: `W_2 ≤ countGe a 2 + b.length - 1`)! -/
theorem gap3_leaf2_2c_5a {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    {a b : List ℕ} (hmem : (a, b) ∈ F)
    (haD : a[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (hF_val _ hmem).2) = 2)
    (hArr_F : ArrowsFam G F)
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hs_gt : K_star.card / 2 + X.card + 2 ≤ a.length)
    (ht_pos : X.card < b.length)
    (ht_le : b.length ≤ K_star.card / 2)
    (hW1 : layerW F 1 ≤ a.length + b.length - 1)
    (hW2_max : layerW F 2 ≤ max (countGe a 2 + b.length - 1) a.length)
    (hW2_tau : layerW F 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Icc 3 (D - 1))
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ T,
      layerW F h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ T, layerW F h ≤ countGe a h + b.length - 1) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have ha : IsValidSeq a := (hF_val _ hmem).1
  have hb : IsValidSeq b := (hF_val _ hmem).2
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set t' := b.length - r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  set H_2 := deleteVertsEdges H U
  have hArr : Arrows G (starForestL a) (starForestL b) := hArr_F (a, b) hmem
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 :=
    hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hH2_e : 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard ≤ H.edgeSet.ncard := hUs_e
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb' : D * Δ + layerW F (D + 1) + H.edgeSet.ncard ≤ G.edgeSet.ncard := by omega
  have hT_sub3D : T ⊆ Finset.Icc 3 D := fun h hh =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT_sub hh)).1, by have := (Finset.mem_Icc.mp (hT_sub hh)).2; omega⟩
  have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D \ T, layerW F h + ∑ h ∈ T, layerW F h := by
    have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hT_sub3D
    linarith only [h1, h2]
  have hsum_out : ∑ h ∈ Finset.Icc 3 D \ T, layerW F h ≤
      (Finset.Icc 3 D \ T).card * Δ +
      ∑ h ∈ Finset.Icc 3 D \ T, (if h ≤ D - 1 then (Us h).card else 0) := by
    calc ∑ h ∈ Finset.Icc 3 D \ T, layerW F h
        ≤ ∑ h ∈ Finset.Icc 3 D \ T, (Δ + (if h ≤ D - 1 then (Us h).card else 0)) :=
          Finset.sum_le_sum hWh_out
      _ = (Finset.Icc 3 D \ T).card * Δ +
          ∑ h ∈ Finset.Icc 3 D \ T, (if h ≤ D - 1 then (Us h).card else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hUs_tot : (∑ h ∈ Finset.Icc 3 D \ T, (if h ≤ D - 1 then (Us h).card else 0)) +
      (∑ h ∈ T, (Us h).card) = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hT_ite : ∑ h ∈ T, (Us h).card = ∑ h ∈ T, (if h ≤ D - 1 then (Us h).card else 0) :=
      Finset.sum_congr rfl (fun h hh => (if_pos (Finset.mem_Icc.mp (hT_sub hh)).2).symm)
    rw [hT_ite, Finset.sum_sdiff (f := fun h => if h ≤ D - 1 then (Us h).card else 0) hT_sub3D]
    rw [show Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega), if_neg (by omega : ¬ (D ≤ D - 1)), zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hcard_tot : (Finset.Icc 3 D \ T).card + T.card = D - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hT_sub3D; rw [Nat.card_Icc] at h1; omega
  have hDΔ : D * Δ = 2 * Δ + (Finset.Icc 3 D \ T).card * Δ + T.card * Δ := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  -- Split on Case A (`countGe a 2 + b.length - 1 ≤ a.length`, so `W_2 ≤ a.length`)
  -- vs Case B (`a.length < countGe a 2 + b.length - 1`, so `W_2 ≤ countGe a 2 + b.length - 1`)!
  by_cases hcaseA : countGe a 2 + b.length - 1 ≤ a.length
  · -- **Case A (`W_2 ≤ a.length`)**!
    have hW2_s : layerW F 2 ≤ a.length := le_trans hW2_max (max_le hcaseA le_rfl)
    set E_T := ∑ h ∈ T, (countGe a h - 1 - r - (Us h).card)
    have hsum_in : ∑ h ∈ T, layerW F h ≤ T.card * Δ + (∑ h ∈ T, (Us h).card) + E_T := by
      calc ∑ h ∈ T, layerW F h
          ≤ ∑ h ∈ T, (Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card)) :=
            Finset.sum_le_sum (fun h hh => by have := hWh_in h hh; omega)
        _ = T.card * Δ + (∑ h ∈ T, (Us h).card) + E_T := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hcloseA : layerW F 1 + layerW F 2 + E_T ≤ 2 * Δ + 2 * U.card + H_2.edgeSet.ncard →
        targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
      linarith only [hLF_eq, hG_lb', hH2_e, hsum_1D, hsum_out, hsum_in, hUs_tot, hDΔ, hcore]
    by_cases hET0 : E_T = 0
    · -- `E_T = 0`: `W_1 + tauK H_2 1 ≤ Δ + U.card + H_2.edgeSet.ncard` + `hW2_tau`!
      set q := a.length - 1 - Δ
      set q_U := min q U.card
      set q_H := q - q_U
      have hqH_le : q_H ≤ matchingNum H_2 := by
        by_contra hgt; push Not at hgt
        rcases hArr G le_rfl with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
        · have hcov : ∀ x y, G.Adj x y → (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
              x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ H_2.Adj x y := fun x y hGxy => by
            by_cases hK' : x ∈ K_star ∧ y ∈ K_star
            · exact Or.inl ⟨rfl, hK'⟩
            · by_cases hx : x ∈ X ∪ U; exact Or.inr (Or.inl hx)
              by_cases hy : y ∈ X ∪ U; exact Or.inr (Or.inr (Or.inl hy))
              exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩,
                fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
                fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩))
          have hle := starForest_len_le_cover_matching true hcov ha cA
          simp only [↓reduceIte] at hle
          have hcu := Finset.card_union_le X U; omega
        · have hbot : G \ G = ⊥ := sdiff_self
          rw [hbot] at cB
          have hb0 : 1 ≤ b[(⟨0, isValidSeq_length_pos hb⟩ : Fin b.length)] := isValidSeq_pos hb _
          exact cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
            ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0⟩)
      obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show q_U ≤ U.card from Nat.min_le_right ..)
      obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q_H
      rw [Nat.min_eq_left hqH_le] at hRH_bd
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ R_H.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
            (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
              (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      have hcB_ex : starForestL b ⊑ G \ R := by
        rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | hblue
        · exfalso
          have hle := starForest_len_le_cover_matching (G₀ := R) true
            (fun x y h => h.2.elim (fun h1 => Or.inl ⟨rfl, h1⟩)
              (fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2))
                (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr (Or.inl h3))) (fun h3 => Or.inr (Or.inr (Or.inr h3)))))) ha cA
          simp only [↓reduceIte] at hle
          have hcu := Finset.card_union_le X U_R; omega
        · exact hblue
      obtain ⟨cB⟩ := hcB_ex
      have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
          x ∈ U \ U_R ∨ y ∈ U \ U_R ∨ (H_2 \ R_H).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_contra hno; push Not at hno
        rcases hno with ⟨_, hxU, hyU, hnotH⟩
        have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
        have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
        have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
        have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
        have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
        have hxU' : x ∉ U := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
        have hyU' : y ∉ U := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
        have hH2 : H_2.Adj x y := ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩
        exact hnotH ⟨hH2, fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
      have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
      have hUsdiff : (U \ U_R).card = U.card - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
      have hW1_bd : layerW F 1 + tauK H_2 1 ≤ Δ + U.card + H_2.edgeSet.ncard := by omega
      apply hcloseA; linarith only [hW1_bd, hW2_tau, hET0]
    · -- `1 ≤ E_T`: `red_Kstar_SR_RH_ET_bound` on BOTH `R_H` AND `R_V1`!
      have hET_pos : 1 ≤ E_T := by omega
      -- Part 1: `R_H` bound `layerW F 1 + E_T / 2 + 1 + tauK H_2 1 ≤ Δ + U.card + H_2.edgeSet.ncard`!
      set q := (a.length - Δ) + E_T / 2
      set q_U := min q U.card
      set q_H := q - q_U
      have hqH_le : q_H ≤ matchingNum H_2 := by
        by_contra hgt; push Not at hgt
        rcases hArr G le_rfl with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
        · have hcov : ∀ x y, G.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ H_2.Adj x y :=
            fun x y hGxy => by
              by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hK'
              by_cases hx : x ∈ X ∪ U; exact Or.inr (Or.inl hx)
              by_cases hy : y ∈ X ∪ U; exact Or.inr (Or.inr (Or.inl hy))
              exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩,
                fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
                fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩))
          have hbd := red_Kstar_SR_RH_ET_bound hD hK hUs_deg le_rfl hH2_deg2 hcov ha cA hT_sub hET_pos
          change 2 * a.length + E_T + 2 ≤ 2 * w_star + 2 * (X ∪ U).card + 2 * matchingNum H_2 at hbd
          have hcu := Finset.card_union_le X U; omega
        · have hbot : G \ G = ⊥ := sdiff_self
          rw [hbot] at cB
          have hb0 : 1 ≤ b[(⟨0, isValidSeq_length_pos hb⟩ : Fin b.length)] := isValidSeq_pos hb _
          exact cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
            ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0⟩)
      obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show q_U ≤ U.card from Nat.min_le_right ..)
      obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q_H
      rw [Nat.min_eq_left hqH_le] at hRH_bd
      have hRH_deg2 : ∀ v : Fin N, R_H.degree v ≤ 2 := fun v => le_trans (degree_le_of_le hRH_le) (hH2_deg2 v)
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ R_H.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
            (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
              (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      have hcB_ex : starForestL b ⊑ G \ R := by
        rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | hblue
        · exfalso
          have hbd := red_Kstar_SR_RH_ET_bound (R := R) hD hK hUs_deg (fun _ _ h => h.1) hRH_deg2
            (fun _ _ h => h.2) ha cA hT_sub hET_pos
          change 2 * a.length + E_T + 2 ≤ 2 * w_star + 2 * (X ∪ U_R).card + 2 * matchingNum R_H at hbd
          have hcu := Finset.card_union_le X U_R; omega
        · exact hblue
      obtain ⟨cB⟩ := hcB_ex
      have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
          x ∈ U \ U_R ∨ y ∈ U \ U_R ∨ (H_2 \ R_H).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_contra hno; push Not at hno
        rcases hno with ⟨_, hxU, hyU, hnotH⟩
        have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
        have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
        have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
        have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
        have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
        have hxU' : x ∉ U := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
        have hyU' : y ∉ U := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
        have hH2 : H_2.Adj x y := ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩
        exact hnotH ⟨hH2, fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
      have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
      have hUsdiff : (U \ U_R).card = U.card - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
      have hW1_bd : layerW F 1 + E_T / 2 + 1 + tauK H_2 1 ≤ Δ + U.card + H_2.edgeSet.ncard := by omega
      -- Part 2: `R_V1` bound `2 * (a.length - Δ) + E_T + 2 ≤ 2 * U.card + 2 * tauK H_2 1`!
      have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_2 W) 1 0}.Nonempty := by
        refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
        have h0 : (deleteVertsEdges H_2 Finset.univ).degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hw.2.1 (Finset.mem_univ v)
        omega
      obtain ⟨V_1, hV1_card, hV1_col⟩ := Nat.sInf_mem htau_ne
      change V_1.card = tauK H_2 1 at hV1_card
      have hV1_deg1 : ∀ v : Fin N, (deleteVertsEdges H_2 V_1).degree v ≤ 1 :=
        (hasABColoring_zero_iff (deleteVertsEdges H_2 V_1) 1).mp hV1_col
      set S_V1 := X ∪ U ∪ V_1
      let R_V1 : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_V1 ∨ y ∈ S_V1)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
            (fun h => h.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      have hcA_V1 : starForestL a ⊑ R_V1 := by
        rcases hArr R_V1 (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
        · exact hred
        · exfalso
          have hGR_le : G \ R_V1 ≤ deleteVertsEdges H_2 V_1 := fun x y ⟨hGxy, hnotR⟩ => by
            have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
            have hxS : x ∉ S_V1 := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
            have hyS : y ∉ S_V1 := fun h => hnotR ⟨hGxy, Or.inr (Or.inr h)⟩
            simp only [S_V1, Finset.mem_union, not_or] at hxS hyS
            exact ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxS.1.1, hyS.1.1⟩, hxS.1.2, hyS.1.2⟩, hxS.2, hyS.2⟩
          let i0 : Fin b.length := ⟨0, isValidSeq_length_pos hb⟩
          have hsub : (Finset.univ : Finset (Fin b[i0])).image (fun l : Fin b[i0] => cB ⟨i0, l.succ⟩) ⊆
              (deleteVertsEdges H_2 V_1).neighborFinset (cB ⟨i0, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (hGR_le (cB.toHom.map_rel
              (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i0 l)))
          have hinj : Function.Injective (fun l : Fin b[i0] => cB ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
              (deleteVertsEdges H_2 V_1).card_neighborFinset_eq_degree] at hc
          have h1 := hV1_deg1 (cB ⟨i0, 0⟩); change b[0]'(isValidSeq_length_pos hb) ≤ _ at hc; omega
      obtain ⟨cA⟩ := hcA_V1
      have hnu_bot : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        simp at this; omega
      have hbd_V1 := red_Kstar_SR_RH_ET_bound (R := R_V1) hD hK hUs_deg (fun _ _ h => h.1) (R_H := ⊥)
        (fun v => by simp) (fun _ _ h => h.2.elim Or.inl (fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2)) (fun h2 => Or.inr (Or.inr (Or.inl h2)))))
        ha cA hT_sub hET_pos
      change 2 * a.length + E_T + 2 ≤ 2 * w_star + 2 * S_V1.card + 2 * matchingNum (⊥ : SimpleGraph (Fin N)) at hbd_V1
      rw [hnu_bot, mul_zero, add_zero] at hbd_V1
      have hSV1_le : S_V1.card ≤ r + U.card + tauK H_2 1 := by
        have h1 : S_V1.card ≤ (X ∪ U).card + V_1.card := Finset.card_union_le (X ∪ U) V_1
        have h2 : (X ∪ U).card ≤ r + U.card := Finset.card_union_le X U
        linarith only [h1, h2, hV1_card]
      apply hcloseA; omega
  · -- **Case B (`a.length < countGe a 2 + b.length - 1`, so `W_2 ≤ countGe a 2 + b.length - 1`)**!
    push Not at hcaseA
    have hW2_ca : layerW F 2 ≤ countGe a 2 + (b.length - 1) := by omega
    have hW1' : layerW F 1 ≤ a.length + (b.length - 1) := by omega
    have hsum_T : ∑ h ∈ T, layerW F h ≤ (∑ h ∈ T, countGe a h) + T.card * (b.length - 1) := by
      calc ∑ h ∈ T, layerW F h
          ≤ ∑ h ∈ T, (countGe a h + (b.length - 1)) := Finset.sum_le_sum (fun h hh => by have := hWh_in h hh; omega)
        _ = (∑ h ∈ T, countGe a h) + T.card * (b.length - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hex_ge : countGe a 2 + ∑ h ∈ T, countGe a h ≤ excessSum a := by
      have hleD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
        have h0 : a[i] ≤ a[0]'(isValidSeq_length_pos ha) :=
          isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
        omega
      have htot := sum_countGe_eq_excessSum_add_len ha hleD
      have hc1 := ns_countGe_one_eq_length ha
      have hsplit : ∑ h ∈ Finset.Icc 1 D, countGe a h = countGe a 1 + countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h := by
        rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
            Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
      have hT_le := Finset.sum_le_sum_of_subset (f := fun h => countGe a h) hT_sub3D
      omega
    have hT_mul : (2 + T.card) * (b.length - 1) = (2 + T.card) * r + (2 + T.card) * (t' - 1) := by
      have : b.length - 1 = r + (t' - 1) := by omega
      rw [this, Nat.mul_add]
    have h2T_b : (2 + T.card) * (b.length - 1) = 2 * (b.length - 1) + T.card * (b.length - 1) := Nat.add_mul ..
    have hT_Δ : (2 + T.card) * Δ = (2 + T.card) * w_star + (2 + T.card) * r := Nat.mul_add ..
    have hT_t' : T.card * (t' - 1) + T.card ≤ T.card * w_star := by
      have h1 : T.card * (t' - 1) + T.card = T.card * t' := by
        have : t' = (t' - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.mul_add, mul_one]
      rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
    have h2T_t' : (2 + T.card) * (t' - 1) = 2 * (t' - 1) + T.card * (t' - 1) := Nat.add_mul ..
    have h2T_w : (2 + T.card) * w_star = 2 * w_star + T.card * w_star := Nat.add_mul ..
    have h2T_Δ : (2 + T.card) * Δ = 2 * Δ + T.card * Δ := Nat.add_mul ..
    have hclose_core : a.length + countGe a 2 + (∑ h ∈ T, countGe a h) + 2 * (t' - 1) ≤
        2 * w_star + T.card + 2 * U.card + (∑ h ∈ T, (Us h).card) + H_2.edgeSet.ncard →
        targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
      linarith only [hLF_eq, hG_lb', hH2_e, hsum_1D, hW1', hW2_ca, hsum_out, hsum_T,
        hUs_tot, hDΔ, h2T_Δ, hT_mul, h2T_b, hT_Δ, hT_t', h2T_t', h2T_w, hcore]
    have hred_of : ∀ (W_B : Finset (Fin N)), W_B.card ≤ t' - 1 →
        ∃ (R : SimpleGraph (Fin N)),
          (∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y) ∧
          Nonempty ((starForestL a).Copy R) := by
      intro W_B hWc
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr R (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact ⟨R, fun _ _ h => h.2, hred⟩
      · exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y →
            (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ X ∨ y ∈ X ∨ x ∈ W_B ∨ y ∈ W_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          by_contra hno; push Not at hno
          rcases hno with ⟨_, hxX, hyX, hxW, hyW, _⟩
          by_cases hKxy : x ∈ K_star ∧ y ∈ K_star
          · exact hnotR ⟨hGxy, Or.inl hKxy⟩
          · exact hnotR ⟨hGxy, Or.inr ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxW, hyW⟩⟩
        have hle := blue_starForest_le_starCover hb hB_cov cB
        simp only [Finset.sum_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hle
        omega
    have hdel_union : ∀ (G0 : SimpleGraph (Fin N)) (S1 S2 : Finset (Fin N)),
        deleteVertsEdges G0 (S1 ∪ S2) = deleteVertsEdges (deleteVertsEdges G0 S1) S2 := by
      intro G0 S1 S2; ext x y; simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
    by_cases hU_le : U.card ≤ t' - 1
    · obtain ⟨U_2, hU2_le, _, hU2_e, hU2_end⟩ := greedy_peel_deg_ge H_2 (d_min := 2) (by omega) ((t' - 1) - U.card)
      set H_mid := deleteVertsEdges H_2 U_2
      have hU2_tot : (U ∪ U_2).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
      have hHmid_eq : deleteVertsEdges H (U ∪ U_2) = H_mid := hdel_union H U U_2
      rcases hU2_end with hfull | hdeg1
      · obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2) hU2_tot
        have h1 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
          (H_R := deleteVertsEdges H (U ∪ U_2))
          (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
        simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1
        have h1' : excessSum a + a.length ≤ 2 * w_star + H_mid.edgeSet.ncard := h1
        have h2t : 2 * (t' - 1) + H_mid.edgeSet.ncard ≤ 2 * U.card + H_2.edgeSet.ncard := by
          have h2a : 2 * U.card + 2 * U_2.card = 2 * (t' - 1) := by omega
          linarith only [h2a, hU2_e]
        apply hclose_core
        linarith only [hex_ge, h1', h2t, Nat.zero_le T.card, Nat.zero_le (∑ h ∈ T, (Us h).card)]
      · set k₁ := (t' - 1) - U.card - U_2.card
        have hHmid_le_G : H_mid ≤ G := fun _ _ h => h.1.1.1.1
        by_cases hk₁_gt : H_mid.edgeSet.ncard < k₁
        · let R_K : SimpleGraph (Fin N) := inducedOn G K_star
          rcases hArr R_K (fun _ _ h => h.2.2) with ⟨⟨c⟩⟩ | ⟨⟨cB⟩⟩
          · have h1 := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
              (H_R := (⊥ : SimpleGraph (Fin N)))
              (fun _ _ (h : R_K.Adj _ _) => Or.inr (Or.inl ⟨h.1, h.2.1⟩)) ha c).1
            simp only [Finset.sum_empty, List.drop_zero, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero, add_zero] at h1
            omega
          · exfalso
            have hB_cov : ∀ x y, (G \ R_K).Adj x y →
                (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
                x ∈ X ∨ y ∈ X ∨ x ∈ U ∪ U_2 ∨ y ∈ U ∪ U_2 ∨ H_mid.Adj x y := by
              intro x y ⟨hGxy, hnotRK⟩
              by_contra hno; push Not at hno
              rcases hno with ⟨_, hxX, hyX, hxU, hyU, hnotM⟩
              have hKxy : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotRK ⟨hx, hy, hGxy⟩
              exact hnotM ⟨⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩,
                fun h => hxU (Finset.mem_union_left _ h), fun h => hyU (Finset.mem_union_left _ h)⟩,
                fun h => hxU (Finset.mem_union_right _ h), fun h => hyU (Finset.mem_union_right _ h)⟩
            have hle := blue_starForest_le_starCover hb hB_cov cB
            simp only [Finset.sum_empty] at hle
            have hcU := Finset.card_union_le U U_2; omega
        · push Not at hk₁_gt
          obtain ⟨U₁, hU₁_card, hHR_sum, hsmart⟩ := smart_u1_matching_bound_allKs hHmid_le_G hdeg1
            (Ks := [K_star]) (List.nodup_singleton K_star) (List.pairwise_singleton ..)
            (fun K hK' => by rw [List.mem_singleton.mp hK']; exact hnuK) hk₁_gt
          set H_R := deleteVertsEdges H_mid U₁
          have hVall : ([K_star] : List (Finset (Fin N))).toFinset.biUnion id = K_star := by simp
          rw [hVall] at hsmart
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsmart
          have hHR_eq : deleteVertsEdges H (U ∪ U_2 ∪ U₁) = H_R := by rw [hdel_union, hdel_union]
          have hUc : (U ∪ U_2 ∪ U₁).card ≤ t' - 1 :=
            le_trans (Finset.card_union_le ..) (le_trans (Nat.add_le_add_right (Finset.card_union_le ..) _) (by omega))
          obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2 ∪ U₁) hUc
          have h2 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
            (H_R := deleteVertsEdges H (U ∪ U_2 ∪ U₁))
            (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).2
            (fun v => by rw [hHR_eq]; exact le_trans (degree_le_of_le (deleteVertsEdges_le H_mid U₁)) (hdeg1 v))
          simp only [Finset.sum_empty, List.drop_zero, hHR_eq] at h2
          have hbdry_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
            unfold bdryEdgeCount; rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
            exact Finset.card_le_card (Finset.filter_subset ..)
          have h2' : excessSum a + 2 * a.length + bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
            rw [hK_card] at h2
            have hsub := Nat.sub_add_cancel (show bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard by linarith only [hbdry_le])
            linarith only [h2, hsub]
          have hk1_eq : U.card + U_2.card + k₁ = t' - 1 := by omega
          have hHR_sum' : H_R.edgeSet.ncard + k₁ = H_mid.edgeSet.ncard := hHR_sum
          rcases hsmart with hmatch | hbdry_eq
          · have hmatch' : w_star + k₁ + H_R.edgeSet.ncard ≤ a.length + (b.length - 1) - 1 + bdryEdgeCount H_R K_star := by
              have hsub : w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star ≤ matchingNum G := hmatch
              have hbp : 1 ≤ b.length := isValidSeq_length_pos hb
              have hnu1 : a.length + b.length - 2 = a.length + (b.length - 1) - 1 := by
                have h1 := Nat.sub_add_cancel hbp
                have h2a : a.length + (b.length - 1) + 1 = a.length + b.length := by linarith only [h1]
                rw [← h2a]; simp
              have hnu' : matchingNum G ≤ a.length + (b.length - 1) - 1 := by rw [← hnu1]; exact hnu
              have hle_tot : w_star + k₁ + H_R.edgeSet.ncard ≤
                  (w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star) + bdryEdgeCount H_R K_star :=
                Nat.le_add_of_sub_le le_rfl
              linarith only [hsub, hnu', hle_tot]
            have hex_le : excessSum a + a.length + k₁ ≤ w_star + (b.length - 1) + H_R.edgeSet.ncard := by
              have h1m : a.length + (b.length - 1) - 1 + 1 = a.length + (b.length - 1) :=
                Nat.sub_add_cancel (by omega)
              linarith only [h2', hmatch', h1m]
            have hb_le : b.length - 1 ≤ w_star := le_trans (Nat.sub_le b.length 1) ht_le
            have heH_use : H_R.edgeSet.ncard + 2 * (t' - 1) ≤ 2 * U.card + H_2.edgeSet.ncard + k₁ := by
              linarith only [hU2_e, hHR_sum', hk1_eq]
            apply hclose_core
            linarith only [hex_ge, hex_le, hb_le, heH_use, Nat.zero_le T.card, Nat.zero_le (∑ h ∈ T, (Us h).card)]
          · have hbdry_eq' : bdryEdgeCount H_R K_star = H_R.edgeSet.ncard := hbdry_eq
            rw [hbdry_eq'] at h2'
            have h2s_le : excessSum a + 2 * a.length ≤ 2 * w_star + 1 + H_R.edgeSet.ncard := by
              have htw : 2 * w_star + 1 + 2 * H_R.edgeSet.ncard = (2 * w_star + 1 + H_R.edgeSet.ncard) + H_R.edgeSet.ncard := by ring
              rw [htw] at h2'; exact Nat.le_of_add_le_add_right h2'
            have hs_gt_w : w_star + 1 ≤ a.length := by omega
            have hex_le : excessSum a + a.length ≤ w_star + H_R.edgeSet.ncard := by linarith only [h2s_le, hs_gt_w]
            have ht1_le : t' - 1 ≤ w_star := by omega
            have heH_use : (t' - 1) + H_R.edgeSet.ncard ≤ 2 * U.card + H_2.edgeSet.ncard := by
              linarith only [hU2_e, hHR_sum', hk1_eq]
            apply hclose_core
            linarith only [hex_ge, hex_le, ht1_le, heH_use, Nat.zero_le T.card, Nat.zero_le (∑ h ∈ T, (Us h).card)]
    · push Not at hU_le
      obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show t' - 1 ≤ U.card by omega)
      have hUrem_card : (U \ U').card + (t' - 1) = U.card := by
        rw [Finset.card_sdiff_of_subset hU'sub, hU'card]; omega
      obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of U' (by omega)
      let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
      have hUs'_3 : Us' 3 = U := by dsimp only [Us']; rw [if_pos (by omega : 3 ≤ D - 1)]
      have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ v : Fin N, (deleteVertsEdges H (Us' h)).degree v ≤ h - 1 := by
        intro h hh v
        by_cases hD1 : h ≤ D - 1
        · refine le_trans (degree_le_of_le (v := v) (fun x y hxy => by
            simp only [Us', hD1, ↓reduceIte] at hxy; exact hxy))
            (hUs_deg h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, hD1⟩) v)
        · have hEqD : h = D := by have := (Finset.mem_Icc.mp hh).2; omega
          rw [hEqD]; exact le_trans (degree_le_of_le (deleteVertsEdges_le H _)) (hHdeg v)
      have hgrand := single_K_2inT_large_U_bound hD hK hHdeg hUs'_deg hRsub ha haD c hT_sub3D
      have hT_filt : T.filter (fun h => h ≤ D - 1) = T :=
        Finset.filter_true_of_mem (fun h hh => (Finset.mem_Icc.mp (hT_sub hh)).2)
      rw [hT_filt, hUs'_3] at hgrand
      have hsum_Us' : ∑ h ∈ T, (Us' h).card = ∑ h ∈ T, (Us h).card :=
        Finset.sum_congr rfl (fun h hh => by dsimp only [Us']; rw [if_pos (Finset.mem_Icc.mp (hT_sub hh)).2])
      rw [hsum_Us'] at hgrand
      change a.length + countGe a 2 + ∑ h ∈ T, countGe a h ≤
        2 * w_star + 2 * (U \ U').card + (∑ h ∈ T, (Us h).card) + H_2.edgeSet.ncard at hgrand
      apply hclose_core
      linarith only [hgrand, hUrem_card, Nat.zero_le T.card]

end Erdos561
