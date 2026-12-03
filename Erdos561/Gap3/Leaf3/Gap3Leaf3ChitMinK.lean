module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrB
public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2T
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigPeel
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelComps

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma delIntEdgesList_edges_oddDegD {N D : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) :
    G.edgeSet.ncard =
      D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (delIntEdgesList G Ks).edgeSet.ncard := by
  have hsum : (Ks.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
      D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
    clear hdisj
    induction Ks with
    | nil => simp
    | cons K L ih =>
      simp only [List.map_cons, List.sum_cons]
      have hK := oddDegDComp_edges (hcomp K (List.mem_cons_self ..))
      have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
      have hmul : D * ((K.card - 1) / 2 + (L.map (fun C => (C.card - 1) / 2)).sum) =
          D * ((K.card - 1) / 2) + D * (L.map (fun C => (C.card - 1) / 2)).sum := Nat.mul_add ..
      omega
  have hdel := delIntEdgesList_edges_sum G Ks hdisj
  omega

/-- Helper: every vertex `v ∈ K_drop` of a component `K_drop ∈ Ks \ Ks_sub` (with `Ks` pairwise
disjoint) retains full degree `D` in `delIntEdgesList G Ks_sub`, and every interior vertex of
`K_drop` has all its `G`-neighbors inside `K_drop`, forcing `(X_min ∩ K_drop).Nonempty` whenever
`∀ u, (deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).degree u ≤ D - 1`! -/
private lemma dropped_comp_hits_X_min {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks Ks_sub : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hsub : Ks_sub.Sublist Ks) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_drop : Finset (Fin N)} (hKd_in : K_drop ∈ Ks) (hKd_not : K_drop ∉ Ks_sub)
    {X_min : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).degree v ≤ D - 1) :
    (X_min ∩ K_drop).Nonempty := by
  have hKd := hcomp K_drop hKd_in
  have hKd_disj : ∀ K ∈ Ks_sub, Disjoint K_drop K := fun K hK => by
    have hK_in : K ∈ Ks := hsub.subset hK
    have hne : K_drop ≠ K := fun heq => hKd_not (heq ▸ hK)
    exact hdisj.forall hKd_in hK_in hne
  -- Find an interior vertex `v₀ ∈ K_drop` with `degIn G K_drop v₀ = D`:
  have hint_ex : ∃ v₀ ∈ K_drop, degIn G K_drop v₀ = D := by
    by_contra hall; push Not at hall
    have hper : ∀ v ∈ K_drop, 1 ≤ D - degIn G K_drop v := fun v hv => by
      have hle : degIn G K_drop v ≤ G.degree v := by
        unfold degIn
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun u hu => (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2)
      have hdegD := hKd.hdeg_G v hv
      have hne := hall v hv
      omega
    have hsum : K_drop.card ≤ bdryDef G D K_drop := by
      unfold bdryDef
      calc K_drop.card = ∑ _ ∈ K_drop, 1 := by simp
        _ ≤ ∑ v ∈ K_drop, (D - degIn G K_drop v) := Finset.sum_le_sum hper
    have hge := hKd.hge
    have hble := hKd.hb_le
    omega
  obtain ⟨v₀, hv₀K, hv₀_int⟩ := hint_ex
  by_cases hv₀X : v₀ ∈ X_min
  · exact ⟨v₀, Finset.mem_inter.mpr ⟨hv₀X, hv₀K⟩⟩
  · -- All `D` neighbors of `v₀` in `G` lie in `K_drop`, and all those edges survive in `delIntEdgesList G Ks_sub`!
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub_H : K_drop.filter (G.Adj v₀) ⊆
        (deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).neighborFinset v₀ := by
      intro u hu
      have huK : u ∈ K_drop := (Finset.mem_filter.mp hu).1
      have hadj : G.Adj v₀ u := (Finset.mem_filter.mp hu).2
      have huX : u ∉ X_min := fun hm => by
        have hmem : u ∈ X_min ∩ K_drop := Finset.mem_inter.mpr ⟨hm, huK⟩
        rw [hemp] at hmem; exact Finset.notMem_empty u hmem
      have hdel : (delIntEdgesList G Ks_sub).Adj v₀ u := by
        rw [delIntEdgesList_adj_iff]
        refine ⟨hadj, fun K hK ⟨h1, _⟩ => Finset.disjoint_left.mp (hKd_disj K hK) hv₀K h1⟩
      exact (mem_neighborFinset ..).mpr ⟨hdel, hv₀X, huX⟩
    have hc := Finset.card_le_card hsub_H
    rw [(deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).card_neighborFinset_eq_degree] at hc
    change degIn G K_drop v₀ ≤ _ at hc
    have hdeg_ub := hHdeg v₀
    omega

/-- Helper: build a canonical sublist of `Ks` matching any `S_sub ⊆ Ks.toFinset`. -/
private lemma exists_sublist_of_subset_toFinset {α : Type*} [DecidableEq α]
    {Ks : List α} (hnd : Ks.Nodup) {S_sub : Finset α} (hsub : S_sub ⊆ Ks.toFinset) :
    ∃ Ks' : List α, Ks'.Sublist Ks ∧ Ks'.toFinset = S_sub ∧ Ks'.length = S_sub.card := by
  refine ⟨Ks.filter (· ∈ S_sub), List.filter_sublist, ?_, ?_⟩
  · ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
  · have hnd' : (Ks.filter (· ∈ S_sub)).Nodup := hnd.sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1; ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩

/-- Minimum-weight admissible sublist reduction.
Given `|Ks| ≥ 2`, `4 ≤ D`, `2 ≤ layerW F (D + 1)`, and `D * layerW F (D + 1) ≤ 2 * e_const(Ks)`:
Selects `Ks_min ⊆ Ks` minimizing `(w_tot, length)` subject to `layerW F (D + 1) ≤ e_const(Ks_min)`,
extracts fresh `X_min := greedy_deg_extract (delIntEdgesList G Ks_min) D`, proves
`Ks.length - Ks_min.length ≤ X_min.card` (`1 ≤ X_min.card`) and strict `e_const`-minimality
`∀ K ∈ Ks_min, e_const(Ks_min.erase K) ≤ layerW F (D + 1) - 1`, and automatically closes both
`hshift(Ks_min, X_min)` and `T(Ks_min, X_min) = ∅`! -/
theorem chit_reduce_to_Ks_min
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hcont : ∀ (Ks_min : List (Finset (Fin N))) (X_min : Finset (Fin N)),
      Ks_min.Sublist Ks → Ks_min.Nodup → Ks_min.Pairwise Disjoint →
      Ks_min ≠ [] → Ks_min.length < Ks.length →
      layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum →
      (∀ K ∈ Ks_min, ((Ks_min.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ≤
        layerW (shiftFam n m d S 0) (D + 1) - 1) →
      Ks.length - Ks_min.length ≤ X_min.card →
      (∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).degree v ≤ D - 1) →
      (∀ v ∈ X_min, D ≤ (delIntEdgesList G Ks_min).degree v) →
      D * X_min.card + (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).edgeSet.ncard ≤
        (delIntEdgesList G Ks_min).edgeSet.ncard →
      G.edgeSet.ncard = D * (Ks_min.map (fun K => (K.card - 1) / 2)).sum +
        (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum +
        (delIntEdgesList G Ks_min).edgeSet.ncard →
      ¬ ((∀ K ∈ Ks_min, K.card / 2 ≤ X_min.card + 1) ∨
        (∃ K₁ ∈ Ks_min, 2 * (K₁.card / 2) ≤ (Ks_min.map (fun K => K.card / 2)).sum + X_min.card + 1 ∧
          ∀ K ∈ Ks_min, K ≠ K₁ → K.card / 2 ≤ X_min.card + 1)) →
      (∃ h ∈ Finset.Icc 1 D,
        ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) +
          layerW (shiftFam n m (d + ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card))
            (finsetAdd S (achievableSet Ks_min X_min)) 0) h <
          layerW (shiftFam n m d S 0) h) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set W := layerW F (D + 1)
  let ef : Finset (Fin N) → ℕ := fun K => (D - bdryDef G D K) / 2
  let wf : Finset (Fin N) → ℕ := fun K => (K.card - 1) / 2
  let score : Finset (Finset (Fin N)) → ℕ := fun A =>
    (∑ K ∈ A, wf K) * (Ks.length + 1) + A.card
  let Cands := Ks.toFinset.powerset.filter (fun A => W ≤ ∑ K ∈ A, ef K)
  have hKne_init : Ks ≠ [] := by intro h; rw [h] at hK2; simp at hK2
  let K_drop0 := Ks.head hKne_init
  have hKd0_in : K_drop0 ∈ Ks := List.head_mem hKne_init
  have hKd0_wtop : W ≤ ((Ks.erase K_drop0).map ef).sum := by
    by_cases hW2 : 2 ≤ W
    · exact (erase_any_K_wtop_le (by omega) hnd hK2 hcomp hWtop_2e hKd0_in).1
    · have hlen_er : 1 ≤ (Ks.erase K_drop0).length := by
        rw [List.length_erase_of_mem hKd0_in]; omega
      have hne_er : Ks.erase K_drop0 ≠ [] := by intro h; rw [h] at hlen_er; simp at hlen_er
      let K1 := (Ks.erase K_drop0).head hne_er
      have hK1_er : K1 ∈ Ks.erase K_drop0 := List.head_mem hne_er
      have hK1_in : K1 ∈ Ks := List.mem_of_mem_erase hK1_er
      have hK1_ef : 1 ≤ ef K1 := by
        have hb := (hcomp K1 hK1_in).hb_le; dsimp only [ef]; omega
      have hle_sum : ef K1 ≤ ((Ks.erase K_drop0).map ef).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) (ef K1) (List.mem_map_of_mem hK1_er)
      dsimp only [W] at hW1 hW2 ⊢; omega
  have hnd_er0 : (Ks.erase K_drop0).Nodup := hnd.erase K_drop0
  have her0_mem : (Ks.erase K_drop0).toFinset ∈ Cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun K hK =>
      List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hK))), ?_⟩
    rw [List.sum_toFinset _ hnd_er0]
    exact hKd0_wtop
  obtain ⟨A_min, hAmin_mem, hAmin_le⟩ := Finset.exists_min_image Cands score ⟨_, her0_mem⟩
  have hAmin_sub : A_min ⊆ Ks.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hAmin_mem).1
  have hAmin_W : W ≤ ∑ K ∈ A_min, ef K := (Finset.mem_filter.mp hAmin_mem).2
  obtain ⟨Ks_min, hsub_min, htf_min, hlen_min⟩ := exists_sublist_of_subset_toFinset hnd hAmin_sub
  have hnd_min : Ks_min.Nodup := hnd.sublist hsub_min
  have hdisj_min : Ks_min.Pairwise Disjoint := hdisj.sublist hsub_min
  have hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K := fun K hK => hcomp K (hsub_min.subset hK)
  have hW_le_min : W ≤ (Ks_min.map ef).sum := by
    rw [← List.sum_toFinset _ hnd_min, htf_min]; exact hAmin_W
  have hKne_min : Ks_min ≠ [] := by
    intro hemp; rw [hemp] at hW_le_min; simp at hW_le_min; omega
  -- `Ks_min.length < Ks.length` because `A_min` has strictly smaller `w_tot` than `Ks` (bounded by `Ks.erase K_drop0`):
  have hlen_lt : Ks_min.length < Ks.length := by
    by_contra hge; push Not at hge
    have hcard_eq : A_min.card = Ks.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, ← hlen_min]
      exact le_antisymm (hsub_min.length_le) hge
    have hA_eq : A_min = Ks.toFinset := Finset.eq_of_subset_of_card_le hAmin_sub (by omega)
    have hsc_le := hAmin_le (Ks.erase K_drop0).toFinset her0_mem
    rw [hA_eq] at hsc_le
    have hKd_pos : 1 ≤ wf K_drop0 := by have := (hcomp K_drop0 hKd0_in).hge; dsimp only [wf]; omega
    have her_eq : (Ks.erase K_drop0).toFinset = Ks.toFinset.erase K_drop0 := by
      ext K; simp only [List.mem_toFinset, Finset.mem_erase, hnd.mem_erase_iff]
    have hsum_er : wf K_drop0 + ∑ K ∈ (Ks.erase K_drop0).toFinset, wf K = ∑ K ∈ Ks.toFinset, wf K := by
      rw [her_eq]; exact Finset.add_sum_erase Ks.toFinset wf (List.mem_toFinset.mpr hKd0_in)
    have hcard_er : (Ks.erase K_drop0).toFinset.card < Ks.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd_er0, List.toFinset_card_of_nodup hnd,
          List.length_erase_of_mem hKd0_in]
      omega
    dsimp only [score] at hsc_le
    have hmul_lt : (∑ K ∈ (Ks.erase K_drop0).toFinset, wf K) * (Ks.length + 1) +
        (Ks.erase K_drop0).toFinset.card <
        (∑ K ∈ Ks.toFinset, wf K) * (Ks.length + 1) + Ks.toFinset.card := by
      have : (∑ K ∈ Ks.toFinset, wf K) = (∑ K ∈ (Ks.erase K_drop0).toFinset, wf K) + wf K_drop0 := by omega
      rw [this, Nat.add_mul]
      have h1 : 1 * (Ks.length + 1) ≤ wf K_drop0 * (Ks.length + 1) := Nat.mul_le_mul_right _ hKd_pos
      omega
    omega
  -- Strict `e_const`-minimality on `Ks_min`:
  have hmin_erase : ∀ K ∈ Ks_min, ((Ks_min.erase K).map ef).sum ≤ W - 1 := by
    intro K hK
    by_contra hgt; push Not at hgt
    have hKer_nd : (Ks_min.erase K).Nodup := hnd_min.erase K
    have hKer_tf : (Ks_min.erase K).toFinset = A_min.erase K := by
      ext C; simp only [List.mem_toFinset, Finset.mem_erase, hnd_min.mem_erase_iff, ← htf_min, List.mem_toFinset]
    have hKer_cand : A_min.erase K ∈ Cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.trans (Finset.erase_subset _ _) hAmin_sub), ?_⟩
      rw [← hKer_tf, List.sum_toFinset _ hKer_nd]
      change W ≤ ((Ks_min.erase K).map ef).sum; omega
    have hsc := hAmin_le (A_min.erase K) hKer_cand
    have hKA : K ∈ A_min := htf_min ▸ List.mem_toFinset.mpr hK
    have hsum_wf : wf K + ∑ C ∈ A_min.erase K, wf C = ∑ C ∈ A_min, wf C :=
      Finset.add_sum_erase A_min wf hKA
    have hcard_er : (A_min.erase K).card + 1 = A_min.card := Finset.card_erase_add_one hKA
    dsimp only [score] at hsc
    have hle_mul : (∑ C ∈ A_min.erase K, wf C) * (Ks.length + 1) ≤
        (∑ C ∈ A_min, wf C) * (Ks.length + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Fresh greedy vertex extraction on `delIntEdgesList G Ks_min`:
  obtain ⟨X_min, hHdeg_min, hXdeg_min, he_X_min⟩ :=
    greedy_deg_extract (delIntEdgesList G Ks_min) D (by omega)
  have he_del_min := delIntEdgesList_edges_oddDegD G Ks_min hdisj_min hcomp_min
  -- Every dropped component `K_drop ∈ Ks.toFinset \ A_min` intersects `X_min`:
  have hX_card_ge : Ks.length - Ks_min.length ≤ X_min.card := by
    let Drop := Ks.toFinset \ A_min
    have hDrop_card : Drop.card = Ks.length - Ks_min.length := by
      have hs := Finset.card_sdiff_add_card_eq_card hAmin_sub
      rw [List.toFinset_card_of_nodup hnd, ← hlen_min] at hs
      dsimp only [Drop]; omega
    have hper : ∀ K ∈ Drop, 1 ≤ (X_min ∩ K).card := fun K hK => by
      have hKin : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hK).1
      have hKnot : K ∉ Ks_min := fun hm => (Finset.mem_sdiff.mp hK).2 (htf_min ▸ List.mem_toFinset.mpr hm)
      exact Finset.card_pos.mpr (dropped_comp_hits_X_min (by omega) hdisj hsub_min hcomp hKin hKnot hHdeg_min)
    have hpw : (Drop : Set (Finset (Fin N))).PairwiseDisjoint (fun K => X_min ∩ K) := by
      intro K₁ h1 K₂ h2 hne
      have hd : Disjoint K₁ K₂ := hdisj.forall
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h2).1) hne
      exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
    calc Ks.length - Ks_min.length
        = ∑ _ ∈ Drop, 1 := by simp [hDrop_card]
      _ ≤ ∑ K ∈ Drop, (X_min ∩ K).card := Finset.sum_le_sum hper
      _ = (Drop.biUnion (fun K => X_min ∩ K)).card := (Finset.card_biUnion hpw).symm
      _ ≤ X_min.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left))
  -- Auto-close `hshift(Ks_min, X_min)` and `T(Ks_min, X_min) = ∅`:
  by_cases hshift_min : (∀ K ∈ Ks_min, K.card / 2 ≤ X_min.card + 1) ∨
      (∃ K₁ ∈ Ks_min, 2 * (K₁.card / 2) ≤ (Ks_min.map (fun K => K.card / 2)).sum + X_min.card + 1 ∧
        ∀ K ∈ Ks_min, K ≠ K₁ → K.card / 2 ≤ X_min.card + 1)
  · exact shiftFam_vd_shift_close_of_wtop_le (by omega) hn hm hS hG hell hIH
      Ks_min hnd_min hdisj_min hKne_min hcomp_min he_del_min hW_le_min X_min he_X_min hshift_min
  · by_cases hT0_min : ∀ h ∈ Finset.Icc 1 D,
        layerW F h ≤ ((Ks_min.map wf).sum + X_min.card) +
          layerW (shiftFam n m (d + ((Ks_min.map wf).sum + X_min.card))
            (finsetAdd S (achievableSet Ks_min X_min)) 0) h
    · exact gap3_case0_close (by omega) hn hm hS hG hell hIH Ks_min hnd_min hdisj_min hKne_min
        hcomp_min X_min he_X_min hW_le_min hT0_min
    · push Not at hT0_min
      exact hcont Ks_min X_min hsub_min hnd_min hdisj_min hKne_min hlen_lt hW_le_min
        hmin_erase hX_card_ge hHdeg_min hXdeg_min he_X_min he_del_min hshift_min hT0_min

end Erdos561
