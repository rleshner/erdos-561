module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD5
public import Erdos561.Gap2.CaseII
public import Erdos561.Gap2.CaseIK0.Gap2CaseIIK0Dispatch
import all Erdos561.Gap3.Leaf3.Gap3Leaf3ChitMinK

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- Routes any eligible small-boundary collection whose cardinality covers the top width. -/
theorem gap3_small_boundary_budget_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hne : Ks ≠ []) (hposKs : 1 ≤ (Ks.map (bdryDef G D)).sum → 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hb : ∀ K ∈ Ks, 3 * bdryDef G D K < D)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hsize : layerW (shiftFam n m d S 0) (D + 1) ≤ Ks.length)
    (X : Finset (Fin N))
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1 : ∃ y ∈ achievableSet Ks X, y < a.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b.length)
    (hT : ∃ h ∈ Finset.Icc 1 D, ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h < layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  classical
  let F := shiftFam n m d S 0
  let W := layerW F (D + 1)
  have hF : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hlen : 1 ≤ Ks.length := List.length_pos_iff.mpr hne
  have hsmall (K) (hK : K ∈ Ks) : SmallBdryComp G D 3 K := ⟨hcomp K hK, hb K hK⟩
  have hcount (L : List (Finset (Fin N))) : L.length ≤ (L.map (fun K => max 1 (bdryDef G D K))).sum := by
    induction L with
    | nil => rfl
    | cons K L ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hbudget := hsize.trans (hcount Ks)
  have hbds := smallBdryComp_Ks_sum_bounds hD (by decide : 3 ≤ 3) Ks hsmall
  have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have huntrap := layerW_one_untrapped_of_h1_hit hn hm hS hab hnd hcomp h1
  have hlt := targetLFam_shiftFam_extract_lt (by omega : 3 ≤ D) hn hm hS hell hnd hcomp
    (X := X) (by omega)
  rw [hw] at huntrap hT hlt he_del
  let c : CaseIICtx :=
    { N, D, L_bound := targetLFam F, α := 3, β := D - 3, need := W,
      hD5 := hD, hα3 := le_rfl, hβ2 := by omega, hsum := by omega,
      G, hdegG := hdeg, n, m, hn, hm, d, k := 0, S, hS, hG, hIH, Ks, hnd, hdisj,
      hne,
      hcomp := hsmall, X, hdegH,
      he_tot := by rw [Nat.mul_add]; omega,
      hF'_lt := hlt,
      hFsub_lt := fun _ hFs hLe hArr => targetLFam_lt_of_deg_lt_ell (by omega) hdegH hF hFs hArr hell hLe,
      hneed_bdry := hbudget, hWD1 := hbudget, h1_untrapped := huntrap,
      hT_ne := by
        obtain ⟨h, hh, hbad⟩ := hT
        obtain ⟨hpos, hD'⟩ := Finset.mem_Icc.mp hh
        have hne : h ≠ 1 := fun hEq => by subst h; omega
        exact ⟨h, mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hD'⟩, hbad⟩⟩ }
  obtain ⟨a', b', hm', hsum', ha2', _, hb2', _, _, htau'⟩ :=
    exists_top_layer_achiever_fam (by omega : 3 ≤ D) hF hG hell hdeg
  by_cases shape : D=5 → Ks.length=3 → W=3 →
      ∃ A B, (A,B)∈F ∧ ((0<countGe A 5 ∧ 0<countGe B 2) ∨ (0<countGe A 2 ∧ 0<countGe B 5))
  swap
  · push Not at shape
    obtain ⟨five,_,_,no⟩ := shape
    have pos (l : List ℕ) (valid : IsValidSeq l) (i : ℕ)
        (le : i≤l[0]'(isValidSeq_length_pos valid)) : 0<countGe l i := by
      cases l with
      | nil => exact False.elim (valid.1 rfl)
      | cons head tail =>
        change i≤head at le
        simp [countGe, le]
    have left : 3≤a'[0]'(isValidSeq_length_pos (hF _ hm').1) := by
      by_contra! small
      exact (Nat.not_lt_of_ge ((no a' b' hm').2 (pos a' (hF _ hm').1 _ ha2')))
        (pos b' (hF _ hm').2 _ (by omega))
    have right : 3≤b'[0]'(isValidSeq_length_pos (hF _ hm').2) := by
      by_contra! small
      exact (Nat.not_lt_of_ge ((no a' b' hm').1 (pos a' (hF _ hm').1 _ (by omega))))
        (pos b' (hF _ hm').2 _ hb2')
    exact pureBranchI_residual_shift_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH
      a' b' hm' left right hsum' htau'
  have htop : CaseIITopData c :=
    { hk0 := rfl, hell, hnu, hL_eq := rfl, hneed_eq := rfl,
      hb_pos_Ks2 := hposKs,
      hbdry_bonus := fun K hK => by
        change bdryDef G D K ≤ (Ks.map (fun C => (D - bdryDef G D C) / 2)).sum - W
        change K ∈ Ks at hK
        have hmem := List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun C => max 1 (bdryDef G D C)) hK)
        exact Nat.le_sub_of_add_le ((Nat.add_le_add ((le_max_right 1 _).trans hmem) hsize).trans hbds.1),
      hbdry3 := fun K hK => by have := hb K hK; change 3 * bdryDef G D K ≤ D - 1; omega,
      hbdry7 := fun K hK h7 => by
        have := hb K hK
        have := (hcomp K hK).hb_par
        change D ≤ 7 at h7
        change bdryDef G D K ≤ 1
        omega,
      hfive_pair := shape,
      hneed_count := fun _ _ => Or.inl hsize,
      hneed_omit := fun K hK two => by
        change K∈Ks at hK
        change 2≤Ks.length at two
        change W ≤ ((Ks.erase K).map (fun J => (D-bdryDef G D J)/2)).sum
        have len := List.length_erase_of_mem hK
        have charge := hcount (Ks.erase K)
        have credit := (smallBdryComp_Ks_sum_bounds hD (by decide : 3≤3) (Ks.erase K)
          (fun J mem => hsmall J (List.mem_of_mem_erase mem))).1
        change W≤Ks.length at hsize
        omega,
      hsum_bd := hbds.1,
      hex_top := ⟨a', b', hm', ha2', hb2', hsum', htau'⟩ }
  rw [targetLFam_eq_sum_layerW_D hF hell, Finset.sum_Icc_succ_top (by omega)]
  exact dispatch c htop

/-- Select any sublist with enough small-boundary components, then recompute its degree cover. -/
theorem gap3_chit_small_sublist_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hdisj : Ks.Pairwise Disjoint) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (L : List (Finset (Fin N))) (hsub : L.Sublist Ks) (hne : L ≠ [])
    (hposL : 1 ≤ (L.map (bdryDef G D)).sum → 2 ≤ L.length)
    (hb : ∀ K ∈ L, 3 * bdryDef G D K < D)
    (hsize : layerW (shiftFam n m d S 0) (D + 1) ≤ L.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hndL := hnd.sublist hsub
  have hdisjL := hdisj.sublist hsub
  have hcompL : ∀ K ∈ L, OddDegDComp G D K := fun K hK => hcomp K (hsub.subset hK)
  have hnuL : ∀ K ∈ L, matchingNum (inducedOn G K) = (K.card - 1) / 2 :=
    fun K hK => hnuK K (hsub.subset hK)
  have hLsub : L.toFinset ⊆ Ks.toFinset := fun _ h => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp h))
  have hsmall : ∀ K ∈ L, SmallBdryComp G D 3 K := fun K hK => ⟨hcompL K hK, hb K hK⟩
  have hbds := (smallBdryComp_Ks_sum_bounds hD (by decide : 3 ≤ 3) L hsmall).1
  have hpay : layerW (shiftFam n m d S 0) (D + 1) ≤ (L.map (fun K => (D - bdryDef G D K) / 2)).sum :=
    hsize.trans ((Nat.le_add_left _ _).trans hbds)
  obtain ⟨X, hdegX, _, heX⟩ := greedy_deg_extract (delIntEdgesList G L) D (by omega)
  have heL := delIntEdgesList_edges_oddDegD G L hdisjL hcompL
  let F := shiftFam n m d S 0
  let Δ := (L.map (fun K => (K.card - 1) / 2)).sum + X.card
  let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet L X)) 0
  by_cases hz : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_case0_close (by omega) hn hm hS hG hell hIH L hndL hdisjL hne hcompL X heX hpay hz
  push Not at hz
  by_cases hhit : ∃ y ∈ achievableSet L X, y < a_top.length ∧ Δ - y < b_top.length
  · exact gap3_small_boundary_budget_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH hmem L hndL
      hdisjL hne hposL hcompL hb heL hsize X hdegX heX hhit hz
  have hr : Ks.length - L.length ≤ X.card := by
    let Drop := Ks.toFinset \ L.toFinset
    have hDrop_card : Drop.card = Ks.length - L.length := by
      have hs := Finset.card_sdiff_add_card_eq_card hLsub
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hndL] at hs
      dsimp only [Drop]; omega
    have hper : ∀ K ∈ Drop, 1 ≤ (X ∩ K).card := fun K hK => by
      have hKin : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hK).1
      have hKnot : K ∉ L := fun hm => (Finset.mem_sdiff.mp hK).2 (List.mem_toFinset.mpr hm)
      exact Finset.card_pos.mpr (dropped_comp_hits_X_min (by omega) hdisj hsub hcomp hKin hKnot hdegX)
    have hpw : (Drop : Set (Finset (Fin N))).PairwiseDisjoint (fun K => X ∩ K) := by
      intro K₁ h1 K₂ h2 hne
      have hd : Disjoint K₁ K₂ := hdisj.forall
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h2).1) hne
      exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
    calc Ks.length - L.length
        = ∑ _ ∈ Drop, 1 := by simp [hDrop_card]
      _ ≤ ∑ K ∈ Drop, (X ∩ K).card := Finset.sum_le_sum hper
      _ = (Drop.biUnion (fun K => X ∩ K)).card := (Finset.card_biUnion hpw).symm
      _ ≤ X.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left))
  exact gap3_leaf3_minK_case1_close (by omega) hn hm hS hG hell hnu a_top b_top hmem haD hb2 hChit
    Ks hnd hWtop_2e L X hsub hndL hdisjL hcompL hnuL hpay hr heL heX
    (fun y hy hya hyb => hhit ⟨y, hy, hya, hyb⟩)

/-- A positive boundary saves a whole component in the integer bound on the top width. -/
theorem gap3_top_width_le_length_erase_pos {N D W : ℕ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hb : 1 ≤ bdryDef G D K)
    (hW : D * W ≤ 2 * (Ks.map (fun C => (D - bdryDef G D C) / 2)).sum) :
    W ≤ (Ks.erase K).length := by
  let ef := fun C => (D - bdryDef G D C) / 2
  have he : (Ks.map ef).sum = ef K + ((Ks.erase K).map ef).sum := by
    simpa only [List.map_cons, List.sum_cons] using ((List.perm_cons_erase hK).map ef).sum_eq
  change D * W ≤ 2 * (Ks.map ef).sum at hW
  rw [he, Nat.mul_add] at hW
  have hrest := two_mul_econst_le_D_mul_len G D (Ks.erase K)
  change 2 * ((Ks.erase K).map ef).sum ≤ _ at hrest
  have hs : 2 * ef K < D := by dsimp only [ef]; omega
  have hstrict : D * W < D * ((Ks.erase K).length + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hstrict)

/-- With at least three components, one exceptional positive boundary can be omitted at every top width. -/
theorem gap3_chit_erase_exception_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hdisj : Ks.Pairwise Disjoint) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hlen : 3 ≤ Ks.length) {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hpos : 1 ≤ bdryDef G D K) (hsmall : ∀ C ∈ Ks, C ≠ K → 3 * bdryDef G D C < D) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have htwo : 2 ≤ (Ks.erase K).length := by rw [List.length_erase_of_mem hK]; omega
  have hcount := gap3_top_width_le_length_erase_pos (by omega : 1 ≤ D) hK hpos hWtop_2e
  apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
    haD hb2 hChit Ks hnd hWtop_2e hdisj hcomp hnuK (Ks.erase K) (List.erase_sublist ..)
    (List.length_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) htwo)) (fun _ => htwo)
  · intro C hC
    exact hsmall C (List.mem_of_mem_erase hC) (hnd.mem_erase_iff.mp hC).1
  · exact hcount

end Erdos561
