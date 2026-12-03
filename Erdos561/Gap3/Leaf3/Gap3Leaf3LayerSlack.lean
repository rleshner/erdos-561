module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3BoundarySelection

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- Across the Br2A and Mixed branches with one low layer and top width at least two,
the only remaining component boundary pattern is (4,2,0) at D=6. -/
theorem gap3_single_low_layer_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a b : List ℕ) (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hChit : ∃ h ∈ Icc 3 D, max (countGe a h + b.length - 1)
      (countGe a (h - 1) + countGe b 2 - 1) < layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hnuK : ∀ K ∈ Ks,
      matchingNum (inducedOn G K) = (K.card - 1) / 2) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (hJ : (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) = {D})
    (hexception : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
        ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
          bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0) (D+1)
  change 2 ≤ W at hW
  by_cases hsize : 3 ≤ W ∨ 4 ≤ Ks.length
  · exact gap3_single_low_layer_close hD hn hm hS hG hell hIH hnd hdisj hcomp heX
      (by change 1 ≤ W; omega) hE hsize hJ
  have hW2 : W = 2 := by omega
  have hlen : W ≤ Ks.length := Nat.le_of_mul_le_mul_left (hE.trans
    (two_mul_econst_le_D_mul_len G D Ks)) (by omega : 0 < D)
  by_cases htwo : Ks.length = 2
  · have hb0 (K) (hK : K ∈ Ks) : bdryDef G D K = 0 := by
      by_contra! hp
      have hs := gap3_top_width_le_length_erase_pos (by omega : 1 ≤ D) hK (by omega) hE
      change W ≤ (Ks.erase K).length at hs
      rw [List.length_erase_of_mem hK] at hs
      omega
    apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab haD hb2
      hChit Ks hnd hE hdisj hcomp hnuK Ks (List.Sublist.refl _)
      (by intro he; simp only [he, List.length_nil] at htwo; omega) (fun _ => by omega)
    · intro K hK; rw [hb0 K hK]; omega
    · exact hlen
  have hthree : Ks.length = 3 := by omega
  obtain ⟨A, hA, ha⟩ := exists_max_mem Ks (by intro h; simp only [h, List.length_nil] at hthree; omega)
    (fun K => K.card / 2)
  let L := Ks.erase A
  have hlenL : L.length = 2 := by dsimp only [L]; rw [List.length_erase_of_mem hA]; omega
  obtain ⟨B, hB, hb⟩ := exists_max_mem L (by intro h; simp only [h, List.length_nil] at hlenL; omega)
    (fun K => K.card / 2)
  have hB' : B ∈ Ks := List.mem_of_mem_erase hB
  let R := L.erase B
  have hlenR : R.length = 1 := by dsimp only [R]; rw [List.length_erase_of_mem hB]; omega
  obtain ⟨C, hR⟩ := List.length_eq_one_iff.mp hlenR
  have hCR : C ∈ R := hR ▸ List.mem_singleton_self _
  have hC : C ∈ Ks := List.mem_of_mem_erase (List.mem_of_mem_erase hCR)
  have hpA := List.perm_cons_erase hA
  have hpB := List.perm_cons_erase hB
  by_cases hpaid : W ≤ prefixCredit G D R
  · have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
      List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
    rw [hw] at hJ
    apply gap3_close_of_two_erased_prefixes (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX
      hA ha hB hb (by change 1 ≤ W; omega) hpaid
    intro h hh hl
    exact mem_singleton.mp (hJ ▸ mem_filter.mpr ⟨hh, hl⟩)
  have hrem : (D - bdryDef G D C) / 2 < 2 := by
    rw [hR] at hpaid
    simp only [prefixCredit, List.map_singleton, List.sum_singleton] at hpaid
    omega
  have hbCA := (hcomp C hC).hb_le
  have hparC := (hcomp C hC).hb_par
  have hbC : bdryDef G D C = D - 2 := by omega
  have hsum : prefixCredit G D Ks =
      (D - bdryDef G D A)/2 + (D - bdryDef G D B)/2 + (D - bdryDef G D C)/2 := by
    have sA : prefixCredit G D Ks = (D - bdryDef G D A)/2 + prefixCredit G D L :=
      (hpA.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    have sB : prefixCredit G D L = (D - bdryDef G D B)/2 + prefixCredit G D R :=
      (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    rw [sA, sB, hR]; simp only [prefixCredit, List.map_singleton, List.sum_singleton, add_assoc]
  have hE' : D * 2 ≤ 2 * prefixCredit G D Ks := hW2 ▸ hE
  have hAb := (hcomp A hA).hb_le
  have hBb := (hcomp B hB').hb_le
  have hAp := (hcomp A hA).hb_par
  have hBp := (hcomp B hB').hb_par
  have hbsum : bdryDef G D A + bdryDef G D B ≤ 2 := by omega
  have hAB : 3 * bdryDef G D A < D ∧ 3 * bdryDef G D B < D := by
    by_contra! hbad
    have hD6 : D = 6 := by omega
    have hbpat : (bdryDef G D A = 2 ∧ bdryDef G D B = 0) ∨
        (bdryDef G D B = 2 ∧ bdryDef G D A = 0) := by omega
    apply hexception
    refine ⟨hD6, hthree, hW2, C, hC, ?_⟩
    rcases hbpat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A, hA, B, hB', by omega, h1, h2⟩
    · exact ⟨B, hB', A, hA, by omega, h1, h2⟩
  apply gap3_chit_erase_exception_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab
    haD hb2 hChit Ks hnd hE hdisj hcomp hnuK (by omega) hC (by omega)
  intro K hK hne
  have hor := hpA.mem_iff.mp hK
  rcases List.mem_cons.mp hor with he | hk
  · simpa only [he] using hAB.1
  · have hor' := hpB.mem_iff.mp hk
    rcases List.mem_cons.mp hor' with he | hk'
    · simpa only [he] using hAB.2
    · change K ∈ R at hk'; rw [hR, List.mem_singleton] at hk'
      exact (hne hk').elim

/-- With at most two low layers at degree five, a failed edge bound requires
four components: one with boundary one and three with boundary three. -/
theorem gap3_five_boundary_profile_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a b : List ℕ) (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hChit : ∃ h ∈ Icc 3 D, max (countGe a h + b.length - 1)
      (countGe a (h - 1) + countGe b 2 - 1) < layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hnuK : ∀ K ∈ Ks,
      matchingNum (inducedOn G K) = (K.card - 1) / 2) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (h5 : D = 5)
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    let F := shiftFam n m d S 0
    let W := layerW F (D+1)
    let J := (Icc 1 D).filter (fun h => layerW F h <
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    J.card ≤ 2 → W = 2 ∧ Ks.length = 4 ∧ J.card = 2 ∧
      (Ks.filter (fun K => decide (bdryDef G D K = 1))).length = 1 ∧
      ∀ K ∈ Ks, bdryDef G D K = 1 ∨ bdryDef G D K = 3 := by
  subst h5
  intro F W J hj
  have hb (K) (hK : K ∈ Ks) : bdryDef G 5 K = 1 ∨ bdryDef G 5 K = 3 := by
    have hl := (hcomp K hK).hb_le
    have hp := (hcomp K hK).hb_par
    omega
  let S1 := Ks.filter (fun K => decide (bdryDef G 5 K = 1))
  have hcredit (L : List (Finset (Fin N))) (hL : ∀ C ∈ L, C ∈ Ks) :
      prefixCredit G 5 L = L.length + (L.filter (fun K => decide (bdryDef G 5 K = 1))).length := by
    induction L with
    | nil => rfl
    | cons C L ih =>
      have hi := ih (fun K hK => hL K (List.mem_cons_of_mem _ hK))
      have hC := hb C (hL C (List.mem_cons_self ..))
      change (5 - bdryDef G 5 C) / 2 + prefixCredit G 5 L = _
      rcases hC with hval | hval <;>
        simp only [List.filter_cons, hval, decide_true, decide_false, Bool.false_eq_true,
          if_true, if_false, List.length_cons, Nat.reduceSub, Nat.reduceDiv, Nat.reduceEqDiff] <;> omega
  have he : prefixCredit G 5 Ks = Ks.length + S1.length := hcredit Ks (fun _ h => h)
  change 2 ≤ W at hW
  have hsmall : S1.length < W := by
    by_contra! hlen
    have htwo : 2 ≤ S1.length := hW.trans hlen
    apply hfail
    apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH
      a b hab haD hb2 hChit Ks hnd hE hdisj hcomp hnuK S1 List.filter_sublist
      (List.length_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) htwo)) (fun _ => htwo)
    · intro C hC
      have h1 := of_decide_eq_true (List.mem_filter.mp hC).2
      change bdryDef G 5 C = 1 at h1
      omega
    · exact hlen
  have hcount := gap3_count_low_layers hD hn hm hS hG hell hIH hnd hdisj hcomp heX
    (show 1 ≤ W by omega) hfail (Ks.length - W)
  have hq : Ks.length ≤ W + J.card := by
    by_cases hle : W ≤ Ks.length
    · have hh := hcount (Or.inl (by change W + (Ks.length - W) ≤ Ks.length; omega))
      change Ks.length - W ≤ J.card at hh
      omega
    · omega
  change 5 * W ≤ 2 * prefixCredit G 5 Ks at hE
  rw [he] at hE
  exact ⟨by omega, by omega, by omega, by change S1.length = 1; omega, hb⟩

/-- The final layer pays the excess of one earlier trapped layer. -/
theorem gap3_single_trap_slack_close
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) {h0 M : ℕ} :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let E := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let F := shiftFam n m d S 0
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    1 ≤ Δ → layerW F (D+1) ≤ E → h0 ∈ Icc 1 D → h0 ≠ D →
    (∀ h ∈ Icc 1 D, h ≠ h0 → layerW F h ≤ Δ + layerW F' h) →
    layerW F h0 ≤ Δ + M → layerW F D + M ≤ Δ → targetLFam F ≤ G.edgeSet.ncard := by
  intro Δ E F F' hΔpos hbudget hh0 hne hgood hpeak hlast
  apply multi_K_sum_drop_IH_close hD hn hm hS hG hell hIH hnd hdisj (fun _ h => h) hcomp heX hΔpos
  change targetLFam F ≤ D*Δ + E + targetLFam F'
  have hper (h : ℕ) (hh : h ∈ Icc 1 D) :
      layerW F h + (if h = D then M else 0) ≤
        (Δ + layerW F' h) + (if h = h0 then M else 0) := by
    by_cases he : h = D
    · subst h
      simp only [ite_true, if_neg (Ne.symm hne), add_zero]
      exact hlast.trans (Nat.le_add_right ..)
    by_cases he0 : h = h0
    · subst h
      simp only [if_neg he, add_zero, ite_true]
      omega
    simp only [if_neg he, if_neg he0, add_zero]
    exact hgood h hh he0
  have hs := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at hs
  have hDm : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega,le_rfl⟩
  simp only [Finset.sum_ite_eq',hDm,hh0,if_true] at hs
  have hp := sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d+Δ) (finsetAdd S (achievableSet Ks X)) 0) D
  change (∑ h ∈ Icc 1 D, layerW F' h) ≤ targetLFam F' at hp
  have hsum := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [Finset.sum_Icc_succ_top (by omega)] at hsum
  change targetLFam F = (∑ h ∈ Icc 1 D, layerW F h) + layerW F (D+1) at hsum
  omega

/-- With at least two spare components, an isolated trapped height is paid
for by the last layer of the full extraction. -/
theorem gap3_lone_trap_close {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D Ks)
    (hlen : layerW (shiftFam n m d S 0) (D+1) + 2 ≤ Ks.length)
    {h0 : ℕ} (hh : h0 ∈ Icc 1 D) (hne : h0 ≠ D) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    (∀ j ∈ Icc 1 D, j ≠ h0 → layerW F j ≤ Δ + layerW F' j) →
    Δ + layerW F' h0 < layerW F h0 → targetLFam F ≤ G.edgeSet.ncard := by
  intro F Δ F' hgood htrap
  have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  obtain ⟨A, hA, hmax⟩ := exists_max_mem Ks (by intro he; rw [he] at hlen; simp only [List.length_nil] at hlen; omega)
    (fun K => K.card / 2)
  let w := A.card / 2
  have hsplit : Δ = w + ((Ks.erase A).map (fun K => (K.card - 1) / 2)).sum + X.card := by
    have he := ((List.perm_cons_erase hA).map (fun K => (K.card - 1) / 2)).sum_eq
    simp only [List.map_cons, List.sum_cons] at he
    have hwA := oddDegDComp_card_eq (hcomp A hA)
    dsimp only [Δ,w]
    omega
  have hpeak : layerW F h0 ≤ Δ + w := by
    by_contra! hhigh
    have htrap' := htrap
    dsimp only [F', Δ] at htrap'
    rw [hw] at htrap'
    obtain ⟨B,hB,hlarge⟩ := component_weight_of_trapped_layer hn hm hS Ks hnd X (mem_Icc.mp hh).1
      (g := w) (by dsimp only [Δ] at hhigh; rwa [hw] at hhigh) htrap'
    have hbw : B.card / 2 ≤ w := hmax B hB
    omega
  by_contra hfail
  have hsmall := gap3_last_width_lt_erased hD hn hm hS hG hell hIH hnd hdisj hcomp heX hW hfail hA hlen
  have hΔ : 1 ≤ Δ := by dsimp only [w] at hsplit; omega
  apply hfail
  apply gap3_single_trap_slack_close (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX
    hΔ hE hh hne hgood hpeak
  change layerW (shiftFam n m d S 0) D + w ≤ Δ
  omega

/-- At degree five the common high-width entry of Leaf 3 closes before the
mixed and Br2A branches separate. -/
theorem gap3_degree_five_no2T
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
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (_hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (_he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (_hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (_h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (_hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (_hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (_h2_not_T : layerW (shiftFam n m d S 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2)
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (h5 : D = 5) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  let W := layerW F (D+1)
  let J := (Icc 1 D).filter (fun h => layerW F h < Δ)
  change Δ + W ≤ layerW F h_min at hWhmin_ge
  have hmin := mem_Icc.mp hhmin_I
  have hJsub : J ⊆ Icc 4 5 := by
    intro h hh
    obtain ⟨hhD, hlt⟩ := Finset.mem_filter.mp hh
    have hhi := (mem_Icc.mp hhD).2
    have hn : ¬ h ≤ h_min := fun he => by
      have hi := layerW_antitone_h F he
      omega
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hjcard : J.card ≤ 2 := (card_le_card hJsub).trans (by decide)
  by_contra hfail
  obtain ⟨hwidth,hq,hjc,_,_⟩ := gap3_five_boundary_profile_of_caseII dispatch hD hdeg hn hm hS hG hell
    hnu hIH a_top b_top hmem haD hb2 hChit Ks hnd hdisj hcomp hnuK he_X hW2 hWtop_2e h5 hfail hjcard
  have hJeq := Finset.eq_of_subset_of_card_le hJsub (show (Icc 4 5).card ≤ J.card by
    change J.card = 2 at hjc; rw [hjc]; decide)
  have hfour : 4 ∈ J := hJeq ▸ (show 4 ∈ Icc 4 5 by decide)
  have h4 : layerW F 4 < Δ := (Finset.mem_filter.mp hfour).2
  have hm3 : h_min = 3 := by
    by_contra hn3
    have hi := layerW_antitone_h F (show 4 ≤ h_min by omega)
    omega
  have hE : W ≤ prefixCredit G D Ks := by
    change D * W ≤ 2 * prefixCredit G D Ks at hWtop_2e
    rw [h5] at hWtop_2e ⊢
    omega
  apply hfail
  apply gap3_lone_trap_close hD hn hm hS hG hell hIH hnd hdisj hcomp he_X
    ((by decide : 1 ≤ 2).trans hW2) hE (by rw [hwidth, hq]) (h0 := h_min)
    (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) _ hhmin_lt
  intro j hj hjne
  by_cases hjl : j < h_min
  · exact hlo_drop j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
  have hi := layerW_antitone_h F (show 4 ≤ j by omega)
  exact (hi.trans h4.le).trans (Nat.le_add_right _ _)

end Erdos561
