module

public import Erdos561.Gap3.Core.Gap3CaseIIMulti
public import Erdos561.Gap3.Leaf3.Gap3Leaf3BrB
public import Erdos561.Gap3.Leaf3.ChitNonempty

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

theorem gap3_leaf3_close
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hnot_no_hit : ¬ ∀ y ∈ achievableSet Ks X, y < a_top.length →
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False)
    (hNoSix : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
      ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
        bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  exact gap3_caseII_multi_K_dispatch hD hn hm hS hG hell hIH Ks hnd hdisj hK2 hcomp X he_X hWtop_2e
    (fun h_trap htm htg hEr =>
      gap3_leaf3_multi_K_dispatch hD hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X he_X ⟨h_trap, htm, htg⟩ hEr
        (fun hno => absurd hno hnot_no_hit)
        (fun hD4 h1_hit hWD_bd hsub => by
          by_cases hChit : ∃ h ∈ Finset.Icc 3 D,
              max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
                layerW F h
          · exact gap3_leaf3_d4_multi_K_Chit hD4 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
              Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd
              ⟨h_trap, htm, htg⟩ hEr hChit hNoSix
          · have hno_Chit : ∀ h ∈ Finset.Icc 3 D, layerW F h ≤
                max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) := by
              intro h hh; by_contra hgt; push Not at hgt; exact hChit ⟨h, hh, hgt⟩
            by_cases h2notT : layerW F 2 ≤
                ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
                  layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
                    (finsetAdd S (achievableSet Ks X)) 0) 2
            · exact gap3_leaf3_d4_multi_K_no2T_noChit hD4 hdeg hn hm hS hG hell hIH hmem haD hb2
                hnd hdisj hK2 hcomp he_del hWtop_2e hHdeg he_X h1_hit hWD_bd ⟨h_trap, htm, htg⟩
                hEr hno_Chit h2notT
            · push Not at h2notT
              rcases hsub with hC | h2n | ⟨hcb2_ge2, hbrB⟩
              · exact absurd hC hChit
              · exact absurd h2n (not_le.mpr h2notT)
              · exact gap3_leaf3_d4_multi_K_2inT_noChit_brB hD4 hn hm hS hG hell hIH a_top b_top
                  hmem haD hb2 hcb2_ge2 hbrB Ks hnd hdisj hK2 hcomp he_del hWtop_2e X he_X
                  h1_hit h2notT hno_Chit))

end Erdos561
