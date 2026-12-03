module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TMixedClose
public import Erdos561.Gap3.Leaf3.Gap3MixedTransitionBlocks
public import Erdos561.Gap3.Leaf3.Gap3MixedFunding
public import Erdos561.Gap3.Leaf3.Gap3MixedTerminalRows
public import Erdos561.Gap3.Leaf3.Gap3MixedPureTerminal
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

set_option linter.unusedVariables false in
/-- Closes `h_min ∈ C_hit` in `2 ∉ T(Ks)` when `5 ≤ D` and `¬ hu1_big`. -/
lemma chit_d5_hmin_chit_mixed_close {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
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
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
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
    (hChit_min : max (countGe a_top h_min + b_top.length - 1)
      (countGe a_top (h_min - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h_min)
    {Us : ℕ → Finset (Fin N)}
    (hUtop : Us D = ∅)
    (hUmono : ∀ v ∈ Finset.Icc 2 (D - 1), Us (v + 1) ⊆ Us v)
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUe_raw : ∀ h₀ ∈ Finset.Icc 2 (D - 1),
      (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₀)).edgeSet.ncard ≤
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hUe_Flow : ∀ h₀ ∈ Finset.Icc 2 (D - 1),
      (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
        (∑ h ∈ Finset.Icc 1 D,
          (layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) h - (Us h₀).card)) ≤
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hnot_close : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + 1 ≤
      (∑ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
        (layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))) +
      layerW (shiftFam n m d S 0) D + layerW (shiftFam n m d S 0) (D + 1))
    (hA_lb : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + X.card + 2 ≤
      (∑ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
        (layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))) +
      layerW (shiftFam n m d S 0) (D + 1))
    (hnot_u1 : ¬ ∀ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
      layerW (shiftFam n m d S 0) h + 1 ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card ∨
      ∃ x ∈ S, ∃ W_blue : ℕ,
        (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
        K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
        K_max.card / 2 ≤ W_blue ∧
        (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
        layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
          (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue))
    (hJmulti : (Finset.Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≠ {D}) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  clear hEr hHdeg hnuK hUtop hUmono hUdeg hUe_raw hUe_Flow hA_lb hnot_u1
  let F := shiftFam n m d S 0
  let R := layerW F
  let W := R (D + 1)
  let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  let c := h_min
  change 2 ≤ W at hW2
  change D * W ≤ 2 * prefixCredit G D Ks at hWtop_2e
  change c ∈ Icc 3 (D - 1) at hhmin_I
  have hc := mem_Icc.mp hhmin_I
  change Δ + W ≤ R c at hWhmin_ge
  change max (countGe a_top c + b_top.length - 1) (countGe a_top (c - 1) + countGe b_top 2 - 1) < R c at hChit_min
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a_top := (val _ hmem).1
  have hb : IsValidSeq b_top := (val _ hmem).2
  have hred : 0 < countGe a_top D := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hblue : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hD3 : 3 ≤ D := by clear * - hD; omega
  have layers := shiftFam_layerW_upper_k0 hD3 hn hm hS hmem haD hb2
  have htop := layers.2.2.2
  change countGe a_top D + countGe b_top 2 - 1 ≤ W at htop
  by_cases hwide : D - 1 ≤ W
  · exact mixed_wide_top_close hD hn hm hS hG hell hIH hnd hdisj hcomp he_X hWtop_2e hwide
  have hsec (h : ℕ) (hh : 4 ≤ h) : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ b_top.length :=
    mixed_secondary_le_length hD hdeg ha hb (hG _ hmem)
      (w1_matching_at_anchor val layers.1 hnu) hred (by clear * - htop hred hwide; omega) hh
  by_cases hsplit : 7 ≤ D ∨ W = 2
  swap
  · exact mixed_wide_low_degree_close hD (by clear * - hsplit; omega) hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp hKm hKmax he_del he_X hhmin_I (by change 3 ≤ W; clear * - hsplit hW2; omega) hWtop_2e
      hlo_drop hhmin_lt hWhmin_ge hJmulti
  -- A row above both anchor endpoints either closes the transition case
  -- immediately or supplies a_top pure blue witness.
  by_contra hfail
  have pure (h) (hi : h ∈ Icc 3 D)
      (hex : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) < R h) :
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧ 0 < countGe (m.drop (d - x)) h ∧
        R h = (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    obtain hy | ⟨x₀, hx₀, hax, hbx, htr, h4, hlarge, hwidth⟩ :=
      mixed_rows_exception_shape hD3 hdeg hn hm hS hG hnu hmem haD hb2 hi hex
    · exact hy
    exact (hfail (gap3_mixed_transition_close hD hdeg hn hm hS hG hell hnu hIH hmem haD hb2 hW2
      hnd hdisj hcomp hWtop_2e he_X (Δ := Δ) rfl hc.1 hlo_drop hsec hx₀ hax hbx
      (mem_Icc.mpr ⟨h4, (mem_Icc.mp hi).2⟩) hlarge hwidth htr)).elim
  obtain ⟨y, hy, hyp, hyc, hywidth⟩ := pure c (mem_Icc.mpr ⟨hc.1, by clear * - hc; omega⟩) hChit_min
  obtain ⟨_, x₀, hx₀, k, hk, hax, hbx⟩ := mem_shiftFam_iff.mp hmem
  have hk0 : k = 0 := by clear * - hk; omega
  subst k
  rw [dropSeqIter_zero (fun i hi => hn.2.1 i (List.mem_of_mem_drop hi))] at hax
  rw [Nat.sub_zero, dropSeqIter_zero (fun i hi => hm.2.1 i (List.mem_of_mem_drop hi))] at hbx
  have hblueC {x : ℕ} (hx : x ∈ S) (hp : (n.drop x, m.drop (d - x)) ∈ F)
      (hq : 0 < countGe (m.drop (d - x)) c) :
      R c = (n.drop x).length + countGe (m.drop (d - x)) c - 1 := by
    rw [hywidth, mixed_blue_width_invariant hm (hS _ hy) (hS _ hx)
      (isValidSeq_length_pos (val _ hyp).1) (isValidSeq_length_pos (val _ hp).1) hyc hq]
  have hlong {x : ℕ} (hx : x ∈ S) (hp : (n.drop x, m.drop (d - x)) ∈ F)
      (hq : 0 < countGe (m.drop (d - x)) c) : Δ < 2 * (n.drop x).length := by
    have hmxy := mixed_pair_matching hD3 hn hm hS hnu hmem haD hb2 hx₀ hx hax hbx hp
    exact mixed_pure_forces_long hD3 hdeg hn hm hS hG hy hx hyp hp hmxy hc.1 hyc hq (by clear * - hywidth hWhmin_ge hW2; omega)
  -- Keep both blocks. The lighter one preserves wide rows, and the block
  -- with the extra top credit can pay for the terminal row.
  obtain ⟨P, Q, hPQ, hcreditP, hcreditQ⟩ := mixed_split_double_credit hD hW2 hWtop_2e hsplit
  have hsP : P.Sublist Ks := by
    rcases hPQ with he | he
    · rw [he]; exact List.sublist_append_left ..
    · rw [he]; exact List.sublist_append_right ..
  have hsQ : Q.Sublist Ks := by
    rcases hPQ with he | he
    · rw [he]; exact List.sublist_append_right ..
    · rw [he]; exact List.sublist_append_left ..
  have hweights : (Ks.map (fun K => (K.card - 1) / 2)).sum = prefixMass Ks :=
    congrArg List.sum (List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hmasses : prefixMass P + prefixMass Q + X.card = Δ := by
    dsimp only [Δ]; rw [hweights]; rcases hPQ with he | he <;> simp [he, prefixMass, add_comm]
  obtain ⟨B, hB, hcredit, hlight⟩ : ∃ B : List (Finset (Fin N)), B.Sublist Ks ∧
      W ≤ prefixCredit G D B ∧ prefixMass B = min (prefixMass P) (prefixMass Q) := by
    rcases le_total (prefixMass P) (prefixMass Q) with h | h
    · exact ⟨P, hsP, hcreditP, (min_eq_left h).symm⟩
    · exact ⟨Q, hsQ, by clear * - hcreditQ hW2; omega, (min_eq_right h).symm⟩
  have hne : B ≠ [] := by intro hn; simp [hn, prefixCredit] at hcredit; clear * - hcredit hW2; omega
  have hhalf : 2 * prefixMass B ≤ Δ := by clear * - hlight hmasses; omega
  have hhclose := gap3_mixed_half_endpoint_close hD3 hn hm hS hG hell hIH hmem hred
    hnd hdisj hcomp hB hne hcredit hhalf (show Δ ≤ R c by clear * - hWhmin_ge; omega)
  by_cases ht : prefixMass B < b_top.length
  · apply hfail
    apply hhclose
    intro h hi
    have hgt : c < h := (mem_Icc.mp hi).1
    have hhi := mem_Icc.mp hi
    by_cases he : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) < R h
    · obtain ⟨x, hx, hp, hq, hw⟩ := pure h (mem_Icc.mpr ⟨by clear * - hgt hc; omega, hhi.2⟩) he
      have hl := hlong hx hp (hq.trans_le (ns_countGe_antitone _ hgt.le))
      exact Or.inl ⟨_, _, hp, by clear * - hhalf hl; omega, hq, hw.le⟩
    · right
      have hsecond := hsec h (by clear * - hc hgt; omega)
      have hpositive := hred.trans_le (ns_countGe_antitone _ hhi.2)
      exact ⟨ht, by change R h ≤ countGe a_top h + b_top.length - 1; clear * - he hpositive hsecond; omega⟩
  have htΔ : 2 * b_top.length ≤ Δ := by clear * - hhalf ht; omega
  let anchor (h : ℕ) : ℕ := max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1)
  have common {x j : ℕ} (hx : x ∈ S) (hp : (n.drop x, m.drop (d - x)) ∈ F)
      (hqj : 0 < countGe (m.drop (d - x)) j) (hjd : j ≤ D) :
      ∀ h ∈ Icc c j, 0 < countGe (m.drop (d - x)) h ∧
        R h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    intro h hi
    obtain ⟨hch, hhj⟩ := mem_Icc.mp hi
    have hq := hqj.trans_le (ns_countGe_antitone _ hhj)
    have hqc := hq.trans_le (ns_countGe_antitone _ hch)
    have hw := hblueC hx hp hqc
    refine ⟨hq, ?_⟩
    by_cases heq : h = c
    · simpa [heq] using hw.le
    obtain hbound | hbad := le_or_gt (R h) (anchor h)
    · have he := mixed_short_anchor_bound hD3 hdeg hn hm hS hG hnu hmem haD hb2
        hax hbx hx hp hc.1 (h := h) (by clear * - hch heq hc; omega) htΔ (by clear * - htop hred hw hWhmin_ge; omega) hqc
      change anchor h ≤ (n.drop x).length at he
      clear * - hbound he hq
      omega
    · obtain ⟨x', hx', hp', hq', hw'⟩ := pure h (mem_Icc.mpr ⟨by clear * - hch hc; omega, hhj.trans hjd⟩) hbad
      rw [hw', mixed_blue_width_invariant hm (hS _ hx') (hS _ hx)
        (isValidSeq_length_pos (val _ hp').1) (isValidSeq_length_pos (val _ hp).1) hq' hq]
  have hcredit2 : 2 * W ≤ prefixCredit G D Ks := by
    have hmult := Nat.mul_le_mul_right W (show 4 ≤ D by clear * - hD; omega)
    clear * - hmult hWtop_2e
    omega
  -- Test the two terminal rows. A blue witness there realizes the whole
  -- pure prefix. If both rows use the anchor, combine their unused credit.
  by_cases hDanchor : R D ≤ anchor D
  swap
  · obtain ⟨x, hx, hp, hq, hw⟩ := pure D (mem_Icc.mpr ⟨hD3, le_rfl⟩) (lt_of_not_ge hDanchor)
    have hl := hlong hx hp (hq.trans_le (ns_countGe_antitone _ (show c ≤ D by clear * - hc; omega)))
    apply hfail
    apply hhclose
    intro h hi
    have hgt : c < h := (mem_Icc.mp hi).1
    obtain ⟨hq, hw⟩ := common hx hp hq le_rfl h (mem_Icc.mpr ⟨hgt.le, (mem_Icc.mp hi).2⟩)
    exact Or.inl ⟨_, _, hp, by clear * - hhalf hl; omega, hq, hw⟩
  have hlast : R D ≤ b_top.length + W - 1 := by
    dsimp only [anchor] at hDanchor
    have hs := hsec D (by clear * - hD; omega)
    clear * - hs htop hblue hDanchor hW2
    omega
  by_cases hpen : R (D - 1) ≤ anchor (D - 1)
  swap
  · obtain ⟨x, hx, hp, hq, hw⟩ := pure (D - 1) (mem_Icc.mpr ⟨by clear * - hD; omega, Nat.sub_le _ _⟩) (lt_of_not_ge hpen)
    have hrows := common hx hp hq (Nat.sub_le _ _)
    obtain ⟨hqc, hwc⟩ := hrows c (mem_Icc.mpr ⟨le_rfl, hc.2⟩)
    have hshort := mixed_pure_trap_red_le hn hm hS hp hnd hcomp (X := X) (by clear * - hc; omega : 1 ≤ c) hqc hwc hhmin_lt
    apply hfail
    apply mixed_pure_terminal_close hD3 hdeg hn hm hS hG hell hnu hIH hmem haD hb2
      hx₀ hax hbx hx hp (hnd.sublist hsQ) (hdisj.sublist hsQ) (fun K hK => hcomp K (hsQ.subset hK))
      hc.1 hc.2 hshort (by clear * - ht hlight; omega) (by change b_top.length + prefixMass Q ≤ Δ; clear * - ht hlight hmasses; omega)
      hWhmin_ge hrows hcreditQ hlast hcredit2
    exact (Nat.add_le_add_right (Nat.le_add_right (Δ + prefixCredit G D Ks) _) 1).trans hnot_close
  have hcd : c ≤ D - 2 := by
    by_contra! hn
    apply hJmulti
    ext h
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨_, hh⟩, hlo⟩
      change R h < Δ at hlo
      by_contra! hne
      have hanti := layerW_antitone_h F (show h ≤ c by clear * - hn hne hh; omega)
      change R c ≤ R h at hanti
      clear * - hanti hlo hWhmin_ge
      omega
    · intro heq
      subst h
      change (1 ≤ D ∧ D ≤ D) ∧ R D < Δ
      change R D + X.card + 1 ≤ Δ at hWD_bd
      clear * - hD hWD_bd
      omega
  apply hfail
  apply mixed_small_anchor_two_terminal_close hD hdeg hn hm hS hG hell hIH hnu hmem haD hb2
    hnd hdisj hcomp he_X hc.1 hcd htΔ hhmin_lt hlo_drop
  · intro h hi hbig
    change Δ < R h at hbig
    have hi' := mem_Icc.mp hi
    have hexc : anchor h < R h := by
      by_cases heq : h = c
      · simpa [heq, anchor] using hChit_min
      have hs := hsec h (by clear * - hc hi' heq; omega)
      have ha3 := ns_countGe_antitone a_top (show 3 ≤ h by clear * - hc hi'; omega)
      have ht3 := gap3_mixed_blue_tail hD3 hdeg hb ha (arrows_symm (hG _ hmem))
        (w1_matching_at_anchor val layers.1 hnu) {3} (by simp)
      simp at ht3
      dsimp only [anchor]; clear * - ht3 ha3 hs htΔ hbig; omega
    obtain ⟨x, hx, hp, hq, hw⟩ := pure h (mem_Icc.mpr ⟨by clear * - hc hi'; omega, by clear * - hi'; omega⟩) hexc
    exact ⟨x, hx, hp, hq, hw.le⟩
  · have hs := hsec (D - 1) (by clear * - hD; omega)
    have hpos := hred.trans_le (ns_countGe_antitone _ (show D - 1 ≤ D from Nat.sub_le ..))
    dsimp only [anchor] at hpen
    change R (D - 1) + R D + W ≤ Δ + countGe a_top (D - 1) + prefixCredit G D Ks
    clear * - hs hpos hpen hlast htΔ hcredit2
    omega

end Erdos561
