module

public import Erdos561.Gap3.Core.Gap3GlobalBounds
public import Erdos561.Gap3.Core.Gap3CaseITools
public import Erdos561.Gap3.Core.Gap3CaseIISub12

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Helper: when `c_{b_0}(2) = 1`, `c_{a_0}(2) ≤ w*`, `Δ = w* + r`, `H` arrows `F'`, and
`Δ(H - U_h) ≤ h - 1`, we have `layerW F' h ≤ U_h.card` for every `h ≥ 3`! -/
lemma single_K_layerW_F'_le_peel {N : ℕ}
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {x₀ : ℕ} (hx₀S : x₀ ∈ S)
    {a b : List ℕ} (ha_eq : a = n.drop x₀) (hb_eq : b = m.drop (d - x₀))
    (hcb2 : countGe b 2 = 1)
    {K_star X : Finset (Fin N)}
    (hca2_le : countGe a 2 ≤ K_star.card / 2)
    (hArr_F' : ArrowsFam H (shiftFam n m (d + (K_star.card / 2 + X.card))
      (finsetAdd S (achievableSet [K_star] X)) 0))
    {h : ℕ} (hh3 : 3 ≤ h)
    {U_h : Finset (Fin N)} (hUh_deg : ∀ v : Fin N, (deleteVertsEdges H U_h).degree v ≤ h - 1) :
    layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
      (finsetAdd S (achievableSet [K_star] X)) 0) h ≤ U_h.card := by
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) _ 0
  have htau_le : tauK H (h - 1) ≤ U_h.card := by
    unfold tauK
    exact Nat.sInf_le ⟨U_h, rfl, (hasABColoring_zero_iff (deleteVertsEdges H U_h) (h - 1)).mpr hUh_deg⟩
  by_cases hW0 : layerW F' h = 0
  · omega
  · have hpos : 0 < layerW F' h := by omega
    have hne_W : ((Finset.Icc 2 (lenFam F' + 1)).filter (fun k => h ≤ ellFam F' k)).Nonempty :=
      Finset.card_pos.mp hpos
    obtain ⟨k_max, hk_mem, hk_ge⟩ := Finset.exists_max_image _ id hne_W
    have hk_lb : layerW F' h + 1 ≤ k_max := by
      have hsub : (Finset.Icc 2 (lenFam F' + 1)).filter (fun k => h ≤ ellFam F' k) ⊆ Finset.Icc 2 k_max := by
        intro j hj; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, hk_ge j hj⟩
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
    have hp1_pos := isValidSeq_pos hp1_v i
    have hp2_pos := isValidSeq_pos hp2_v j
    by_cases hu_h : h ≤ p.1[i]
    · have hi_lt : i.val < countGe p.1 h := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt h).mp hu_h
      have htau := tauK_ge_of_arrows_left hp2_v (hArr_F' p hpF') (k := h - 1) (by rw [show h - 1 + 1 = h by omega]; omega)
      rw [show h - 1 + 1 = h by omega] at htau
      omega
    · by_cases hv_h : h ≤ p.2[j]
      · have hj_lt : j.val < countGe p.2 h := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt h).mp hv_h
        have htau := tauK_ge_of_arrows_right hp1_v (hArr_F' p hpF') (k := h - 1) (by rw [show h - 1 + 1 = h by omega]; omega)
        rw [show h - 1 + 1 = h by omega] at htau
        omega
      · exfalso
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
          unfold achievableSet at hyA
          rcases Finset.mem_biUnion.mp hyA with ⟨w, hw, hy_im⟩
          rcases Finset.mem_image.mp hw with ⟨sub, hsub, rfl⟩
          rcases Finset.mem_image.mp hy_im with ⟨t, ht, rfl⟩
          have ht_le : t ≤ r := by have := Finset.mem_range.mp ht; omega
          have hsub_le : ∑ K ∈ sub, K.card / 2 ≤ w_star := by
            have h1 : sub ⊆ ({K_star} : Finset (Finset (Fin N))) := by
              intro K hK; have := (Finset.mem_powerset.mp hsub) hK; simpa using this
            calc ∑ K ∈ sub, K.card / 2 ≤ ∑ K ∈ ({K_star} : Finset (Finset (Fin N))), K.card / 2 :=
                  Finset.sum_le_sum_of_subset h1
              _ = w_star := by simp [w_star]
          omega
        have hi_lt : i.val < countGe p.1 2 := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt 2).mp hu2
        have hj_lt : j.val < countGe p.2 2 := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt 2).mp hv2
        have hcp1 : countGe p.1 2 = countGe n 2 - (x + y) := by rw [hp1_eq]; exact ns_countGe_drop_antitone hn.2.2 (x + y) 2
        have hcp2 : countGe p.2 2 = countGe m 2 - (d + Δ - (x + y)) := by
          rw [hp2_eq]; exact ns_countGe_drop_antitone hm.2.2 (d + Δ - (x + y)) 2
        have hca2 : countGe a 2 = countGe n 2 - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ 2
        have hcb2' : countGe b 2 = countGe m 2 - (d - x₀) := by rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
        have hx₀_le := hS x₀ hx₀S
        omega

set_option maxHeartbeats 400000 in
/-- **Standalone Large-`U` Star-Counting Bound (`t' ≤ U.card`)**:
Given `c : (starForestL a).Copy R_U'` where `R_U' ⊆ E(K*) ∪ E(H - U')`, `U = Us 3`,
`U_rem := U \ U'`, `H_2 := deleteVertsEdges H U`, `Δ(H) ≤ D - 1`, `Δ(H - Us h) ≤ h - 1`,
`a[0] = D ≥ 4`, and `A_sub ⊆ Icc 3 D`:
`a.length + countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤ 2 * (K*.card / 2) + 2 * U_rem.card + ∑ h ∈ A_sub.filter (· ≤ D - 1), (Us h).card + e(H_2)`! -/
lemma single_K_2inT_large_U_bound {N D : ℕ} (hD : 4 ≤ D)
    {G H R_U' : SimpleGraph (Fin N)}
    {K_star U' : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1)
    (hR_cov : ∀ x y, R_U'.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H U').Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (c : (starForestL a).Copy R_U')
    {A_sub : Finset ℕ} (hA_sub : A_sub ⊆ Finset.Icc 3 D) :
    a.length + countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤
      2 * (K_star.card / 2) + 2 * ((Us 3) \ U').card +
      (∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card) +
      (deleteVertsEdges H (Us 3)).edgeSet.ncard := by
  set w_star := K_star.card / 2
  set U := Us 3
  set U_rem := U \ U'
  set H_2 := deleteVertsEdges H U
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  let I_K := Finset.univ.filter (fun i : Fin a.length => c ⟨i, 0⟩ ∈ K_star)
  let I_O := Finset.univ \ I_K
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let B_ctr := I_K.filter (fun i => c ⟨i, 0⟩ ∈ U_rem)
  let I_K_out := I_K \ B_ctr
  let I_O_rem := I_O.filter (fun i => ¬ Disjoint (starV i) U_rem)
  let I_O_H2 := I_O \ I_O_rem
  have h0_IK : (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ∈ I_K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnotK
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    have hsub : (Finset.univ : Finset (Fin a[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆ H.neighborFinset (c ⟨i0, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)
      rcases hR_cov _ _ hadj with ⟨hc0, _⟩ | hHU'
      · exact absurd hc0 hnotK
      · exact hHU'.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (f := fun l : Fin a[i0] => c ⟨i0, l.succ⟩) (fun l1 _ l2 _ hEq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)),
        Finset.card_univ, Fintype.card_fin, H.card_neighborFinset_eq_degree] at hc
    have := hHdeg (c ⟨i0, 0⟩); change a[0]'(isValidSeq_length_pos ha) ≤ _ at hc; omega
  have hIK_pos : 1 ≤ I_K.card := Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos ha⟩, h0_IK⟩
  let V_inK : Fin a.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter
      (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩))
  let V_rem : Fin a.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter
      (fun l => c ⟨i, l.succ⟩ ∉ K_star ∧ c ⟨i, l.succ⟩ ∈ U_rem)).image (fun l => c ⟨i, l.succ⟩)
  let E_H2 : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hVK_disj : (I_K : Set (Fin a.length)).PairwiseDisjoint V_inK := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    have hf : ∀ k, v ∈ V_inK k → ∃ l : Fin (a[k] + 1), c ⟨k, l⟩ = v := fun k hv => by
      rcases Finset.mem_insert.mp hv with rfl | h2
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l1, h1⟩ := hf i hv1; obtain ⟨l2, h2⟩ := hf j hv2
    exact hij (congrArg Sigma.fst (c.injective (h1.trans h2.symm)))
  have hVK_sub : I_K.biUnion V_inK ⊆ K_star := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    rcases Finset.mem_insert.mp hvi with rfl | h2
    · exact (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hsumVK : ∑ i ∈ I_K, (V_inK i).card ≤ K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]; exact Finset.card_le_card hVK_sub
  have hEH2_disj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint E_H2 := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨l2, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
  have hEH2_sub : (Finset.univ : Finset (Fin a.length)).biUnion E_H2 ⊆ H_2.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
    exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
  have hsumEH2 : ∑ i : Fin a.length, (E_H2 i).card ≤ H_2.edgeSet.ncard := by
    rw [← Finset.card_biUnion hEH2_disj]
    have hc := Finset.card_le_card hEH2_sub
    have heq : H_2.edgeFinset.card = H_2.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_2.coe_edgeFinset]
    omega
  have hUrem_sum : B_ctr.card + (∑ i ∈ I_K_out, (V_rem i).card) + I_O_rem.card ≤ U_rem.card := by
    have hexO : ∀ i : {i : Fin a.length // i ∈ I_O_rem}, ∃ v ∈ U_rem, v ∈ starV i.1 := fun ⟨i, hi⟩ => by
      have hnd := (Finset.mem_filter.mp hi).2; rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    choose fO hfOU hfOV using hexO
    let S_B := B_ctr.image (fun i => c ⟨i, 0⟩)
    let S_K := I_K_out.biUnion V_rem
    let S_O := Finset.univ.image fO
    have hSB_card : S_B.card = B_ctr.card :=
      Finset.card_image_of_injOn (fun i1 _ i2 _ hEq => congrArg Sigma.fst (c.injective hEq))
    have hSK_card : S_K.card = ∑ i ∈ I_K_out, (V_rem i).card := by
      refine Finset.card_biUnion (fun i _ j _ hij => ?_)
      rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨l1, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨l2, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq.symm))
    have hSO_card : S_O.card = I_O_rem.card := by
      rw [Finset.card_image_of_injective _ (fun i₁ i₂ hEq => by
        rcases Finset.mem_image.mp (hfOV i₁) with ⟨l1, _, hl1⟩
        rcases Finset.mem_image.mp (hfOV i₂) with ⟨l2, _, hl2⟩
        exact Subtype.ext (congrArg Sigma.fst (c.injective (hl1.trans (hEq.trans hl2.symm))))),
        Finset.card_univ, Fintype.card_coe]
    have hdisj_BK : Disjoint S_B S_K := by
      rw [Finset.disjoint_left]; intro v hvB hvK
      rcases Finset.mem_image.mp hvB with ⟨i, hiB, rfl⟩
      rcases Finset.mem_biUnion.mp hvK with ⟨j, hjK, hvj⟩
      rcases Finset.mem_image.mp hvj with ⟨l, _, hEq⟩
      have hij : j = i := congrArg Sigma.fst (c.injective hEq)
      subst hij; exact (Finset.mem_sdiff.mp hjK).2 hiB
    have hdisj_BKO : Disjoint (S_B ∪ S_K) S_O := by
      rw [Finset.disjoint_left]; intro v hvBK hvO
      rcases Finset.mem_image.mp hvO with ⟨j, _, hjv⟩
      rcases Finset.mem_image.mp (hfOV j) with ⟨l2, _, hl2⟩
      rcases Finset.mem_union.mp hvBK with hvB | hvK
      · rcases Finset.mem_image.mp hvB with ⟨i, hiB, rfl⟩
        have hij : i = j.1 := congrArg Sigma.fst (c.injective (hjv.symm.trans hl2.symm))
        subst hij; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp j.2).1).2 (Finset.mem_filter.mp hiB).1
      · rcases Finset.mem_biUnion.mp hvK with ⟨i, hiK, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l1, _, rfl⟩
        have hij : i = j.1 := congrArg Sigma.fst (c.injective (hjv.symm.trans hl2.symm))
        subst hij; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp j.2).1).2 (Finset.mem_sdiff.mp hiK).1
    have hsub : (S_B ∪ S_K) ∪ S_O ⊆ U_rem := Finset.union_subset
      (Finset.union_subset
        (fun v hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
        (fun v hv => by
          rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
          rcases Finset.mem_image.mp hvi with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2.2))
      (fun v hv => by rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact hfOU j)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_BKO, Finset.card_union_of_disjoint hdisj_BK,
        hSB_card, hSK_card, hSO_card] at hc
    exact hc
  let m_w : Fin a.length → ℕ := fun i =>
    (if 1 ≤ a[i] then 1 else 0) + (if 2 ≤ a[i] then 1 else 0) + (A_sub.filter (fun h => h ≤ a[i])).card
  have hsum_mw : ∑ i : Fin a.length, m_w i = a.length + countGe a 2 + ∑ h ∈ A_sub, countGe a h := by
    simp only [m_w, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin a.length, (if 1 ≤ a[i] then 1 else 0) = a.length := by
      calc ∑ i : Fin a.length, (if 1 ≤ a[i] then 1 else 0) = ∑ _i : Fin a.length, 1 :=
            Finset.sum_congr rfl (fun i _ => if_pos (isValidSeq_pos ha i))
        _ = a.length := by simp
    have h2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 1 else 0) = countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter]
    have h3 : ∑ i : Fin a.length, (A_sub.filter (fun h => h ≤ a[i])).card = ∑ h ∈ A_sub, countGe a h := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun h _ => by rw [countGe_eq_card_fin, Finset.card_filter])
    omega
  have hhit_Us : ∀ (i : Fin a.length) (h : ℕ), 3 ≤ h → h ≤ D - 1 →
      h ≤ ((Finset.univ : Finset (Fin a[i])).filter (fun l => H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card →
      ¬ Disjoint (starV i) (Us h) := by
    intro i h hh3 hhD1 hcard hdisj
    have hc0_not : c ⟨i, 0⟩ ∉ Us h :=
      Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have hsub : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => c ⟨i, l.succ⟩) ⊆ (deleteVertsEdges H (Us h)).neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset]
      exact ⟨(Finset.mem_filter.mp hl).2, hc0_not,
        Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)),
        (deleteVertsEdges H (Us h)).card_neighborFinset_eq_degree] at hc
    have := hUs_deg h (Finset.mem_Icc.mpr ⟨hh3, by omega⟩) (c ⟨i, 0⟩)
    omega
  let hitU : ℕ → Fin a.length → ℕ := fun h i => if ¬ Disjoint (starV i) (Us h) then 1 else 0
  have hsum_hitU : ∀ h, ∑ i : Fin a.length, hitU h i ≤ (Us h).card := by
    intro h
    let S_hit := Finset.univ.filter (fun i : Fin a.length => ¬ Disjoint (starV i) (Us h))
    have h1 : ∑ i : Fin a.length, hitU h i = S_hit.card := by simp [hitU, S_hit, Finset.card_filter]
    rw [h1]
    have hex : ∀ i : {i : Fin a.length // i ∈ S_hit}, ∃ v ∈ Us h, v ∈ starV i.1 := fun ⟨i, hi⟩ => by
      have hnd := (Finset.mem_filter.mp hi).2; rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    choose f hfU hfV using hex
    have hfinj : Function.Injective f := fun i₁ i₂ hEq => by
      rcases Finset.mem_image.mp (hfV i₁) with ⟨l1, _, hl1⟩
      rcases Finset.mem_image.mp (hfV i₂) with ⟨l2, _, hl2⟩
      exact Subtype.ext (congrArg Sigma.fst (c.injective (hl1.trans (hEq.trans hl2.symm))))
    calc S_hit.card = Fintype.card {i : Fin a.length // i ∈ S_hit} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
      _ ≤ (Us h).card := Finset.card_le_card (fun v hv => by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfU i)
  have hmw_le_a : ∀ i : Fin a.length, m_w i ≤ a[i] := fun i => by
    have hsub : A_sub.filter (fun h => h ≤ a[i]) ⊆ Finset.Icc 3 a[i] := by
      intro h hh; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub (Finset.mem_filter.mp hh).1)).1, (Finset.mem_filter.mp hh).2⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    have hpos := isValidSeq_pos ha i
    dsimp only [m_w]; split_ifs <;> omega
  have hVK_pos : ∀ i ∈ I_K, 1 ≤ (V_inK i).card := fun i _ =>
    Finset.card_pos.mpr ⟨c ⟨i, 0⟩, Finset.mem_insert_self ..⟩
  have hmw_IK_out : ∀ i ∈ I_K_out, m_w i ≤ ((V_inK i).card - 1) + (V_rem i).card + (E_H2 i).card := by
    intro i hi
    have hiK : i ∈ I_K := (Finset.mem_sdiff.mp hi).1
    have hc0_notU : c ⟨i, 0⟩ ∉ U_rem := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiK, h⟩)
    let L_K := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)
    let L_R := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star ∧ c ⟨i, l.succ⟩ ∈ U_rem)
    let L_H := (Finset.univ : Finset (Fin a[i])).filter (fun l => H_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    have hcov : (Finset.univ : Finset (Fin a[i])) ⊆ (L_K ∪ L_R) ∪ L_H := by
      intro l _
      by_cases hlK : c ⟨i, l.succ⟩ ∈ K_star
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlK⟩))
      · by_cases hlR : c ⟨i, l.succ⟩ ∈ U_rem
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlK, hlR⟩))
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          rcases hR_cov _ _ hadj with ⟨_, hcl⟩ | hHU'
          · exact absurd hcl hlK
          · refine ⟨hHU'.1, ?_, ?_⟩
            · intro hxU; exact hc0_notU (Finset.mem_sdiff.mpr ⟨hxU, hHU'.2.1⟩)
            · intro hyU; exact hlR (Finset.mem_sdiff.mpr ⟨hyU, hHU'.2.2⟩)
    have hc_cov := le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
    simp only [Finset.card_univ, Fintype.card_fin] at hc_cov
    have hLK_eq : L_K.card = (V_inK i).card - 1 := by
      have hnot0 : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
        exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
      have hc1 : (V_inK i).card = 1 + (L_K.image (fun l => c ⟨i, l.succ⟩)).card := by
        dsimp only [V_inK]; rw [Finset.card_insert_of_notMem hnot0]; omega
      rw [Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2))] at hc1
      omega
    have hLR_eq : L_R.card = (V_rem i).card :=
      (Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2))).symm
    have hLH_eq : L_H.card = (E_H2 i).card := by
      dsimp only [E_H2]
      refine (Finset.card_image_of_injOn (fun l1 _ l2 _ hEq => ?_)).symm
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
      · exfalso; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm
    have := hmw_le_a i; omega
  have hmw_B_ctr : ∀ i ∈ B_ctr, m_w i ≤ 2 + ((V_inK i).card - 1) +
      ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
    intro i _
    let L_K := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)
    let L_H := (Finset.univ : Finset (Fin a[i])).filter (fun l => H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    have hcov : (Finset.univ : Finset (Fin a[i])) ⊆ L_K ∪ L_H := by
      intro l _
      by_cases hlK : c ⟨i, l.succ⟩ ∈ K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlK⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hR_cov _ _ hadj with ⟨_, hcl⟩ | hHU'
        · exact absurd hcl hlK
        · exact hHU'.1
    have hc_cov := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
    simp only [Finset.card_univ, Fintype.card_fin] at hc_cov
    have hLK_eq : L_K.card = (V_inK i).card - 1 := by
      have hnot0 : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
        exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
      have hc1 : (V_inK i).card = 1 + (L_K.image (fun l => c ⟨i, l.succ⟩)).card := by
        dsimp only [V_inK]; rw [Finset.card_insert_of_notMem hnot0]; omega
      rw [Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2))] at hc1
      omega
    have hLH_le : L_H.card ≤ D - 1 := by
      have hsub : L_H.image (fun l => c ⟨i, l.succ⟩) ⊆ H.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)),
          H.card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hHdeg (c ⟨i, 0⟩))
    have hA_split : (A_sub.filter (fun h => h ≤ a[i])).card ≤
        (A_sub.filter (fun h => h ≤ L_H.card)).card + (A_sub.filter (fun h => L_H.card < h ∧ h ≤ a[i])).card := by
      have hsub : A_sub.filter (fun h => h ≤ a[i]) ⊆
          A_sub.filter (fun h => h ≤ L_H.card) ∪ A_sub.filter (fun h => L_H.card < h ∧ h ≤ a[i]) := by
        intro h hh; rcases Finset.mem_filter.mp hh with ⟨hA, hha⟩
        by_cases hle : h ≤ L_H.card
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, by omega, hha⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hA1 : (A_sub.filter (fun h => h ≤ L_H.card)).card ≤ ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
      have hsub : A_sub.filter (fun h => h ≤ L_H.card) ⊆ A_sub.filter (fun h => h ≤ D - 1) := by
        intro h hh; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, by have := (Finset.mem_filter.mp hh).2; omega⟩
      calc (A_sub.filter (fun h => h ≤ L_H.card)).card
          = ∑ _h ∈ A_sub.filter (fun h => h ≤ L_H.card), 1 := by simp
        _ ≤ ∑ h ∈ A_sub.filter (fun h => h ≤ L_H.card), hitU h i := by
            refine Finset.sum_le_sum (fun h hh => ?_)
            have h3 := (Finset.mem_Icc.mp (hA_sub (Finset.mem_filter.mp hh).1)).1
            have hle := (Finset.mem_filter.mp hh).2
            dsimp only [hitU]; rw [if_pos (hhit_Us i h h3 (by omega) hle)]
        _ ≤ ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := Finset.sum_le_sum_of_subset hsub
    have hA2 : (A_sub.filter (fun h => L_H.card < h ∧ h ≤ a[i])).card ≤ a[i] - L_H.card := by
      have hsub : A_sub.filter (fun h => L_H.card < h ∧ h ≤ a[i]) ⊆ Finset.Icc (L_H.card + 1) a[i] := by
        intro h hh; have := (Finset.mem_filter.mp hh).2; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
    dsimp only [m_w]; split_ifs <;> omega
  have hmw_IO_rem : ∀ i ∈ I_O_rem, m_w i ≤ 2 + ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
    intro i hi
    have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hallH : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card = a[i] := by
      have hall : (Finset.univ : Finset (Fin a[i])).filter (fun l => H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) = Finset.univ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hR_cov _ _ hadj with ⟨hc0, _⟩ | hHU'
        · exact absurd hc0 hnotK
        · exact hHU'.1
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have ha_leD1 : a[i] ≤ D - 1 := by
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hR_cov _ _ hadj with ⟨hc0, _⟩ | hHU'
        · exact absurd hc0 hnotK
        · exact hHU'.1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)),
          Finset.card_univ, Fintype.card_fin, H.card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hHdeg (c ⟨i, 0⟩))
    have hA1 : (A_sub.filter (fun h => h ≤ a[i])).card ≤ ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
      have hsub : A_sub.filter (fun h => h ≤ a[i]) ⊆ A_sub.filter (fun h => h ≤ D - 1) := by
        intro h hh; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, by have := (Finset.mem_filter.mp hh).2; omega⟩
      calc (A_sub.filter (fun h => h ≤ a[i])).card
          = ∑ _h ∈ A_sub.filter (fun h => h ≤ a[i]), 1 := by simp
        _ ≤ ∑ h ∈ A_sub.filter (fun h => h ≤ a[i]), hitU h i := by
            refine Finset.sum_le_sum (fun h hh => ?_)
            have h3 := (Finset.mem_Icc.mp (hA_sub (Finset.mem_filter.mp hh).1)).1
            have hle := (Finset.mem_filter.mp hh).2
            dsimp only [hitU]; rw [if_pos (hhit_Us i h h3 (by omega) (by omega))]
        _ ≤ ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := Finset.sum_le_sum_of_subset hsub
    dsimp only [m_w]; split_ifs <;> omega
  have hmw_IO_H2 : ∀ i ∈ I_O_H2, m_w i ≤ (E_H2 i).card := by
    intro i hi
    have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hdisj : Disjoint (starV i) U_rem := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hnd⟩)
    have hallH2 : (Finset.univ : Finset (Fin a[i])).filter (fun l => H_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with ⟨hc0, _⟩ | hHU'
      · exact absurd hc0 hnotK
      · refine ⟨hHU'.1, ?_, ?_⟩
        · intro hxU; exact Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
            (Finset.mem_sdiff.mpr ⟨hxU, hHU'.2.1⟩)
        · intro hyU; exact Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
            (Finset.mem_sdiff.mpr ⟨hyU, hHU'.2.2⟩)
    have hE_eq : (E_H2 i).card = a[i] := by
      dsimp only [E_H2]; rw [hallH2]
      rw [Finset.card_image_of_injOn (fun l1 _ l2 _ hEq => by
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
        · exfalso; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm),
        Finset.card_univ, Fintype.card_fin]
    have := hmw_le_a i; omega
  have hpart_mw : ∑ i : Fin a.length, m_w i =
      (∑ i ∈ B_ctr, m_w i) + (∑ i ∈ I_K_out, m_w i) + (∑ i ∈ I_O_rem, m_w i) + (∑ i ∈ I_O_H2, m_w i) := by
    have h1 : ∑ i ∈ I_O, m_w i + ∑ i ∈ I_K, m_w i = ∑ i : Fin a.length, m_w i :=
      Finset.sum_sdiff (Finset.subset_univ I_K)
    have h2 : ∑ i ∈ I_K_out, m_w i + ∑ i ∈ B_ctr, m_w i = ∑ i ∈ I_K, m_w i :=
      Finset.sum_sdiff (Finset.filter_subset _ I_K)
    have h3 : ∑ i ∈ I_O_H2, m_w i + ∑ i ∈ I_O_rem, m_w i = ∑ i ∈ I_O, m_w i :=
      Finset.sum_sdiff (Finset.filter_subset _ I_O)
    omega
  have hsum_VK_m1 : (∑ i ∈ B_ctr, ((V_inK i).card - 1)) + (∑ i ∈ I_K_out, ((V_inK i).card - 1)) ≤ 2 * w_star := by
    have h1 : ∑ i ∈ I_K_out, ((V_inK i).card - 1) + ∑ i ∈ B_ctr, ((V_inK i).card - 1) =
        ∑ i ∈ I_K, ((V_inK i).card - 1) := Finset.sum_sdiff (Finset.filter_subset _ I_K)
    have h2 : (∑ i ∈ I_K, ((V_inK i).card - 1)) + I_K.card = ∑ i ∈ I_K, (V_inK i).card := by
      calc (∑ i ∈ I_K, ((V_inK i).card - 1)) + I_K.card
          = (∑ i ∈ I_K, ((V_inK i).card - 1)) + ∑ _i ∈ I_K, 1 := by simp
        _ = ∑ i ∈ I_K, (((V_inK i).card - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ I_K, (V_inK i).card := Finset.sum_congr rfl (fun i hi => by have := hVK_pos i hi; omega)
    omega
  have hsum_EH2_part : (∑ i ∈ I_K_out, (E_H2 i).card) + (∑ i ∈ I_O_H2, (E_H2 i).card) ≤ H_2.edgeSet.ncard := by
    have hdisj : Disjoint I_K_out I_O_H2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    rw [← Finset.sum_union hdisj]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) hsumEH2
  have hsum_hitU_part : (∑ i ∈ B_ctr, ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i) +
      (∑ i ∈ I_O_rem, ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i) ≤
      ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card := by
    have hdisj : Disjoint B_ctr I_O_rem := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.sum_union hdisj, Finset.sum_comm]
    exact Finset.sum_le_sum (fun h _ => le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) (hsum_hitU h))
  have hB_le : ∑ i ∈ B_ctr, m_w i ≤ 2 * B_ctr.card + (∑ i ∈ B_ctr, ((V_inK i).card - 1)) +
      ∑ i ∈ B_ctr, ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
    calc ∑ i ∈ B_ctr, m_w i
        ≤ ∑ i ∈ B_ctr, (2 + ((V_inK i).card - 1) + ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i) :=
          Finset.sum_le_sum hmw_B_ctr
      _ = 2 * B_ctr.card + (∑ i ∈ B_ctr, ((V_inK i).card - 1)) +
          ∑ i ∈ B_ctr, ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hKO_le : ∑ i ∈ I_K_out, m_w i ≤ (∑ i ∈ I_K_out, ((V_inK i).card - 1)) +
      (∑ i ∈ I_K_out, (V_rem i).card) + ∑ i ∈ I_K_out, (E_H2 i).card := by
    calc ∑ i ∈ I_K_out, m_w i
        ≤ ∑ i ∈ I_K_out, (((V_inK i).card - 1) + (V_rem i).card + (E_H2 i).card) := Finset.sum_le_sum hmw_IK_out
      _ = (∑ i ∈ I_K_out, ((V_inK i).card - 1)) + (∑ i ∈ I_K_out, (V_rem i).card) + ∑ i ∈ I_K_out, (E_H2 i).card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hOR_le : ∑ i ∈ I_O_rem, m_w i ≤ 2 * I_O_rem.card +
      ∑ i ∈ I_O_rem, ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
    calc ∑ i ∈ I_O_rem, m_w i
        ≤ ∑ i ∈ I_O_rem, (2 + ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i) := Finset.sum_le_sum hmw_IO_rem
      _ = 2 * I_O_rem.card + ∑ i ∈ I_O_rem, ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), hitU h i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hOH_le : ∑ i ∈ I_O_H2, m_w i ≤ ∑ i ∈ I_O_H2, (E_H2 i).card := Finset.sum_le_sum hmw_IO_H2
  omega

/-- Common star-count bound after peeling to degree two in a singleton component. -/
theorem single_K_peeled_star_bound {N D : ℕ} {G : SimpleGraph (Fin N)} (hD : 4 ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D) (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hs_gt : K_star.card / 2 < a.length) (ht_pos : X.card < b.length) (ht_le : b.length ≤ K_star.card / 2)
    {Us : ℕ → Finset (Fin N)} {A_sub : Finset ℕ} (hA_sub : A_sub ⊆ Finset.Icc 3 D)
    (hex_ge : countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤ excessSum a)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1) :
    let U := Us 3
    let H := deleteVertsEdges (delIntEdges G K_star) X
    a.length + countGe a 2 + (∑ h ∈ A_sub, countGe a h) + 2 * (b.length - X.card - 1) ≤
      2 * (K_star.card / 2) + A_sub.card + 2 * U.card +
        (∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card) + (deleteVertsEdges H U).edgeSet.ncard := by
  intro U H
  set H_2 := deleteVertsEdges H U
  set t' := b.length - X.card
  set w_star := K_star.card / 2
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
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
  have hdel_union : ∀ (G0 : SimpleGraph (Fin N)) (S1 S2 : Finset (Fin N)),
      deleteVertsEdges G0 (S1 ∪ S2) = deleteVertsEdges (deleteVertsEdges G0 S1) S2 := by
    intro G0 S1 S2; ext x y
    simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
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
      have h2t : 2 * (t' - 1) + H_mid.edgeSet.ncard ≤ 2 * U.card + H_2.edgeSet.ncard := by omega
      omega
    · set k₁ := (t' - 1) - U.card - U_2.card
      have hHmid_le_G : H_mid ≤ G := fun _ _ h => h.1.1.1.1
      by_cases hk₁_gt : H_mid.edgeSet.ncard < k₁
      · let R_K : SimpleGraph (Fin N) := inducedOn G K_star
        rcases hArr R_K (fun _ _ h => h.2.2) with hred | hblue
        · obtain ⟨c⟩ := hred
          have h1 := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
            (H_R := (⊥ : SimpleGraph (Fin N)))
            (fun _ _ (h : R_K.Adj _ _) => Or.inr (Or.inl ⟨h.1, h.2.1⟩)) ha c).1
          simp only [Finset.sum_empty, List.drop_zero, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero, add_zero] at h1
          omega
        · obtain ⟨cB⟩ := hblue; exfalso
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
          (fun K hK => by rw [List.mem_singleton.mp hK]; exact hnuK) hk₁_gt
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
          unfold bdryEdgeCount
          rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
          exact Finset.card_le_card (Finset.filter_subset ..)
        have h2' : excessSum a + 2 * a.length + bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
          omega
        have hk1_eq : U.card + U_2.card + k₁ = t' - 1 := by omega
        have hb_le_w : b.length - 1 ≤ w_star := by omega
        have ht'_le_w : t' - 1 ≤ w_star := by omega
        rcases hsmart with hmatch | hbdry_eq
        · have hmatch' : w_star + k₁ + H_R.edgeSet.ncard ≤ a.length + (b.length - 1) - 1 + bdryEdgeCount H_R K_star := by
            have : a.length + b.length - 2 = a.length + (b.length - 1) - 1 := by omega
            have hsub : w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star ≤ matchingNum G := hmatch
            omega
          have hex_le : excessSum a + a.length + k₁ ≤ w_star + (b.length - 1) + H_R.edgeSet.ncard := by
            have h1m : a.length + (b.length - 1) - 1 + 1 = a.length + (b.length - 1) := by omega
            linarith only [h2', hmatch', h1m]
          omega
        · have hex_le : excessSum a + a.length ≤ w_star + H_R.edgeSet.ncard := by
            linarith only [h2', hbdry_eq, hs_gt]
          have heH_use : (t' - 1) + H_R.edgeSet.ncard ≤ 2 * U.card + H_2.edgeSet.ncard := by
            linarith only [hU2_e, hHR_sum, hk1_eq]
          omega
  · push Not at hU_le
    obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show t' - 1 ≤ U.card by omega)
    have hUrem_card : (U \ U').card + (t' - 1) = U.card := by
      rw [Finset.card_sdiff_of_subset hU'sub, hU'card]; omega
    obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of U' (by omega)
    have hgrand := single_K_2inT_large_U_bound hD hK hHdeg
      hUs_deg
      hRsub ha haD c hA_sub
    change a.length + countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤
      2 * w_star + 2 * (U \ U').card +
      (∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card) + H_2.edgeSet.ncard at hgrand
    linarith only [hgrand, hUrem_card]

set_option maxHeartbeats 400000 in
/-- **Gap 3 Case II: `|Ks| = 1`, `2 ∈ T`, `C ∩ T = ∅` (Arbitrary `C_hit`, All `D ≥ 4`, All `r ≥ 0`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard`! -/
theorem gap3_caseII_k0_single_K_2inT {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {x₀ : ℕ} (hx₀S : x₀ ∈ S)
    {a b : List ℕ} (ha_eq : a = n.drop x₀) (hb_eq : b = m.drop (d - x₀))
    (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hcb2 : countGe b 2 = 1)
    (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hArr_F : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    (hs_gt : K_star.card / 2 < a.length)
    (ht_pos : X.card < b.length)
    (ht_le : b.length ≤ K_star.card / 2)
    (hc2_le : countGe a 2 ≤ K_star.card / 2)
    (hW1 : layerW (shiftFam n m d S 0) 1 ≤ a.length + b.length - 1)
    (hW2 : layerW (shiftFam n m d S 0) 2 ≤ countGe a 2 + b.length - 1)
    (hC_not_T : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1)) ∨
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set t' := b.length - r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hArr : Arrows G (starForestL a) (starForestL b) := hArr_F (a, b) hmem
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have ht'_pos : 1 ≤ t' := by omega
  have htr_le : t' + r ≤ w_star := by omega
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb' : D * Δ + layerW F (D + 1) + H.edgeSet.ncard ≤ G.edgeSet.ncard := by omega
  obtain ⟨Us, _, _, _, hUs_deg, hUs_e⟩ := greedy_peel_downwards H (h_min := 3) (d_hi := D - 1) (by omega) (by omega) hHdeg
  set U := Us 3
  set H_2 := deleteVertsEdges H U
  have hH2_e : 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard ≤ H.edgeSet.ncard := by
    simpa [U, H_2] using hUs_e
  let C_sub := (Finset.Icc 3 D).filter (fun h => max (countGe a h + b.length - 1) (countGe a (h - 1)) < layerW F h)
  let R_mid := (Finset.Icc 3 D) \ C_sub
  let A_sub := R_mid.filter (fun h => countGe a (h - 1) ≤ countGe a h + b.length - 1)
  let B_sub := R_mid \ A_sub
  have hC_bound : ∀ h ∈ C_sub, layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0) := by
    intro h hC
    have hI := (Finset.mem_filter.mp hC).1
    have hgt := (Finset.mem_filter.mp hC).2
    have hnotT : layerW F h ≤ Δ + layerW F' h := by
      rcases hC_not_T h hI with hle | h2
      · omega
      · exact h2
    rcases Finset.mem_Icc.mp hI with ⟨hh3, hhD⟩
    by_cases hD1 : h ≤ D - 1
    · rw [if_pos hD1]
      have hle : layerW F' h ≤ (Us h).card :=
        single_K_layerW_F'_le_peel hn hm hS hx₀S ha_eq hb_eq hcb2 hc2_le hArr_F'
          hh3 (hUs_deg h (Finset.mem_Icc.mpr ⟨hh3, by omega⟩))
      omega
    · rw [if_neg hD1]
      have hEqD : h = D := by omega
      have hdeg0 : ∀ v : Fin N, (deleteVertsEdges H ∅).degree v ≤ h - 1 := fun v => by
        have hEq : (deleteVertsEdges H ∅).neighborFinset v = H.neighborFinset v := by
          ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          simp [deleteVertsEdges]
        rw [← (deleteVertsEdges H ∅).card_neighborFinset_eq_degree, hEq, H.card_neighborFinset_eq_degree, hEqD]
        exact hHdeg v
      have hle : layerW F' h ≤ (∅ : Finset (Fin N)).card :=
        single_K_layerW_F'_le_peel hn hm hS hx₀S ha_eq hb_eq hcb2 hc2_le hArr_F' hh3 hdeg0
      simp only [Finset.card_empty] at hle; omega
  have hsum_C : ∑ h ∈ C_sub, layerW F h ≤ C_sub.card * Δ + ∑ h ∈ C_sub.filter (fun h => h ≤ D - 1), (Us h).card := by
    calc ∑ h ∈ C_sub, layerW F h
        ≤ ∑ h ∈ C_sub, (Δ + (if h ≤ D - 1 then (Us h).card else 0)) := Finset.sum_le_sum hC_bound
      _ = C_sub.card * Δ + ∑ h ∈ C_sub, (if h ≤ D - 1 then (Us h).card else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = C_sub.card * Δ + ∑ h ∈ C_sub.filter (fun h => h ≤ D - 1), (Us h).card := by
          rw [← Finset.sum_filter]
  have hUs_CA_split : (∑ h ∈ C_sub.filter (fun h => h ≤ D - 1), (Us h).card) +
      (∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card) ≤
      ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hdisj : Disjoint (C_sub.filter (fun h => h ≤ D - 1)) (A_sub.filter (fun h => h ≤ D - 1)) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2 (Finset.mem_filter.mp h1).1
    have hsub : C_sub.filter (fun h => h ≤ D - 1) ∪ A_sub.filter (fun h => h ≤ D - 1) ⊆ Finset.Icc 3 (D - 1) := by
      intro h hh; rcases Finset.mem_union.mp hh with h1 | h2
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1,
          (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1).1,
          (Finset.mem_filter.mp h2).2⟩
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_B : ∑ h ∈ B_sub, layerW F h ≤ B_sub.card * Δ := by
    calc ∑ h ∈ B_sub, layerW F h
        ≤ ∑ _h ∈ B_sub, Δ := by
          refine Finset.sum_le_sum (fun h hB => ?_)
          have hR := (Finset.mem_sdiff.mp hB).1
          have hnotA := (Finset.mem_sdiff.mp hB).2
          have hI := (Finset.mem_sdiff.mp hR).1
          have hnotC := (Finset.mem_sdiff.mp hR).2
          have hle1 : layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1)) := by
            by_contra hgt; push Not at hgt; exact hnotC (Finset.mem_filter.mpr ⟨hI, hgt⟩)
          have hlt2 : countGe a h + b.length - 1 < countGe a (h - 1) := by
            by_contra hge; push Not at hge; exact hnotA (Finset.mem_filter.mpr ⟨hR, hge⟩)
          have h3 := (Finset.mem_Icc.mp hI).1
          have hanti : countGe a (h - 1) ≤ countGe a 2 := ns_countGe_antitone a (by omega)
          omega
      _ = B_sub.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_A : ∑ h ∈ A_sub, layerW F h ≤ (∑ h ∈ A_sub, countGe a h) + A_sub.card * (b.length - 1) := by
    calc ∑ h ∈ A_sub, layerW F h
        ≤ ∑ h ∈ A_sub, (countGe a h + (b.length - 1)) := by
          refine Finset.sum_le_sum (fun h hA => ?_)
          have hR := (Finset.mem_filter.mp hA).1
          have hge := (Finset.mem_filter.mp hA).2
          have hI := (Finset.mem_sdiff.mp hR).1
          have hnotC := (Finset.mem_sdiff.mp hR).2
          have hle1 : layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1)) := by
            by_contra hgt; push Not at hgt; exact hnotC (Finset.mem_filter.mpr ⟨hI, hgt⟩)
          omega
      _ = (∑ h ∈ A_sub, countGe a h) + A_sub.card * (b.length - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hcard_part : C_sub.card + A_sub.card + B_sub.card = D - 2 := by
    have h1 : R_mid.card + C_sub.card = (Finset.Icc 3 D).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
    have h2 : B_sub.card + A_sub.card = R_mid.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
    rw [Nat.card_Icc] at h1; omega
  have hsum_part : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      layerW F 1 + layerW F 2 + ∑ h ∈ C_sub, layerW F h + ∑ h ∈ A_sub, layerW F h + ∑ h ∈ B_sub, layerW F h := by
    have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have h2 : ∑ h ∈ R_mid, layerW F h + ∑ h ∈ C_sub, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h :=
      Finset.sum_sdiff (Finset.filter_subset _ _)
    have h3 : ∑ h ∈ B_sub, layerW F h + ∑ h ∈ A_sub, layerW F h = ∑ h ∈ R_mid, layerW F h :=
      Finset.sum_sdiff (Finset.filter_subset _ _)
    omega
  have hA_sub : A_sub ⊆ Finset.Icc 3 D := fun h hh => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1
  have hex_ge : countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤ excessSum a ∧
      (A_sub.card = 0 → countGe a 2 + 2 ≤ excessSum a) := by
    have ha_leD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
      have hle := isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from
        Fin.mk_le_mk.mpr (Nat.zero_le _))
      change a[i] ≤ a[0]'(isValidSeq_length_pos ha) at hle; omega
    have hsum_ex := sum_countGe_eq_excessSum_add_len ha ha_leD
    have hc1 : countGe a 1 = a.length := ns_countGe_one_eq_length ha
    have hsp : ∑ h ∈ Finset.Icc 1 D, countGe a h = countGe a 1 + countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hA_le := Finset.sum_le_sum_of_subset (f := fun h => countGe a h) hA_sub
    have h3D_ge : 2 ≤ ∑ h ∈ Finset.Icc 3 D, countGe a h := by
      have hge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a h := fun h hh => by
        have hlt : 0 < countGe a h := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) h).mp (by
          have := (Finset.mem_Icc.mp hh).2; omega)
        omega
      calc 2 ≤ D - 2 := by omega
        _ = ∑ _h ∈ Finset.Icc 3 D, 1 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega
        _ ≤ ∑ h ∈ Finset.Icc 3 D, countGe a h := Finset.sum_le_sum hge1
    constructor
    · omega
    · intro _; omega
  have hD_split : C_sub.card * Δ + B_sub.card * Δ + (2 + A_sub.card) * Δ = D * Δ := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  have hA_mul : (2 + A_sub.card) * (b.length - 1) = (2 + A_sub.card) * r + (2 + A_sub.card) * (t' - 1) := by
    have : b.length - 1 = r + (t' - 1) := by omega
    rw [this, Nat.mul_add]
  have h2A_b : (2 + A_sub.card) * (b.length - 1) = 2 * (b.length - 1) + A_sub.card * (b.length - 1) := Nat.add_mul ..
  have hA_Δ : (2 + A_sub.card) * Δ = (2 + A_sub.card) * w_star + (2 + A_sub.card) * r := Nat.mul_add ..
  have hA_t' : A_sub.card * (t' - 1) + A_sub.card ≤ A_sub.card * w_star := by
    have h1 : A_sub.card * (t' - 1) + A_sub.card = A_sub.card * t' := by
      have : t' = (t' - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.mul_add, mul_one]
    rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
  have h2A_t' : (2 + A_sub.card) * (t' - 1) = 2 * (t' - 1) + A_sub.card * (t' - 1) := Nat.add_mul ..
  have h2A_w : (2 + A_sub.card) * w_star = 2 * w_star + A_sub.card * w_star := Nat.add_mul ..
  have hW1' : layerW F 1 ≤ a.length + (b.length - 1) := by omega
  have hW2' : layerW F 2 ≤ countGe a 2 + (b.length - 1) := by omega
  have hclose_core : a.length + countGe a 2 + (∑ h ∈ A_sub, countGe a h) + 2 * (t' - 1) ≤
      2 * w_star + A_sub.card + 2 * U.card +
      (∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card) + H_2.edgeSet.ncard →
      targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
    linarith only [hLF_eq, hG_lb', hH2_e, hsum_part, hW1', hW2', hsum_C, hsum_B, hsum_A,
      hUs_CA_split, hD_split, hA_mul, h2A_b, hA_Δ, hA_t', h2A_t', h2A_w, hcore]
  apply hclose_core
  exact single_K_peeled_star_bound hD ha hb haD hArr hnu hK hnuK hHdeg hs_gt ht_pos ht_le
    hA_sub hex_ge.1 (fun h hh => hUs_deg h (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))

end Erdos561
