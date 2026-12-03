module

public import Erdos561.Gap3.Core.Gap3CaseIIC2inT

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

set_option maxHeartbeats 400000 in
/-- **Gap 3 Case II: `|Ks| = 1`, `2 ∉ T`, `C ∩ T = ∅`, `s ≤ Δ + 1` (Arbitrary `C_hit`, All `D ≥ 4`)**:
Whenever `h_min ∈ Icc 3 (D - 1)` satisfies `r < c_a(h_min) ≤ w*`, `r < t ≤ w*`, `w* < s`,
`Δ < c_a(h_min) + t - 1`, and `s ≤ Δ + 1`, we have `targetLFam F ≤ G.edgeSet.ncard`! -/
theorem gap3_caseII_k0_single_K_2notT_s_le {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    {a b : List ℕ} (hmem : (a, b) ∈ F)
    (haD : a[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = D)
    (hArr_F : ArrowsFam G F)
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hs_gt : K_star.card / 2 < a.length)
    (ht_pos : X.card < b.length)
    (ht_le : b.length ≤ K_star.card / 2)
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hcmin_le : countGe a h_min ≤ K_star.card / 2)
    (hWmin_gt : K_star.card / 2 + X.card < countGe a h_min + b.length - 1)
    (hs_le : a.length ≤ K_star.card / 2 + X.card + 1)
    (hW1 : layerW F 1 ≤ a.length + b.length - 1)
    (hW2 : layerW F 2 ≤ max (countGe a 2 + b.length - 1) a.length)
    (hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a h + b.length - 1) (countGe a (h - 1))) (a.length - 1)) :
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
  have htr_le : t' + r ≤ w_star := by omega
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb' : D * Δ + layerW F (D + 1) + H.edgeSet.ncard ≤ G.edgeSet.ncard := by omega
  -- `W_2 ≤ countGe a 2 + b.length - 1` because `countGe a 2 ≥ countGe a h_min` and `c_a(h_min) + t - 1 ≥ Δ + 1 ≥ s`!
  have hW2' : layerW F 2 ≤ countGe a 2 + (b.length - 1) := by
    have hge : countGe a h_min ≤ countGe a 2 := ns_countGe_antitone a (by omega)
    omega
  have hW1' : layerW F 1 ≤ a.length + (b.length - 1) := by omega
  -- Peel `U_{D-1} ⊆ ... ⊆ U_3 =: U` from `H`!
  obtain ⟨Us, _, hUs_pos, _, hUs_deg, hUs_e⟩ :=
    greedy_peel_downwards H (h_min := 3) (d_hi := D - 1) (by omega) (by omega) hHdeg
  set U := Us 3
  set H_2 := deleteVertsEdges H U
  have hH2_e : 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard ≤ H.edgeSet.ncard := by
    change (3 - 1) * U.card + _ + H_2.edgeSet.ncard ≤ H.edgeSet.ncard at hUs_e; omega
  -- Partition `Icc 3 D` into `C_sub`, `A_sub`, `B_sub`!
  set C_sub := (Finset.Icc 3 D).filter (fun h => max (countGe a h + b.length - 1) (countGe a (h - 1)) < layerW F h)
  set R_mid := (Finset.Icc 3 D) \ C_sub
  set A_sub := R_mid.filter (fun h => countGe a (h - 1) ≤ countGe a h + b.length - 1)
  set B_sub := R_mid \ A_sub
  have hsum_C : ∑ h ∈ C_sub, layerW F h ≤ C_sub.card * Δ := by
    calc ∑ h ∈ C_sub, layerW F h
        ≤ ∑ _h ∈ C_sub, Δ := by
          refine Finset.sum_le_sum (fun h hC => ?_)
          have hI := (Finset.mem_filter.mp hC).1
          have hgt := (Finset.mem_filter.mp hC).2
          have hub := hWh_ub h hI
          omega
      _ = C_sub.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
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
          have hgt_min : h_min < h := by
            by_contra hle; push Not at hle
            have h1 : countGe a h_min ≤ countGe a h := ns_countGe_antitone a hle
            have h2 : countGe a (h - 1) ≤ a.length := List.length_filter_le ..
            omega
          have hanti : countGe a (h - 1) ≤ countGe a h_min := ns_countGe_antitone a (by omega)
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
    have h2 := Finset.sum_sdiff (f := fun h => layerW F h) (show C_sub ⊆ Finset.Icc 3 D from Finset.filter_subset ..)
    have h3 := Finset.sum_sdiff (f := fun h => layerW F h) (show A_sub ⊆ R_mid from Finset.filter_subset ..)
    change (∑ h ∈ R_mid, layerW F h) + ∑ h ∈ C_sub, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h at h2
    change (∑ h ∈ B_sub, layerW F h) + ∑ h ∈ A_sub, layerW F h = ∑ h ∈ R_mid, layerW F h at h3
    omega
  have hA_sub : A_sub ⊆ Finset.Icc 3 D := fun h hA => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).1
  have hUs_A_le : ∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card ≤ ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card :=
    Finset.sum_le_sum_of_subset (fun h hh => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (hA_sub (Finset.mem_filter.mp hh).1)).1, (Finset.mem_filter.mp hh).2⟩)
  have hex_ge : countGe a 2 + ∑ h ∈ A_sub, countGe a h ≤ excessSum a := by
    have hleD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
      have h0 : a[i] ≤ a[0]'(isValidSeq_length_pos ha) :=
        isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
      omega
    have htot := sum_countGe_eq_excessSum_add_len ha hleD
    have hc1 := ns_countGe_one_eq_length ha
    have hsplit : ∑ h ∈ Finset.Icc 1 D, countGe a h = countGe a 1 + countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hA_le := Finset.sum_le_sum_of_subset (f := fun h => countGe a h) hA_sub
    omega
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
  have hclose_core : a.length + countGe a 2 + (∑ h ∈ A_sub, countGe a h) + 2 * (t' - 1) ≤
      2 * w_star + A_sub.card + 2 * U.card +
      (∑ h ∈ A_sub.filter (fun h => h ≤ D - 1), (Us h).card) + H_2.edgeSet.ncard →
      targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
    linarith only [hLF_eq, hG_lb', hH2_e, hsum_part, hW1', hW2', hsum_C, hsum_B, hsum_A,
      hUs_A_le, hD_split, hA_mul, h2A_b, hA_Δ, hA_t', h2A_t', h2A_w, hcore]
  apply hclose_core
  exact single_K_peeled_star_bound hD ha hb haD hArr hnu hK hnuK hHdeg hs_gt ht_pos ht_le
    hA_sub hex_ge (fun h hh => hUs_deg h (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))

end Erdos561
