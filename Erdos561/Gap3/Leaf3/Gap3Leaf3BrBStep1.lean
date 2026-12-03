module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Step 1 of Branch (3) (`Δ' < t`)**: closes unconditionally via `Ks.erase K_star` + telescoping! -/
theorem brB_step1_t_gt_delta_prime {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2_ge2 : 2 ≤ countGe b_top 2)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = a_top.length + countGe b_top 2 - 1)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (K_star : Finset (Fin N)) (hK_mem : K_star ∈ Ks)
    (Ks₂ : Finset (Finset (Fin N))) (hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star)
    (hW2r_lt : (∑ K ∈ Ks₂, K.card / 2) + X.card < countGe b_top 2)
    (hW1r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card < a_top.length)
    (hΔ'_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) +
      (∑ K ∈ Ks₂, K.card / 2) + X.card < b_top.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set s := a_top.length
  set t := b_top.length
  set Δ' := W₁ + W₂ + X.card
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  obtain ⟨hW1_eq, _, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = s + t - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  set Ks' := Ks.erase K_star
  have hnd' : Ks'.Nodup := hnd.erase K_star
  have hdisj' : Ks'.Pairwise Disjoint := hdisj.sublist List.erase_sublist
  have hsub' : ∀ K ∈ Ks', K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
  obtain ⟨hec'_W, hΔ'_pos⟩ := erase_any_K_wtop_le (by omega) hnd hK2 hcomp hWtop_2e hK_mem
  have hw'_eq : (Ks'.map (fun K => (K.card - 1) / 2)).sum = W₁ + W₂ := by
    have h1 : (Ks'.map (fun K => (K.card - 1) / 2)).sum = (Ks'.map (fun K => K.card / 2)).sum := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
    have htf : Ks'.toFinset = Ks.toFinset.erase K_star := by ext K; simp [Ks', hnd.mem_erase_iff]
    rw [h1, ← List.sum_toFinset _ hnd', htf]
    have hsd := Finset.sum_sdiff hKs₂_sub (f := fun K : Finset (Fin N) => K.card / 2)
    change W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 at hsd; omega
  set e_sub' := (Ks'.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hec'_2W : 2 * layerW F (D + 1) - 2 ≤ e_sub' := by
    have hperm := List.perm_cons_erase hK_mem
    have hsum_e : e_const = (D - bdryDef G D K_star) / 2 + e_sub' := by
      have := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      simp only [List.map_cons, List.sum_cons] at this; exact this
    have h4 : 4 * (layerW F (D + 1) - 1) ≤ D * (layerW F (D + 1) - 1) := Nat.mul_le_mul_right _ hD
    have hDmul : D * layerW F (D + 1) = D * (layerW F (D + 1) - 1) + D := by
      have : layerW F (D + 1) = (layerW F (D + 1) - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.mul_add, mul_one]
    omega
  set F_sub := shiftFam n m (d + Δ') (finsetAdd S (achievableSet Ks' X)) 0
  have hy0 : 0 ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hKs₁_sub' : Ks₁ ⊆ Ks'.toFinset := fun K hK => by
    have h1 := (Finset.mem_sdiff.mp hK).1
    simpa [Ks', hnd.mem_erase_iff] using Finset.mem_erase.mp h1
  have hyB : W₁ + X.card ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨Ks₁, hKs₁_sub', X.card, le_rfl, rfl⟩
  have hdrop0 : ∀ h ∈ Finset.Icc 1 D, countGe a_top h + t - 1 ≤ Δ' + layerW F_sub h := fun h hh => by
    have hhI := Finset.mem_Icc.mp hh
    have hcah_pos : 1 ≤ countGe a_top h := by
      have := ns_countGe_antitone a_top hhI.2; omega
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
      hy0 (h := h) (u := h) (v := 1) hhI.1 (by omega) (by omega)
      (by
        rw [ns_countGe_one_eq_length hb_v, Nat.sub_zero, hw'_eq]
        exact hΔ'_lt_t)
    rw [ns_countGe_one_eq_length hb_v] at hd
    change countGe a_top h + t - 1 ≤ ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks' X)) 0) h at hd
    rw [hw'_eq] at hd; exact hd
  have hdropB : ∀ h ∈ Finset.Icc 2 D, W₁ + X.card < countGe a_top (h - 1) →
      countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ Δ' + layerW F_sub h := fun h hh hgt => by
    have hhI := Finset.mem_Icc.mp hh
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
      hyB (h := h) (u := h - 1) (v := 2) (by omega) (by omega) hgt
      (by
        have h1 : (Ks'.map (fun K => K.card / 2)).sum = W₁ + W₂ := by
          have := List.map_congr_left (l := Ks') (f := fun K => K.card / 2) (g := fun K => (K.card - 1) / 2)
            (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
          rw [this, hw'_eq]
        dsimp only [W₂] at hW2r_lt; omega)
    change countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks' X)) 0) h at hd
    rw [hw'_eq] at hd; exact hd
  set B_bad := (Finset.Icc 3 D).filter (fun h =>
    countGe a_top (h - 1) ≤ W₁ + X.card ∧ countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  have hgood : ∀ h ∈ (Finset.Icc 1 D) \ B_bad, layerW F h ≤ Δ' + layerW F_sub h := by
    intro h hh
    rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotB⟩
    have hhI := Finset.mem_Icc.mp hI
    by_cases h1 : h = 1
    · subst h1; have hd := hdrop0 1 hI; rw [ns_countGe_one_eq_length ha_v] at hd; omega
    · by_cases h2 : h = 2
      · subst h2
        have hd := hdropB 2 (by simp; omega) (by rw [ns_countGe_one_eq_length ha_v]; exact hW1r_lt)
        rw [ns_countGe_one_eq_length ha_v] at hd; omega
      · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
        have hnc := hno_Chit h hI3
        by_cases hA : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ countGe a_top h + t - 1
        · exact le_trans (le_trans hnc (max_le le_rfl hA)) (hdrop0 h hI)
        · push Not at hA
          have hgt : W₁ + X.card < countGe a_top (h - 1) := by
            by_contra hle; push Not at hle
            exact hnotB (Finset.mem_filter.mpr ⟨hI3, hle, hA⟩)
          exact le_trans (le_trans hnc (max_le (le_of_lt hA) le_rfl)) (hdropB h (by simp; omega) hgt)
  have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
    sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ') (finsetAdd S (achievableSet Ks' X)) 0) D
  have hB_sub1 : B_bad ⊆ Finset.Icc 1 D := fun h hh =>
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2⟩
  have hsum_bound : targetLFam F ≤ D * Δ' + e_sub' + targetLFam F_sub := by
    have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
    have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hB_sub1
    have hsplitR := Finset.sum_sdiff (f := fun h => Δ' + layerW F_sub h) hB_sub1
    have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ' + layerW F_sub h) = D * Δ' + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
    have hgood_sum := Finset.sum_le_sum hgood
    by_cases hB0 : B_bad = ∅
    · rw [hB0, Finset.sum_empty, Finset.sdiff_empty, add_zero] at hsplitF hsplitR
      rw [hB0, Finset.sdiff_empty] at hgood_sum
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hgood_sum, hsum_Fsub_le, hec'_W]
    · have hBne : B_bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
      have hbad_pt : ∀ h ∈ B_bad,
          layerW F h + (t - countGe b_top 2) ≤ (Δ' + layerW F_sub h) + (countGe a_top (h - 1) - countGe a_top h) := by
        intro h hh
        have hI3 := (Finset.mem_filter.mp hh).1
        have hlt := (Finset.mem_filter.mp hh).2.2
        have hnc := hno_Chit h hI3
        have hd0 := hdrop0 h (hB_sub1 hh)
        have hanti : countGe a_top h ≤ countGe a_top (h - 1) := ns_countGe_antitone a_top (by omega)
        have hcb_le_t : countGe b_top 2 ≤ t := List.length_filter_le ..
        omega
      have hbad_sum : (∑ h ∈ B_bad, layerW F h) + B_bad.card * (t - countGe b_top 2) ≤
          (∑ h ∈ B_bad, (Δ' + layerW F_sub h)) + ∑ h ∈ B_bad, (countGe a_top (h - 1) - countGe a_top h) := by
        have h := Finset.sum_le_sum hbad_pt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h
        exact h
      have htel : ∑ h ∈ B_bad, (countGe a_top (h - 1) - countGe a_top h) ≤
          countGe a_top (B_bad.min' hBne - 1) - countGe a_top D :=
        telescoping_antitone_sub_le (f := fun h => countGe a_top h)
          (fun hle => ns_countGe_antitone a_top hle) (Finset.filter_subset ..) hBne
      have hh0_le : countGe a_top (B_bad.min' hBne - 1) ≤ W₁ + X.card :=
        (Finset.mem_filter.mp (Finset.min'_mem B_bad hBne)).2.1
      have hBcard1 : 1 ≤ B_bad.card := Finset.card_pos.mpr hBne
      have h1mul : t - countGe b_top 2 ≤ B_bad.card * (t - countGe b_top 2) := by
        calc t - countGe b_top 2 = 1 * (t - countGe b_top 2) := (one_mul _).symm
          _ ≤ B_bad.card * (t - countGe b_top 2) := Nat.mul_le_mul_right _ hBcard1
      have hcb_le_t : countGe b_top 2 ≤ t := List.length_filter_le ..
      have htel_bd : countGe a_top (B_bad.min' hBne - 1) - countGe a_top D + layerW F (D + 1) ≤
          (t - countGe b_top 2) + e_sub' := by
        have h2 : W₁ + X.card + 1 ≤ t := by dsimp only [Δ', W₁, W₂, Ks₁, t] at hΔ'_lt_t ⊢; omega
        omega
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hgood_sum, hbad_sum, htel, h1mul,
        htel_bd, hsum_Fsub_le]
  refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd' hdisj' hsub' hcomp he_X
    (by dsimp only [Ks']; omega) ?_
  change targetLFam F ≤ D * ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card) + e_sub' +
    targetLFam (shiftFam n m (d + ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks' X)) 0)
  rw [hw'_eq]; exact hsum_bound

end Erdos561
