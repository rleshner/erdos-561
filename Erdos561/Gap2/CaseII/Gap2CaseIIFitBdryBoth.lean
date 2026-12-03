module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryM1
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryAux
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitNoD

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Tight `+ 3` version of `gap2_thm33_close`: `Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3`. -/
lemma gap2_thm33_tight {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 5 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hst : w + 2 ≤ s + t)
    (hSa : Sa + s ≤ 2 * w + 1) (hSb : Sb + t ≤ 2 * w + 1)
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) (hSb_e : Sb + s + t ≤ 2 * w + 2 + e)
    (hMa : Ma ≤ D - 2) (hMb : Mb ≤ D - 2) (hMsum : Ma + Mb ≤ D - 1) :
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3 := by
  by_cases hew : w ≤ e
  · by_cases hMa0 : Ma = 0
    · subst hMa0
      have h1 : Mb * t ≤ (D - 2) * w := Nat.mul_le_mul hMb ht
      have h2 : (D - 2) * w + 2 * w = D * w := by
        calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul ..).symm
          _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
      nlinarith
    · by_cases hMb0 : Mb = 0
      · subst hMb0
        have h1 : Ma * s ≤ (D - 2) * w := Nat.mul_le_mul hMa hs
        have h2 : (D - 2) * w + 2 * w = D * w := by
          calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul ..).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        nlinarith
      · have h1 : (Ma - 1) * s + (Mb - 1) * t ≤ (D - 3) * w := by
          calc (Ma - 1) * s + (Mb - 1) * t ≤ (Ma - 1) * w + (Mb - 1) * w :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
            _ = ((Ma - 1) + (Mb - 1)) * w := (Nat.add_mul ..).symm
            _ ≤ (D - 3) * w := Nat.mul_le_mul_right _ (by omega)
        have hMs : Ma * s = (Ma - 1) * s + s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma by omega), Nat.add_mul, one_mul]
        have hMt : Mb * t = (Mb - 1) * t + t := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb by omega), Nat.add_mul, one_mul]
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul ..).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
  · push Not at hew
    by_cases hMa0 : Ma = 0
    · subst hMa0
      by_cases hMb0 : Mb = 0
      · subst hMb0
        have : 3 * w ≤ D * w := Nat.mul_le_mul_right w (by omega)
        omega
      · have hMt : Mb * t = (Mb - 1) * t + t := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb by omega), Nat.add_mul, one_mul]
        have h1 : (Mb - 1) * t ≤ (D - 3) * w := Nat.mul_le_mul (by omega) ht
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul ..).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
    · by_cases hMb0 : Mb = 0
      · subst hMb0
        have hMs : Ma * s = (Ma - 1) * s + s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma by omega), Nat.add_mul, one_mul]
        have h1 : (Ma - 1) * s ≤ (D - 3) * w := Nat.mul_le_mul (by omega) hs
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul ..).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
      · by_cases hMa1 : Ma = 1
        · subst hMa1
          by_cases hMb1 : Mb = 1
          · subst hMb1
            have : 4 * w ≤ D * w := Nat.mul_le_mul_right w (by omega)
            omega
          · have hMt : Mb * t = (Mb - 2) * t + 2 * t := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb by omega), Nat.add_mul]
            have h1 : (Mb - 2) * t ≤ (D - 4) * w := Nat.mul_le_mul (by omega) ht
            have hDw : (D - 4) * w + 4 * w = D * w := by
              calc (D - 4) * w + 4 * w = (D - 4 + 4) * w := (Nat.add_mul ..).symm
                _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
            omega
        · by_cases hMb1 : Mb = 1
          · subst hMb1
            have hMs : Ma * s = (Ma - 2) * s + 2 * s := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma by omega), Nat.add_mul]
            have h1 : (Ma - 2) * s ≤ (D - 4) * w := Nat.mul_le_mul (by omega) hs
            have hDw : (D - 4) * w + 4 * w = D * w := by
              calc (D - 4) * w + 4 * w = (D - 4 + 4) * w := (Nat.add_mul ..).symm
                _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
            omega
          · have hMs : Ma * s = (Ma - 2) * s + 2 * s := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma by omega), Nat.add_mul]
            have hMt : Mb * t = (Mb - 2) * t + 2 * t := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb by omega), Nat.add_mul]
            have h1 : (Ma - 2) * s + (Mb - 2) * t ≤ (D - 5) * w := by
              calc (Ma - 2) * s + (Mb - 2) * t ≤ (Ma - 2) * w + (Mb - 2) * w :=
                    Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
                _ = ((Ma - 2) + (Mb - 2)) * w := (Nat.add_mul ..).symm
                _ ≤ (D - 5) * w := Nat.mul_le_mul_right _ (by omega)
            have hDw : (D - 5) * w + 5 * w = D * w := by
              calc (D - 5) * w + 5 * w = (D - 5 + 5) * w := (Nat.add_mul ..).symm
                _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
            omega

lemma fitBdry_k0_bothFit_on_subset {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (J : Finset ℕ) (hJ_sub : J ⊆ Finset.Icc 1 ctx.D)
    (hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
      (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0)) :
    (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (if J.card ≤ 2 then 4 * w.w_star else ctx.D * w.w_star + ctx.H.edgeSet.ncard + 3) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ t := isValidSeq_length_pos w.hb'
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_left w hfitA; rw [hKcard] at this; omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_right w hfitB; rw [hKcard] at this; omega
  have hst : w.w_star + 2 ≤ s + t := by
    have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
    have hx_le : w.x_u ≤ s := by
      dsimp only [TrappedWitness.x_u, s]
      rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
    have hy_le : w.y_v ≤ t := by
      dsimp only [TrappedWitness.y_v, t]
      rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' w.hv1
    omega
  let u : ℕ → ℕ := fun h => if hh : h ∈ J then (hJ_spec h hh).choose else 0
  let v : ℕ → ℕ := fun h => if hh : h ∈ J then (hJ_spec h hh).choose_spec.choose else 0
  have huv_J : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' (u h) + countGe w.b' (v h) ∧
      (h = ctx.D → 2 ≤ u h ∧ 2 ≤ v h) := fun h hh => by
    have hsp := (hJ_spec h hh).choose_spec.choose_spec
    have hu_eq : u h = (hJ_spec h hh).choose := dif_pos hh
    have hv_eq : v h = (hJ_spec h hh).choose_spec.choose := dif_pos hh
    rw [hu_eq, hv_eq]; exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  let a1 : ℕ := max 1 (w.a'[0]'(by omega))
  let b1 : ℕ := max 1 (w.b'[0]'(by omega))
  have ha'_le : ∀ x ∈ w.a', x ≤ a1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp w.ha'.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hb'_le : ∀ x ∈ w.b', x ≤ b1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp w.hb'.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hcountA_gt : ∀ j, a1 < j → countGe w.a' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := ha'_le w.a'[idx] (List.getElem_mem idx.isLt); omega
  have hcountB_gt : ∀ j, b1 < j → countGe w.b' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := hb'_le w.b'[idx] (List.getElem_mem idx.isLt); omega
  let P : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Q : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma : ℕ := (Finset.Icc 1 a1).sup (fun k => P k - k)
  let Mb : ℕ := (Finset.Icc 1 b1).sup (fun ℓ => Q ℓ - ℓ)
  have hMsum_J : Ma + Mb ≤ J.card - 1 := by
    have ha1_ne : (Finset.Icc 1 a1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    have hb1_ne : (Finset.Icc 1 b1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    obtain ⟨k, hk, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a1) ha1_ne (fun k => P k - k)
    obtain ⟨ℓ, hℓ, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b1) hb1_ne (fun ℓ => Q ℓ - ℓ)
    have hpref := gap2_prefix_sum_le (D := ctx.D) (a1 := a1) (b1 := b1) (δ := 0) J hJ_sub u v
      (fun h hh => Or.inr (Or.inr (by have := (huv_J h hh).2.2.1; omega)))
      (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hℓ).2
    change P k + Q ℓ ≤ J.card + (k + ℓ - 1 - 0) at hpref
    have hP_le : P k ≤ J.card := Finset.card_filter_le ..
    have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    dsimp only [Ma, Mb]; rw [hMa_eq, hMb_eq]; omega
  have hMa_le : Ma ≤ ctx.D - 2 := by
    refine Finset.sup_le (fun k hk => ?_)
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases hk1eq : k = 1
    · subst hk1eq
      have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ Finset.Icc 1 (ctx.D - 1) := by
        intro h hh
        have hhJ := (Finset.mem_filter.mp hh).1
        have hu1 := (Finset.mem_filter.mp hh).2.2
        have hIcc := Finset.mem_Icc.mp (hJ_sub hhJ)
        refine Finset.mem_Icc.mpr ⟨hIcc.1, ?_⟩
        by_contra hgt; push Not at hgt
        have hheq : h = ctx.D := by omega
        have := ((huv_J h hhJ).2.2.2.2 hheq).1; omega
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; change P 1 ≤ _ at hc; omega
    · have hP_le : P k ≤ ctx.D := by
        calc P k ≤ J.card := Finset.card_filter_le ..
          _ ≤ (Finset.Icc 1 ctx.D).card := Finset.card_le_card hJ_sub
          _ = ctx.D := by rw [Nat.card_Icc]; omega
      omega
  have hMb_le : Mb ≤ ctx.D - 2 := by
    refine Finset.sup_le (fun ℓ hℓ => ?_)
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    by_cases hℓ1eq : ℓ = 1
    · subst hℓ1eq
      have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ Finset.Icc 1 (ctx.D - 1) := by
        intro h hh
        have hhJ := (Finset.mem_filter.mp hh).1
        have hv1 := (Finset.mem_filter.mp hh).2.2
        have hIcc := Finset.mem_Icc.mp (hJ_sub hhJ)
        refine Finset.mem_Icc.mpr ⟨hIcc.1, ?_⟩
        by_contra hgt; push Not at hgt
        have hheq : h = ctx.D := by omega
        have := ((huv_J h hhJ).2.2.2.2 hheq).2; omega
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; change Q 1 ≤ _ at hc; omega
    · have hQ_le : Q ℓ ≤ ctx.D := by
        calc Q ℓ ≤ J.card := Finset.card_filter_le ..
          _ ≤ (Finset.Icc 1 ctx.D).card := Finset.card_le_card hJ_sub
          _ = ctx.D := by rw [Nat.card_Icc]; omega
      omega
  let xA : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.a' j
  let xB : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.b' j
  have hsumA_le : ∑ h ∈ J, countGe w.a' (u h) ≤ Ma * s + Sa := by
    have heq1 : ∑ h ∈ J, countGe w.a' (u h) = ∑ h ∈ J, xA (u h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xA]; rw [if_neg (by have := (huv_J h hh).1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := a1) J u
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by simp [xA]) (fun j hj => by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := a1) (x := xA) P
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := a1) (M := Ma) (x := xA) (P := P)
      (fun k hk => Finset.le_sup (f := fun k => P k - k) hk)
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hxA1 : xA 1 = s := by dsimp only [xA, s]; rw [if_neg (by omega), ns_countGe_one_eq_length w.ha']
    have hSA_eq : ∑ j ∈ Finset.Icc 1 a1, xA j = Sa :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xA]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum w.ha' (le_max_left ..) ha'_le)
    rw [hxA1] at hstep2; rw [hSA_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 a1, P k * (xA k - xA (k + 1)) ≤ Ma * s + Sa
    omega
  have hsumB_le : ∑ h ∈ J, countGe w.b' (v h) ≤ Mb * t + Sb := by
    have heq1 : ∑ h ∈ J, countGe w.b' (v h) = ∑ h ∈ J, xB (v h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xB]; rw [if_neg (by have := (huv_J h hh).2.1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := b1) J v
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by simp [xB]) (fun j hj => by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := b1) (x := xB) Q
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := b1) (M := Mb) (x := xB) (P := Q)
      (fun k hk => Finset.le_sup (f := fun k => Q k - k) hk)
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hxB1 : xB 1 = t := by dsimp only [xB, t]; rw [if_neg (by omega), ns_countGe_one_eq_length w.hb']
    have hSB_eq : ∑ j ∈ Finset.Icc 1 b1, xB j = Sb :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xB]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum w.hb' (le_max_left ..) hb'_le)
    rw [hxB1] at hstep2; rw [hSB_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 b1, Q k * (xB k - xB (k + 1)) ≤ Mb * t + Sb
    omega
  have hsum_J : (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (∑ h ∈ J, countGe w.a' (u h)) + ∑ h ∈ J, countGe w.b' (v h) := by
    have h1 := Finset.sum_le_sum (fun h hh => (huv_J h hh).2.2.2.1)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  split_ifs with hle2
  · have hM1 : Ma + Mb ≤ 1 := by omega
    have hMt : Ma * s + Mb * t ≤ w.w_star := by
      calc Ma * s + Mb * t ≤ Ma * w.w_star + Mb * w.w_star :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
        _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
        _ ≤ 1 * w.w_star := Nat.mul_le_mul_right _ hM1
        _ = w.w_star := one_mul _
    omega
  · have hJcard : J.card ≤ ctx.D := by
      have := Finset.card_le_card hJ_sub; rw [Nat.card_Icc] at this; omega
    have hMsum : Ma + Mb ≤ ctx.D - 1 := by omega
    have hthm := gap2_thm33_tight hD5 hs_le ht_le hst (by omega) (by omega) hSa_e hSb_e hMa_le hMb_le hMsum
    omega

/-- **Below-Top `bothFit` Closure (`k = 0`)**: sums `Icc 1 (ctx.D - 1)` unconditionally with zero
`E_const` used (needed by `Gap2CaseIIBelowTop`). -/
theorem fitBdry_k0_bothFit_below_top_sum_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    ∑ h ∈ Finset.Icc 1 (ctx.D - 1), layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  have hD5 := ctx.hD5
  have hw_le_Δ : w.w_star ≤ ctx.Δ := by
    have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  let J := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
    ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
  have hJ_sub1 : J ⊆ Finset.Icc 1 (ctx.D - 1) := Finset.filter_subset ..
  have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := Finset.Subset.trans hJ_sub1 (Finset.Icc_subset_Icc_right (by omega))
  have hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
      (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0) := fun h hh => by
    have hlt : h ≤ ctx.D - 1 := (Finset.mem_Icc.mp (hJ_sub1 hh)).2
    obtain ⟨u0, v0, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp hh).2
    exact ⟨u0, v0, h1, h2, h3, h4, h5, fun heq => by omega⟩
  have hcore := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJ_sub hJ_spec
  have hout : ∀ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
    have hhI := (Finset.mem_sdiff.mp hh).1
    have hnotJ := (Finset.mem_sdiff.mp hh).2
    by_cases hpos : 1 ≤ layerW ctx.F h
    · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhI).1 hpos
      by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
      · omega
      · exact False.elim (hnotJ (Finset.mem_filter.mpr ⟨hhI, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
    · omega
  have hsum_out : (∑ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h) +
      (Finset.Icc 1 (ctx.D - 1) \ J).card * w.w_star ≤
      (Finset.Icc 1 (ctx.D - 1) \ J).card * ctx.Δ := by
    have h1 := Finset.sum_le_sum hout
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
  have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub1
  have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub1
  rw [Nat.card_Icc] at hcard
  have hcard' : (Finset.Icc 1 (ctx.D - 1) \ J).card + J.card = ctx.D - 1 := by omega
  have hΔ_eq : (Finset.Icc 1 (ctx.D - 1) \ J).card * ctx.Δ + J.card * ctx.Δ = (ctx.D - 1) * ctx.Δ := by
    rw [← Nat.add_mul, hcard']
  have hw_eq : (Finset.Icc 1 (ctx.D - 1) \ J).card * w.w_star + J.card * w.w_star = (ctx.D - 1) * w.w_star := by
    rw [← Nat.add_mul, hcard']
  have hD_Δ : (ctx.D - 1) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
    calc (ctx.D - 1) * ctx.Δ + ctx.Δ = (ctx.D - 1 + 1) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.sub_add_cancel (by omega)]
  have hD_w : (ctx.D - 1) * w.w_star + w.w_star = ctx.D * w.w_star := by
    calc (ctx.D - 1) * w.w_star + w.w_star = (ctx.D - 1 + 1) * w.w_star := by ring
      _ = ctx.D * w.w_star := by rw [Nat.sub_add_cancel (by omega)]
  split_ifs at hcore with hle2
  · have h4w : 4 * w.w_star ≤ (ctx.D - 1) * w.w_star := Nat.mul_le_mul_right _ (by omega)
    omega
  · omega

/-- Full-range `bothFit` closure (`k = 0`) whenever `W_D = 0` or `Δ < W_D` (zero `E_const` used). -/
theorem fitBdry_k0_bothFit_sum_le_of_D_ne_mid {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hD_case : layerW ctx.F ctx.D = 0 ∨ ctx.Δ < layerW ctx.F ctx.D) :
    ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  have hD5 := ctx.hD5
  rcases hD_case with hD0 | hDgt
  · have hsplit : Finset.Icc 1 ctx.D = insert ctx.D (Finset.Icc 1 (ctx.D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hD0, zero_add]
    exact fitBdry_k0_bothFit_below_top_sum_le w hk0 hfitA hfitB
  · have hKcard := w.hK_card
    set s := w.a'.length; set t := w.b'.length; set Sa := w.a'.sum; set Sb := w.b'.sum
    have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
    have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
    have hs_le : s ≤ w.w_star := by omega
    have ht_le : t ≤ w.w_star := by omega
    have hdeg_in : ∀ x ∈ w.K_star, 4 ≤ degIn ctx.G w.K_star x := fun x hx => by
      have hcov := ctx.hcomp w.K_star w.hK
      have hKb := smallBdryComp_bounds ctx.hD5 ctx.hα3 hcov
      have hdeg_eq : degIn ctx.G w.K_star x + (delIntEdgesList ctx.G ctx.Ks).degree x = ctx.G.degree x := by
        have hdisj_nb : Disjoint (w.K_star.filter (fun y => ctx.G.Adj x y))
            ((delIntEdgesList ctx.G ctx.Ks).neighborFinset x) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          have hadj := (delIntEdgesList_adj_iff ctx.G ctx.Ks x y).mp ((mem_neighborFinset ..).mp hy2)
          exact hadj.2 w.K_star w.hK ⟨hx, (Finset.mem_filter.mp hy1).1⟩
        have hunion : w.K_star.filter (fun y => ctx.G.Adj x y) ∪
            (delIntEdgesList ctx.G ctx.Ks).neighborFinset x = ctx.G.neighborFinset x := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset, delIntEdgesList_adj_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
          · intro hG
            by_cases hyK : y ∈ w.K_star
            · exact Or.inl ⟨hyK, hG⟩
            · refine Or.inr ⟨hG, fun K hKm ⟨hxK, hyK'⟩ => ?_⟩
              by_cases hKe : K = w.K_star
              · exact hyK (hKe ▸ hyK')
              · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hxK hx
        have hc := Finset.card_union_of_disjoint hdisj_nb
        rw [hunion, ctx.G.card_neighborFinset_eq_degree, (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree] at hc
        exact hc.symm
      have hbd_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star :=
        le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
          (fun _ _ => Nat.zero_le _) hx) w.hbstar_deg
      have hGx : ctx.G.degree x = ctx.D := hcov.hdeg_G x hx
      dsimp only [TrappedWitness.b_star] at hbd_le
      have h3b : 3 * bdryDef ctx.G ctx.D w.K_star < ctx.D := hKb.1
      omega
    have hD_no_bdry : ∀ u0 v0 : ℕ, 1 ≤ u0 → 1 ≤ v0 → u0 + v0 = ctx.D + 1 →
        layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 →
        2 ≤ u0 ∧ 2 ≤ v0 := fun u0 v0 hu1 hv1 huv hle => by
      constructor
      · by_contra hlt; push Not at hlt
        have hu_eq : u0 = 1 := by omega
        have hv_eq : v0 = ctx.D := by omega
        rw [hu_eq, hv_eq, ns_countGe_one_eq_length w.ha'] at hle
        set Y := countGe w.b' ctx.D
        have hY_mul : (ctx.D + 1) * Y ≤ Sb + t := by
          have h1 : ctx.D * Y ≤ Sb := by
            have hfin : Sb = ∑ i : Fin w.b'.length, w.b'[i] := by
              dsimp only [Sb]; conv_lhs => rw [← List.ofFn_getElem (xs := w.b')]
              rw [List.sum_ofFn]; rfl
            rw [hfin]
            have hYeq : Y = (Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i])).card :=
              countGe_eq_card_fin w.b' ctx.D
            calc ctx.D * Y = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i]), ctx.D := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm, hYeq]
              _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i]), w.b'[i] :=
                    Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i : Fin w.b'.length, w.b'[i] := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : Y ≤ t := by
            dsimp only [Y, t]; rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' (by omega)
          have : (ctx.D + 1) * Y = ctx.D * Y + Y := by ring
          omega
        have hY_fifth : Y ≤ w.K_star.card / 5 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5)]
          have h6 : 6 * Y ≤ (ctx.D + 1) * Y := Nat.mul_le_mul_right Y (by omega)
          omega
        obtain ⟨U, hUK, hU_card, hunc⟩ := exists_partial_dom_set ctx.G w.K_star hdeg_in (by omega) hY_fifth
        have hU_lt : U.card < w.a'.length := by omega
        exact partial_dom_kills_top_star_blue (by omega) ctx.hdegG w.ha w.hb w.hArr ctx.hdegH hUK hU_lt hunc
      · by_contra hlt; push Not at hlt
        have hv_eq : v0 = 1 := by omega
        have hu_eq : u0 = ctx.D := by omega
        rw [hu_eq, hv_eq, ns_countGe_one_eq_length w.hb'] at hle
        set Xd := countGe w.a' ctx.D
        have hX_mul : (ctx.D + 1) * Xd ≤ Sa + s := by
          have h1 : ctx.D * Xd ≤ Sa := by
            have hfin : Sa = ∑ i : Fin w.a'.length, w.a'[i] := by
              dsimp only [Sa]; conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
              rw [List.sum_ofFn]; rfl
            rw [hfin]
            have hXeq : Xd = (Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i])).card :=
              countGe_eq_card_fin w.a' ctx.D
            calc ctx.D * Xd = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i]), ctx.D := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm, hXeq]
              _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i]), w.a'[i] :=
                    Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i : Fin w.a'.length, w.a'[i] := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : Xd ≤ s := by
            dsimp only [Xd, s]; rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' (by omega)
          have : (ctx.D + 1) * Xd = ctx.D * Xd + Xd := by ring
          omega
        have hX_fifth : Xd ≤ w.K_star.card / 5 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5)]
          have h6 : 6 * Xd ≤ (ctx.D + 1) * Xd := Nat.mul_le_mul_right Xd (by omega)
          omega
        obtain ⟨U, hUK, hU_card, hunc⟩ := exists_partial_dom_set ctx.G w.K_star hdeg_in (by omega) hX_fifth
        have hU_lt : U.card < w.b'.length := by omega
        exact partial_dom_kills_top_star_red (by omega) ctx.hdegG w.ha w.hb w.hArr w.hKs₁ ctx.hdegH hUK hU_lt hunc
    let J := (Finset.Icc 1 ctx.D).filter (fun h =>
      ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
        1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
        layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
    have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := Finset.filter_subset ..
    have hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
        1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
        layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
        (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0) := fun h hh => by
      obtain ⟨u0, v0, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp hh).2
      exact ⟨u0, v0, h1, h2, h3, h4, h5, fun heq => by subst heq; exact hD_no_bdry u0 v0 h1 h2 h3 h5⟩
    have hcore := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJ_sub hJ_spec
    have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
      have hhI := (Finset.mem_sdiff.mp hh).1
      have hnotJ := (Finset.mem_sdiff.mp hh).2
      by_cases hpos : 1 ≤ layerW ctx.F h
      · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhI).1 hpos
        by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
        · omega
        · exact False.elim (hnotJ (Finset.mem_filter.mpr ⟨hhI, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
      · have hw_le : w.w_star ≤ ctx.Δ := by have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
        omega
    have hsum_out : (∑ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h) +
        (Finset.Icc 1 ctx.D \ J).card * w.w_star ≤
        (Finset.Icc 1 ctx.D \ J).card * ctx.Δ := by
      have h1 := Finset.sum_le_sum hout
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
    have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub
    have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub
    rw [Nat.card_Icc] at hcard
    have hcard' : (Finset.Icc 1 ctx.D \ J).card + J.card = ctx.D := by omega
    have hΔ_eq : (Finset.Icc 1 ctx.D \ J).card * ctx.Δ + J.card * ctx.Δ = ctx.D * ctx.Δ := by
      rw [← Nat.add_mul, hcard']
    have hw_eq : (Finset.Icc 1 ctx.D \ J).card * w.w_star + J.card * w.w_star = ctx.D * w.w_star := by
      rw [← Nat.add_mul, hcard']
    split_ifs at hcore with hle2
    · have h4w : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
      omega
    · omega

end Erdos561
