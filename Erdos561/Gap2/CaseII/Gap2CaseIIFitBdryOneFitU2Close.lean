module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Branch A (`w.b'.length ≤ w.w_star`) Sub-Closures -/

private lemma fitBdry_k0_oneFit_slice_sum_close (ctx : CaseIICtx) {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hs2 : 2 ≤ w.a'.length) (ht2 : 2 ≤ w.b'.length)
    (hs_le : w.a'.length ≤ w.w_star) (ht_le : w.b'.length ≤ w.w_star)
    (hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a')
    {r ℓ₀ : ℕ} (hr2 : 2 ≤ r)
    (paid : 3 ≤ r ∨ w.b'.length + 3 ≤ w.a'.length + ctx.D + ctx.Bonus) (hr_le_D1 : r ≤ ctx.D - 1)
    (A B : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 ctx.D) (hA_card : A.card = r)
    (hunion_eq : A ∪ B = Finset.Icc 1 ctx.D) (hinter_eq : A ∩ B = Finset.Icc 1 ℓ₀)
    (u v fk : ℕ → ℕ)
    (hA_spec : ∀ h ∈ A, fk h + 1 ≤ w.a'.length + countGe w.b' h)
    (hB_spec : ∀ h ∈ B, v h ≤ ℓ₀)
    (huv_I : ∀ h ∈ Finset.Icc 1 ctx.D, 1 ≤ u h ∧ u h ≤ ctx.D ∧ 1 ≤ v h ∧ v h ≤ ctx.D ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h))
    (hfk_def : ∀ h, fk h = layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hBonus1 : 1 ≤ ctx.Bonus := ctx.hBonus_pos
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  refine goal_of_sum_fk_le w ?_
  have hsum_congr : ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) =
      ∑ h ∈ Finset.Icc 1 ctx.D, fk h := Finset.sum_congr rfl (fun h _ => (hfk_def h).symm)
  rw [hsum_congr]
  let z := w.w_star - w.a'.length
  let Sb_r := ∑ h ∈ Finset.Icc 1 r, countGe w.b' h
  have hMdef_le : (∑ h ∈ Finset.Icc 2 r, (countGe w.b' h - tauAB ctx.H 0 (h - 1))) ≤
      (r - 1) * (2 * z + 2 - excessSum w.a') := by
    calc ∑ h ∈ Finset.Icc 2 r, (countGe w.b' h - tauAB ctx.H 0 (h - 1))
        ≤ ∑ _h ∈ Finset.Icc 2 r, (2 * z + 2 - excessSum w.a') := Finset.sum_le_sum (fun h hh => by
            have hU := fitBdry_U_bound w hfitA (Finset.mem_Icc.mp hh).1
            dsimp only [z] at hU ⊢; omega)
      _ = (r - 1) * (2 * z + 2 - excessSum w.a') := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show r + 1 - 2 = r - 1 by omega]
  have hmega_raw := zero_bstar_mega_bound w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) (r := r)
    (by omega) (by rw [ha'_def]; omega) (by rw [hb'_def]; omega) (by rw [hb'_def]; omega)
  change 2 * Sb_r + 2 * w.a'.length ≤ 2 * ctx.H.edgeSet.ncard + 2 * w.w_star +
    (∑ h ∈ Finset.Icc 2 r, (countGe w.b' h - tauAB ctx.H 0 (h - 1))) + 3 at hmega_raw
  have hmul_sub : (r - 1) * (2 * z + 2 - excessSum w.a') + (r - 1) * excessSum w.a' =
      (r - 1) * (2 * z + 2) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [z]; omega)]
  have hmul_rz : (r - 1) * (2 * z + 2) + 2 * z = 2 * r * z + 2 * (r - 1) := by
    have h1 : (r - 1) * (2 * z + 2) = (r - 1) * (2 * z) + (r - 1) * 2 := Nat.mul_add ..
    have h2 : (r - 1) * (2 * z) + 2 * z = r * (2 * z) := by
      rw [show (r - 1) * (2 * z) + 2 * z = ((r - 1) + 1) * (2 * z) by rw [Nat.add_mul, one_mul],
        Nat.sub_add_cancel (by omega)]
    rw [h1]; linarith
  have h2wz : 2 * w.w_star = 2 * w.a'.length + 2 * z := by dsimp only [z]; omega
  have hmega : 2 * Sb_r + (r - 1) * excessSum w.a' ≤
      2 * ctx.H.edgeSet.ncard + 2 * r * z + 2 * (r - 1) + 3 := by
    omega
  have hsumA : ∑ h ∈ A, (fk h + 1) ≤ r * w.a'.length + Sb_r := by
    have hsub_b : ∑ h ∈ A, countGe w.b' h ≤ Sb_r :=
      sum_antitone_subset_le_Icc_u2 (fun h hh => (Finset.mem_Icc.mp (hA_sub hh)).1)
        (le_of_eq hA_card) (fun _ _ _ hij => countGe_antitone_nat w.b' hij)
    calc ∑ h ∈ A, (fk h + 1) ≤ ∑ h ∈ A, (w.a'.length + countGe w.b' h) := Finset.sum_le_sum hA_spec
      _ = r * w.a'.length + ∑ h ∈ A, countGe w.b' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hA_card, smul_eq_mul]
      _ ≤ r * w.a'.length + Sb_r := Nat.add_le_add_left hsub_b _
  let I := Finset.Icc 1 ctx.D
  have hI_card : I.card = ctx.D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have hsumRest : ∑ h ∈ I \ A, (fk h + 1) ≤ excessSum w.a' + (ctx.D - r) * w.b'.length := by
    have hS_prop : ∀ h ∈ I \ A, 2 ≤ h + 1 - ℓ₀ ∧ h + 1 - ℓ₀ ≤ u h ∧ u h ≤ ctx.D ∧
        fk h + 1 ≤ countGe w.a' (u h) + w.b'.length := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotA⟩
      have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
      have hvle := hB_spec h hB
      have hgt_l0 : ℓ₀ < h := by
        by_contra hle; push Not at hle
        have hmem : h ∈ A ∩ B := by rw [hinter_eq]; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, hle⟩
        exact hnotA (Finset.mem_inter.mp hmem).1
      have hsp := huv_I h hhI
      have hxy := hsp.2.2.2.2.2
      have hyv_w : countGe w.b' (v h) ≤ w.b'.length :=
        by rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' hsp.2.2.1
      exact ⟨by omega, by omega, hsp.2.1, by omega⟩
    have hX_le : ∑ h ∈ I \ A, countGe w.a' (u h) ≤ excessSum w.a' := by
      rw [← hX2_eq]
      calc ∑ h ∈ I \ A, countGe w.a' (u h)
          ≤ ∑ h ∈ I \ A, countGe w.a' (h + 1 - ℓ₀) :=
            Finset.sum_le_sum (fun h hh => countGe_antitone_nat w.a' (hS_prop h hh).2.1)
        _ = ∑ k ∈ (I \ A).image (fun h => h + 1 - ℓ₀), countGe w.a' k :=
            (Finset.sum_image (fun h1 hh1 h2 hh2 heq => by
              have := (hS_prop h1 hh1).1; have := (hS_prop h2 hh2).1; omega)).symm
        _ ≤ ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k := Finset.sum_le_sum_of_subset (fun k hk => by
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
            have h1 := hS_prop h hh; have h2 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2
            exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩)
    have hcard_rest : (I \ A).card = ctx.D - r := by
      rw [Finset.card_sdiff_of_subset hA_sub, hI_card, hA_card]
    calc ∑ h ∈ I \ A, (fk h + 1)
        ≤ ∑ h ∈ I \ A, (countGe w.a' (u h) + w.b'.length) := Finset.sum_le_sum (fun h hh => (hS_prop h hh).2.2.2)
      _ = (∑ h ∈ I \ A, countGe w.a' (u h)) + (ctx.D - r) * w.b'.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_rest, smul_eq_mul]
      _ ≤ excessSum w.a' + (ctx.D - r) * w.b'.length := Nat.add_le_add_right hX_le _
  have hsum_all : (∑ h ∈ I, fk h) + ctx.D = (∑ h ∈ A, (fk h + 1)) + ∑ h ∈ I \ A, (fk h + 1) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub,
        Finset.sum_add_distrib, Finset.sum_const, hI_card, smul_eq_mul, mul_one]
  have hrz_eq : r * w.a'.length + r * z = r * w.w_star := by
    rw [← Nat.mul_add]; dsimp only [z]; rw [Nat.add_sub_of_le hs_le]
  have hDw : r * w.w_star + (ctx.D - r) * w.w_star = ctx.D * w.w_star := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have rest_pos : 0 < ctx.D - r := by omega
  have save : (ctx.D-r) * w.b'.length + (w.w_star-w.b'.length) ≤ (ctx.D-r)*w.w_star := by
    have expand := Nat.mul_add (ctx.D-r) w.b'.length (w.w_star-w.b'.length)
    rw [Nat.add_sub_of_le ht_le] at expand
    have := Nat.le_mul_of_pos_left (w.w_star-w.b'.length) rest_pos
    omega
  have hmiracle : (∑ h ∈ I, fk h) + r * z + ctx.D + (w.w_star-w.b'.length) ≤
      ctx.D * w.w_star + excessSum w.a' + Sb_r := by omega
  by_cases high : 3 ≤ r
  · have mir : (∑ h ∈ I, fk h) + r*z + ctx.D ≤ ctx.D*w.w_star + excessSum w.a'+Sb_r := by omega
    have hcl := gap2_mega_miracle_close high (by omega : r+1≤ctx.D) le_rfl mir hmega
    dsimp only [I] at hcl; omega
  · have len := paid.resolve_left high
    have rtwo : r = 2 := by omega
    rw [rtwo] at hmega hmiracle
    norm_num at hmega hmiracle
    dsimp only [I] at hmiracle
    omega


private lemma fitBdry_k0_oneFit_r2_l02_Ea_small_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (w : TrappedWitness ctx 2)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hw_gt_D : ctx.D + 1 ≤ w.w_star)
    (hs2 : 2 ≤ w.a'.length) (ht2 : 2 ≤ w.b'.length)
    (hs_le : w.a'.length ≤ w.w_star) (ht_le : w.b'.length ≤ w.w_star)
    (hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a')
    (hEa_small : excessSum w.a' + 2 ≤ 3 * w.b_star)
    (u v fk : ℕ → ℕ)
    (hfk_def : ∀ h, fk h = layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card))
    (hfk1_bd : fk 1 + 1 ≤ w.a'.length + w.b'.length)
    (hfk2_bd : fk 2 + 1 ≤ w.a'.length + countGe w.b' 2)
    (hv_3D : ∀ h ∈ Finset.Icc 3 ctx.D, 2 ≤ u h ∧ (v h = 1 ∨ v h = 2) ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hb3_top : 3 * w.b_star + 1 ≤ ctx.D := by
    have := htop.hbdry3 w.K_star w.hK; dsimp only [TrappedWitness.b_star]; omega
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  refine goal_of_sum_fk_le w ?_
  have hsum_congr : ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) =
      ∑ h ∈ Finset.Icc 1 ctx.D, fk h := Finset.sum_congr rfl (fun h _ => (hfk_def h).symm)
  rw [hsum_congr]
  have hb_pos : 1 ≤ w.b_star := by omega
  have hB2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w.hK hb_pos
  have hxD1_0 : countGe w.a' (ctx.D - 1) = 0 := by
    by_contra hne
    have hmul := mul_countGe_le_excessSum w.ha' (by omega : 2 ≤ ctx.D - 1)
    have : ctx.D - 2 ≤ (ctx.D - 1 - 1) * countGe w.a' (ctx.D - 1) := by
      have : 1 ≤ countGe w.a' (ctx.D - 1) := by omega
      calc ctx.D - 2 = (ctx.D - 1 - 1) * 1 := by omega
        _ ≤ (ctx.D - 1 - 1) * countGe w.a' (ctx.D - 1) := Nat.mul_le_mul_left _ this
    omega
  have hfkD_bd : fk ctx.D + 1 ≤ w.b'.length := by
    have hvD := hv_3D ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have huD_ge : ctx.D - 1 ≤ u ctx.D := by rcases hvD.2.1 with h1 | h2 <;> omega
    have hxD_0 : countGe w.a' (u ctx.D) = 0 :=
      Nat.eq_zero_of_le_zero (hxD1_0 ▸ countGe_antitone_nat w.a' huD_ge)
    have hyv_t : countGe w.b' (v ctx.D) ≤ w.b'.length := by
      rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by rcases hvD.2.1 with h1 | h2 <;> omega)
    have hxy := hvD.2.2.2; omega
  have hS_mid : (∑ h ∈ Finset.Icc 3 (ctx.D - 1), fk h) + (ctx.D - 3) ≤
      excessSum w.a' + (ctx.D - 3) * w.b'.length := by
    have hper : ∀ h ∈ Finset.Icc 3 (ctx.D - 1), fk h + 1 ≤ countGe w.a' (h - 1) + w.b'.length := fun h hh => by
      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
      have hv_h := hv_3D h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩)
      have hu_ge : h - 1 ≤ u h := by rcases hv_h.2.1 with h1 | h2 <;> omega
      have hx_le := countGe_antitone_nat w.a' hu_ge
      have hyv_t : countGe w.b' (v h) ≤ w.b'.length := by
        rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by rcases hv_h.2.1 with h1 | h2 <;> omega)
      have hxy := hv_h.2.2.2; omega
    have hsum_a : ∑ h ∈ Finset.Icc 3 (ctx.D - 1), countGe w.a' (h - 1) ≤ excessSum w.a' := by
      rw [← hX2_eq]
      calc ∑ h ∈ Finset.Icc 3 (ctx.D - 1), countGe w.a' (h - 1)
          = ∑ k ∈ (Finset.Icc 3 (ctx.D - 1)).image (fun h => h - 1), countGe w.a' k :=
            (Finset.sum_image (fun h1 hh1 h2 hh2 heq => by
              have := (Finset.mem_Icc.mp hh1).1; have := (Finset.mem_Icc.mp hh2).1; omega)).symm
        _ ≤ ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k := Finset.sum_le_sum_of_subset (fun k hk => by
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
            have := Finset.mem_Icc.mp hh; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcard_mid : (Finset.Icc 3 (ctx.D - 1)).card = ctx.D - 3 := by rw [Nat.card_Icc]; omega
    calc (∑ h ∈ Finset.Icc 3 (ctx.D - 1), fk h) + (ctx.D - 3)
        = ∑ h ∈ Finset.Icc 3 (ctx.D - 1), (fk h + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_mid, smul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ Finset.Icc 3 (ctx.D - 1), (countGe w.a' (h - 1) + w.b'.length) := Finset.sum_le_sum hper
      _ = (∑ h ∈ Finset.Icc 3 (ctx.D - 1), countGe w.a' (h - 1)) + (ctx.D - 3) * w.b'.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_mid, smul_eq_mul]
      _ ≤ excessSum w.a' + (ctx.D - 3) * w.b'.length := Nat.add_le_add_right hsum_a _
  have hU2 := fitBdry_U_bound w hfitA (by decide : 2 ≤ 2)
  have hmega2_raw := zero_bstar_mega_bound w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) (r := 2)
    le_rfl (by rw [ha'_def]; omega) (by rw [hb'_def]; omega) (by rw [hb'_def]; omega)
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h22 : Finset.Icc 2 2 = {2} := by decide
  change 2 * (∑ h ∈ Finset.Icc 1 2, countGe w.b' h) + 2 * w.a'.length ≤
    2 * ctx.H.edgeSet.ncard + 2 * w.w_star +
    (∑ h ∈ Finset.Icc 2 2, (countGe w.b' h - tauAB ctx.H 0 (h - 1))) + 3 at hmega2_raw
  rw [h12, Finset.sum_pair (by decide), h22, Finset.sum_singleton, countGe_one_eq_length w.hb'] at hmega2_raw
  have htau01 : tauAB ctx.H 0 (2 - 1) = tauAB ctx.H 0 1 := rfl
  rw [htau01] at hU2 hmega2_raw
  have hmega2 : 2 * (w.b'.length + countGe w.b' 2) + excessSum w.a' ≤
      2 * ctx.H.edgeSet.ncard + 4 * (w.w_star - w.a'.length) + 5 := by
    have hKcard := w.hK_card; omega
  have hsplit_I : ∑ h ∈ Finset.Icc 1 ctx.D, fk h =
      fk 1 + fk 2 + (∑ h ∈ Finset.Icc 3 (ctx.D - 1), fk h) + fk ctx.D := by
    have hI1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc 2 ctx.D = insert 2 (Finset.Icc 3 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI3 : Finset.Icc 3 ctx.D = insert ctx.D (Finset.Icc 3 (ctx.D - 1)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp),
        hI3, Finset.sum_insert (by simp; omega)]
    omega
  rw [hsplit_I]
  exact fitBdry_r2_l02_Ea_small_arith hb3_top hw_gt_D hB2 hs2 hs_le ht_le hEa_small
    hfk1_bd hfk2_bd hS_mid hfkD_bd hmega2

private lemma fitBdry_tau11_cap_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star)
    (hx2_pos : 1 ≤ countGe w.a' 2)
    (hcy : (2 * w.w_star + 1 - (countGe w.a' 2 - 1) + (w.b_star - (countGe w.a' 2 - 1))) / 3 + 1 ≤
      countGe w.b' 2) :
    countGe w.b' 2 ≤
      (2 * w.w_star + 1 - (countGe w.a' 2 - 1) + (w.b_star - (countGe w.a' 2 - 1))) / 3 +
      tauAB ctx.H 1 1 := by
  have hKcard := w.hK_card
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  set t₀ := countGe w.a' 2 - 1
  have ht₀_le : t₀ ≤ w.K_star.card := by dsimp only [t₀]; omega
  have hbcap_le : noTrigBCap w.b_star 2 2 ≤ w.b_star := by
    unfold noTrigBCap; split_ifs <;> omega
  set Cap0 := starPackCapGe w.b' 2 (w.K_star.card - t₀ + (noTrigBCap w.b_star 2 2 - t₀))
  have hCap0_le : Cap0 ≤ (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / 3 := by
    refine le_trans (starPackCapGe_le_div w.b' 2 _) ?_
    exact Nat.div_le_div_right (by omega)
  have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
    (X := ctx.X) w.hbstar_deg (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) ht₀_le
    (lt_of_le_of_lt hCap0_le hcy) (by change t₀ < countGe w.a' 2; omega)
  change countGe w.a' 2 + countGe w.b' 2 ≤ Cap0 + t₀ + 1 + tauAB ctx.H 1 1 at hl43
  dsimp only [t₀] at hCap0_le hl43 ⊢; omega

lemma fitBdry_peel_blue_tight_ctx {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs1 : 1 ≤ w.a'.length)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') :
    2 * w.b'.length + excessSum w.b' + 2 * (w.a'.length - 1) +
      (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1)) ≤
      w.K_star.card + 2 * ctx.H.edgeSet.ncard := by
  have hW₁_lt : ∑ K ∈ w.Ks₁, K.card / 2 < w.a.length := by
    dsimp only [TrappedWitness.a', TrappedWitness.W₁] at hs1
    rw [List.length_drop] at hs1; omega
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  exact peelDrop_M1_blue_tight (D := ctx.D) w.ha w.hb w.hArr w.hK w.hKs₁
    (X := ctx.X) hW₁_lt (by rw [hb'_def]; exact hb_notfit)

private lemma fitBdry_S_bdry_bound_2 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs1 : 1 ≤ w.a'.length) (hs_le : w.a'.length ≤ w.w_star)
    (hbs : w.b_star + 1 ≤ w.a'.length) :
    countGe w.b' 2 ≤ (w.a'.length - 1) / 3 + (2 * w.w_star + 2 - w.a'.length) / 3 +
      tauAB ctx.H 0 1 := by
  have hS := fitBdry_S_bdry_bound w hs_le (by omega) (by decide : 2 ≤ 2)
  change countGe w.b' 2 ≤ (w.w_star - (w.w_star + 1 - w.a'.length)) / 3 +
    (w.w_star + (w.w_star + 1 - w.a'.length) + 1) / 3 + tauAB ctx.H 0 1 at hS
  have hc1 : w.w_star - (w.w_star + 1 - w.a'.length) = w.a'.length - 1 := by omega
  have hc2 : w.w_star + (w.w_star + 1 - w.a'.length) + 1 = 2 * w.w_star + 2 - w.a'.length := by omega
  rw [hc1, hc2] at hS
  exact hS

private lemma close_by_dp_tau11_ctx (ctx : CaseIICtx)
    (hall4 : ∀ h ∈ Finset.Icc 4 ctx.D, IsZOCovered ctx h)
    (f : ℕ → ℕ) (hf_def : ∀ h, f h = layerW ctx.F h - ctx.Δ)
    (hpay23 : f 2 + f 3 + 1 ≤ tauAB ctx.H 0 1 + tauAB ctx.H 1 1 + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hall4 h hh).choose else h - 1
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hall4 h hh).choose_spec.choose else 0
  have hspec4' : ∀ h ∈ Finset.Icc 4 ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    have hsp := (hall4 h hh).choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1⟩
  have hle4 : ∀ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    exact (hall4 h hh).choose_spec.choose_spec.2.2
  have hdp := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (α₂ := 0) (β₂ := 1)
    (Nat.le_trans (by decide : 3 ≤ 5) hD5) rfl ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf hspec4'
  change layerW ctx.F' 1 + tauAB ctx.H 0 1 + tauAB ctx.H 1 1 +
    ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) ≤ ctx.H.edgeSet.ncard + 1 at hdp
  have hW1_u : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hW2_le : layerW ctx.F 2 ≤ ctx.Δ + f 2 := by have := hf_def 2; omega
  have hW3_le : layerW ctx.F 3 ≤ ctx.Δ + f 3 := by have := hf_def 3; omega
  have hsum4_le : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
      (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) := Finset.sum_le_sum hle4
      _ = (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc,
            show ctx.D + 1 - 4 = ctx.D - 3 by omega]
  have hW_split : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hΔ_mul : 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
    rw [← Nat.add_mul, show 3 + (ctx.D - 3) = ctx.D by omega]
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega

private lemma fitBdry_k0_oneFit_r2_l02_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (w : TrappedWitness ctx 2)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (resolveEndpoint : 3*w.b_star ≤ excessSum w.a'+1 →
      (¬ IsZOCovered ctx 2 ∨ countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2) ∧
      w.a'.length + excessSum w.a' ≤ w.w_star)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hw_gt_D : ctx.D + 1 ≤ w.w_star)
    (hs2 : 2 ≤ w.a'.length) (ht2 : 2 ≤ w.b'.length)
    (hs_le : w.a'.length ≤ w.w_star) (ht_le : w.b'.length ≤ w.w_star)
    (hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a')
    (hYb_eq : ∑ ℓ ∈ Finset.Icc 2 ctx.D, countGe w.b' ℓ = excessSum w.b')
    {h₁ : ℕ} (hh₁_3D : h₁ ∈ Finset.Icc 3 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (u v fk : ℕ → ℕ)
    (hfk_def : ∀ h, fk h = layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card))
    (hfk1_bd : fk 1 + 1 ≤ w.a'.length + w.b'.length)
    (hfk2_bd : fk 2 + 1 ≤ w.a'.length + countGe w.b' 2)
    (hv_3D : ∀ h ∈ Finset.Icc 3 ctx.D, 2 ≤ u h ∧ (v h = 1 ∨ v h = 2) ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h)) :
    ctx.Goal := by
  by_cases hD_Ea : 3 * w.b_star ≤ excessSum w.a' + 1
  swap
  · exact fitBdry_k0_oneFit_r2_l02_Ea_small_close ctx htop w hfitA hb_notfit hw_gt_D
      hs2 ht2 hs_le ht_le hX2_eq (by omega) u v fk hfk_def hfk1_bd hfk2_bd hv_3D
  obtain ⟨blue,hsEa_le⟩ := resolveEndpoint hD_Ea
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hBonus1 : 1 ≤ ctx.Bonus := ctx.hBonus_pos
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  have hb_lt : w.b_star + 1 ≤ w.w_star := fitBdry_bstar_lt_wstar htop w
  have hb3_top : 3 * w.b_star + 1 ≤ ctx.D := by
    have := htop.hbdry3 w.K_star w.hK; dsimp only [TrappedWitness.b_star]; omega
  have hΔ_eq : (w.W₁ + w.W₂ + ctx.X.card) + w.w_star = ctx.Δ := by
    have h1 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h1 ⊢
    omega
  -- Rule out `gap2Q w_star b_star 2 < countGe w.b' 2`:
  have hy2_le_q2 : countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2 := by
    rcases blue with hnotZO2 | paid
    · by_contra hgt; push Not at hgt
      have ha1_pos : 1 ≤ countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) 1 := by
        rw [ha'_def, countGe_one_eq_length w.ha']; omega
      have hl43 := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
        w.hbstar_deg le_rfl (by decide : 2 ≤ 2) ha1_pos (by rw [hb'_def]; exact hgt)
      dsimp only at hl43
      rw [ha'_def, hb'_def, countGe_one_eq_length w.ha'] at hl43
      change w.a'.length + countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2 + 1 + tauAB ctx.H 0 1 at hl43
      have hq_le_w : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by unfold gap2Q; omega
      have hfk2_d := hfk_def 2
      exact hnotZO2 ⟨0, 1, rfl, Or.inl rfl, by omega⟩
    · exact paid
  have hy2_q_mul : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 1 + w.b_star := by
    have h1 := gap2Q_mul_le w.w_star w.b_star 2
    have h2 : 3 * countGe w.b' 2 ≤ 3 * gap2Q w.w_star w.b_star 2 := Nat.mul_le_mul_left 3 hy2_le_q2
    omega
  have hy2_w : countGe w.b' 2 ≤ w.w_star := by omega
  obtain ⟨f, hf_def⟩ : ∃ f : ℕ → ℕ, ∀ h, f h = layerW ctx.F h - ctx.Δ := ⟨_, fun _ => rfl⟩
  have hf_fk : ∀ h, f h = fk h - w.w_star := fun h => by
    rw [hf_def h, ← hΔ_eq, hfk_def h]; omega
  have hW1_le := fitBdry_k0_W1_le w hk0
  have hf1_bd : f 1 = 0 ∨ f 1 + w.w_star + 1 ≤ w.a'.length + w.b'.length := by
    by_cases h0 : f 1 = 0
    · exact Or.inl h0
    · right; rw [hf_def 1] at h0 ⊢; omega
  have hf2_bd : f 2 = 0 ∨ f 2 + w.w_star + 1 ≤ w.a'.length + countGe w.b' 2 := by
    by_cases h0 : f 2 = 0
    · exact Or.inl h0
    · right; rw [hf_fk 2] at h0 ⊢; omega
  have hZO_v1 : ∀ h ∈ Finset.Icc 3 ctx.D, v h = 1 →
      f h ≤ tauAB ctx.H 0 (h - 1) ∧ f h ≤ countGe w.a' h ∧ IsZOCovered ctx h := by
    intro h hh hv1
    have hh1 := (Finset.mem_Icc.mp hh).1
    by_cases h0 : f h = 0
    · have hleΔ : layerW ctx.F h ≤ ctx.Δ := by have := hf_def h; omega
      exact ⟨by omega, by omega, ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩⟩
    · have hsp := hv_3D h hh
      have hu_eq : u h = h := by omega
      have hxy := hsp.2.2.2
      rw [hu_eq, hv1, countGe_one_eq_length w.hb'] at hxy
      have hf_pos : 1 ≤ f h := by omega
      have hfx : f h + 1 ≤ countGe w.a' h := by rw [hf_fk h] at hf_pos ⊢; omega
      have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
        (by omega : 2 ≤ h) (by rw [ha'_def]; omega) (by rw [hb'_def]; omega)
      change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
      have hcap_b : starPackCap w.b' w.K_star.card ≤ w.w_star := by
        rw [hKcard]; exact starPackCap_le_half w.hb' w.w_star
      have htsw : tauAB ctx.H (h - 1) 0 = tauAB ctx.H 0 (h - 1) := tauAB_swap ctx.H (h - 1) 0
      have hftau : f h ≤ tauAB ctx.H 0 (h - 1) := by rw [hf_fk h] at hf_pos ⊢; omega
      refine ⟨hftau, by omega, ⟨0, h - 1, by omega, Or.inl rfl, ?_⟩⟩
      have := hf_def h; omega
  have hf_v2 : ∀ h ∈ Finset.Icc 3 ctx.D, v h = 2 →
      (f h = 0 ∨ (1 ≤ f h ∧ f h + w.w_star + 1 ≤ countGe w.a' (h - 1) + countGe w.b' 2)) ∧
      (f h = 0 → IsZOCovered ctx h) := by
    intro h hh hv2
    have hh1 := (Finset.mem_Icc.mp hh).1
    have hsp := hv_3D h hh
    have hu_eq : u h = h - 1 := by omega
    have hxy := hsp.2.2.2
    rw [hu_eq, hv2] at hxy
    refine ⟨?_, fun h0 => ⟨0, h - 1, by omega, Or.inl rfl, by have := hf_def h; omega⟩⟩
    by_cases h0 : f h = 0
    · exact Or.inl h0
    · right; refine ⟨by omega, ?_⟩; rw [hf_fk h] at h0 ⊢; omega
  obtain ⟨S_x4, hSx4_def⟩ : ∃ S_x4, S_x4 = ∑ k ∈ Finset.Icc 4 ctx.D, countGe w.a' k := ⟨_, rfl⟩
  obtain ⟨S_f4, hSf4_def⟩ : ∃ S_f4, S_f4 = ∑ h ∈ Finset.Icc 4 ctx.D, f h := ⟨_, rfl⟩
  obtain ⟨S_tau4, hStau4_def⟩ : ∃ S_tau4, S_tau4 = ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H 0 (h - 1) := ⟨_, rfl⟩
  have hx_sum4 : countGe w.a' 2 + countGe w.a' 3 + S_x4 ≤ excessSum w.a' := by
    have h1 : Finset.Icc 2 ctx.D = insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← hX2_eq, h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← hSx4_def]
    omega
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  have hx3_2 : countGe w.a' 3 ≤ countGe w.a' 2 := countGe_antitone_nat w.a' (by decide)
  have hy2_t : countGe w.b' 2 ≤ w.b'.length := by
    rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by decide)
  have hy2_Eb : countGe w.b' 2 ≤ excessSum w.b' := by
    rw [← hYb_eq]
    exact Finset.single_le_sum (f := fun ℓ => countGe w.b' ℓ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hf3_bd : (f 3 ≤ tauAB ctx.H 0 2 ∧ f 3 ≤ countGe w.a' 2) ∨
      f 3 = 0 ∨ f 3 + w.w_star + 1 ≤ countGe w.a' 2 + countGe w.b' 2 := by
    have h3_in : 3 ∈ Finset.Icc 3 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rcases (hv_3D 3 h3_in).2.1 with hv1 | hv2
    · obtain ⟨htau, hfx3, _⟩ := hZO_v1 3 h3_in hv1
      exact Or.inl ⟨htau, le_trans hfx3 hx3_2⟩
    · rcases (hf_v2 3 h3_in hv2).1 with h0 | ⟨_, hgt⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr hgt)
  have hall4_ZO_of_hi : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1 →
      ∀ h ∈ Finset.Icc 4 ctx.D, IsZOCovered ctx h := by
    intro hhi h hh
    have hh3 : h ∈ Finset.Icc 3 ctx.D :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
    rcases (hv_3D h hh3).2.1 with hv1 | hv2
    · exact (hZO_v1 h hh3 hv1).2.2
    · have ⟨hbd, hzo0⟩ := hf_v2 h hh3 hv2
      apply hzo0
      rcases hbd with h0 | ⟨hf_pos, hgt⟩
      · exact h0
      · exfalso
        have hx_le : countGe w.a' (h - 1) ≤ countGe w.a' 3 :=
          countGe_antitone_nat w.a' (by have := (Finset.mem_Icc.mp hh).1; omega)
        omega
  have hf3_pos_of_hi : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1 →
      1 ≤ f 3 ∧ f 3 + w.w_star + 1 ≤ countGe w.a' 2 + countGe w.b' 2 := by
    intro hhi
    have h4ZO := hall4_ZO_of_hi hhi
    have hh₁_eq3 : h₁ = 3 := by
      by_contra hne
      have hh₁4 : h₁ ∈ Finset.Icc 4 ctx.D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh₁_3D).1; omega, (Finset.mem_Icc.mp hh₁_3D).2⟩
      exact hnotZO₁ (h4ZO h₁ hh₁4)
    have hnotZO3 : ¬ IsZOCovered ctx 3 := hh₁_eq3 ▸ hnotZO₁
    have h3_in : 3 ∈ Finset.Icc 3 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rcases (hv_3D 3 h3_in).2.1 with hv1 | hv2
    · exact absurd (hZO_v1 3 h3_in hv1).2.2 hnotZO3
    · obtain ⟨hbd, hzo0⟩ := hf_v2 3 h3_in hv2
      rcases hbd with h0 | ⟨hf_pos, hgt⟩
      · exact absurd (hzo0 h0) hnotZO3
      · exact ⟨hf_pos, hgt⟩
  have hSf4_tau : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1 → S_f4 ≤ S_tau4 ∧ S_f4 ≤ S_x4 := by
    intro hhi
    have hper : ∀ h ∈ Finset.Icc 4 ctx.D, f h ≤ tauAB ctx.H 0 (h - 1) ∧ f h ≤ countGe w.a' h := by
      intro h hh
      have hh3 : h ∈ Finset.Icc 3 ctx.D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
      rcases (hv_3D h hh3).2.1 with hv1 | hv2
      · have t0 := hZO_v1 h hh3 hv1; exact ⟨t0.1, t0.2.1⟩
      · rcases (hf_v2 h hh3 hv2).1 with h0 | ⟨hf_pos, hgt⟩
        · rw [h0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        · exfalso
          have hx_le : countGe w.a' (h - 1) ≤ countGe w.a' 3 :=
            countGe_antitone_nat w.a' (by have := (Finset.mem_Icc.mp hh).1; omega)
          omega
    rw [hSf4_def, hStau4_def, hSx4_def]
    exact ⟨Finset.sum_le_sum (fun h hh => (hper h hh).1),
      Finset.sum_le_sum (fun h hh => (hper h hh).2)⟩
  have hSf4_sum : w.w_star + 2 ≤ countGe w.a' 3 + countGe w.b' 2 →
      S_f4 + w.w_star + 1 ≤ countGe w.a' 3 + countGe w.b' 2 + S_x4 := by
    intro hbig
    rw [hSf4_def, hSx4_def]
    refine sum_f4_telescoping_le hD5 hy2_w f (fun k => countGe w.a' k) v
      (fun _ _ _ hij => countGe_antitone_nat w.a' hij) hbig
      (fun h hh => (hv_3D h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
        (Finset.mem_Icc.mp hh).2⟩)).2.1)
      (fun h hh hv1 => (hZO_v1 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
        (Finset.mem_Icc.mp hh).2⟩) hv1).2.1)
      (fun h hh hv2 => ?_)
    rcases (hf_v2 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
      (Finset.mem_Icc.mp hh).2⟩) hv2).1 with h0 | ⟨_, hgt⟩
    · exact Or.inl h0
    · exact Or.inr hgt
  obtain ⟨cap, hcap_def⟩ : ∃ cap,
      cap = (2 * w.w_star + 1 - (countGe w.a' 2 - 1) + (w.b_star - (countGe w.a' 2 - 1))) / 3 := ⟨_, rfl⟩
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = (w.a'.length - 1) / 3 := ⟨_, rfl⟩
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = (2 * w.w_star + 2 - w.a'.length) / 3 := ⟨_, rfl⟩
  have hcap_le : 1 ≤ countGe w.a' 2 → countGe w.a' 2 ≤ w.b_star →
      3 * cap + 2 * countGe w.a' 2 ≤ 2 * w.w_star + 3 + w.b_star := by
    intro _ _; rw [hcap_def]; omega
  have hcap_ge : 1 ≤ countGe w.a' 2 → countGe w.a' 2 ≤ w.b_star →
      2 * w.w_star + 3 + w.b_star ≤ 3 * cap + 2 * countGe w.a' 2 + 2 := by
    intro _ _; rw [hcap_def]; omega
  have hcap_le0 : 1 ≤ countGe w.a' 2 → w.b_star + 1 ≤ countGe w.a' 2 →
      3 * cap + countGe w.a' 2 ≤ 2 * w.w_star + 2 := by
    intro _ _; rw [hcap_def]; omega
  have hcap_ge0 : 1 ≤ countGe w.a' 2 → w.b_star + 1 ≤ countGe w.a' 2 →
      2 * w.w_star + 2 ≤ 3 * cap + countGe w.a' 2 + 2 := by
    intro _ _; rw [hcap_def]; omega
  have hs1_le : 3 * s1 + 1 ≤ w.a'.length := by rw [hs1_def]; omega
  have hs2_le : 3 * s2 + w.a'.length ≤ 2 * w.w_star + 2 := by rw [hs2_def]; omega
  have htau0 : countGe w.b' 2 + excessSum w.a' + 2 * w.a'.length ≤
      2 * w.w_star + 2 + tauAB ctx.H 0 1 := by
    have hU := fitBdry_U_bound w hfitA (by decide : 2 ≤ 2)
    have ht01 : tauAB ctx.H 0 (2 - 1) = tauAB ctx.H 0 1 := rfl
    rw [ht01] at hU; omega
  have htau0_S : w.b_star + 1 ≤ w.a'.length → countGe w.b' 2 ≤ s1 + s2 + tauAB ctx.H 0 1 := by
    intro hbs
    rw [hs1_def, hs2_def]
    exact fitBdry_S_bdry_bound_2 w (by omega) hs_le hbs
  have hpeel_raw := fitBdry_peel_blue_tight_ctx w (by omega) hb_notfit
  have htau_split : ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) =
      tauAB ctx.H 0 1 + tauAB ctx.H 0 2 + S_tau4 := by
    have h1 : Finset.Icc 2 ctx.D = insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← hStau4_def]
    exact (Nat.add_assoc _ _ _).symm
  have hpeel : 2 * w.b'.length + excessSum w.b' + 2 * w.a'.length +
      tauAB ctx.H 0 1 + tauAB ctx.H 0 2 + S_tau4 ≤
      2 * w.w_star + 3 + 2 * ctx.H.edgeSet.ncard := by
    rw [htau_split] at hpeel_raw; omega
  have heb1 := fitBdry_oneFit_eb1 w hb_notfit
  have htau11 : 1 ≤ countGe w.a' 2 → cap + 1 ≤ countGe w.b' 2 →
      countGe w.b' 2 ≤ cap + tauAB ctx.H 1 1 := by
    intro hx2_pos hcy
    rw [hcap_def] at hcy ⊢
    exact fitBdry_tau11_cap_ge w hs_le hx2_pos hcy
  rcases fitBdry_r2_l02_yle_arith hD5 hw_gt_D hb3_top hBonus1 hs2 hs_le ht_le hy2_t hy2_q_mul
      hcap_le hcap_ge hcap_le0 hcap_ge0 hs1_le hs2_le (by omega) hy2_Eb hsEa_le hD_Ea hx_sum4
      hx2_s hx3_2 hf1_bd hf2_bd hf3_bd hf3_pos_of_hi hSf4_tau hSf4_sum htau0 htau0_S
      hpeel (by omega) htau11 with hdirect | ⟨hx3_hi, hpay23⟩
  · have hper : ∀ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.Δ + f h := fun h _ => by
      have := hf_def h; omega
    have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
        ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
      calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (ctx.Δ + f h) := Finset.sum_le_sum hper
        _ = ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hf_split : ∑ h ∈ Finset.Icc 1 ctx.D, f h = f 1 + f 2 + f 3 + S_f4 := by
      have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ← hSf4_def]
      ring
    have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
      have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    omega
  · exact close_by_dp_tau11_ctx ctx (hall4_ZO_of_hi hx3_hi) f hf_def hpay23

theorem fitBdry_k0_oneFit_short (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (counts : ctx.D < w.w_star → w.a'.length + w.b'.length + countGe w.a' 2 + 1 ≤ 2*w.w_star + ctx.D + ctx.Bonus)
    (endpoint : h₀ = 2 → ctx.D < w.w_star → w.a'.length+ctx.D+ctx.Bonus < w.b'.length+3 → 3*w.b_star ≤ excessSum w.a'+1 →
      (¬ IsZOCovered ctx h₀ ∨ countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2) ∧
      w.a'.length + excessSum w.a' ≤ w.w_star)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_le : w.b'.length ≤ w.w_star)
    {h₁ U₁ V₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hU₁ : 2 ≤ U₁) (hV₁ : 1 ≤ V₁) (hUV₁ : U₁ + V₁ = h₁ + 1)
    (hle₁ : layerW ctx.F h₁ + w.w_star ≤ ctx.Δ + (countGe w.a' U₁ + countGe w.b' V₁ - 1))
    (hV₁_eq1 : V₁ = 1 → countGe w.a' h₁ = 0) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hBonus1 : 1 ≤ ctx.Bonus := ctx.hBonus_pos
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hv₀_eq : w.v = h₀ := by have := w.huv; omega
  have hxu_eq : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_one_eq_length w.ha']
  have hyv_eq : w.y_v = countGe w.b' h₀ := by
    dsimp only [TrappedWitness.y_v]; rw [hv₀_eq]
  have hWh₀ := w.hWh_sub_Δ
  have hyh₀_le_t : countGe w.b' h₀ ≤ w.b'.length := by
    rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by have := w.hv1; omega)
  have hst_lo : w.w_star + 2 ≤ w.a'.length + w.b'.length := by omega
  have hs2 : 2 ≤ w.a'.length := by omega
  have ht2 : 2 ≤ w.b'.length := by omega
  have hh₀_bounds := w.hh_bounds
  have hh₁_bounds := Finset.mem_Icc.mp hh₁
  have hh₁_ne_h₀ : h₁ ≠ h₀ := by intro heq; subst heq; omega
  have hV₁_ge2 : 2 ≤ V₁ := by
    by_contra hlt; have hV1 : V₁ = 1 := by omega
    have hUeq : U₁ = h₁ := by omega
    have ha0 := hV₁_eq1 hV1
    rw [hUeq, ha0, hV1, countGe_one_eq_length w.hb'] at hle₁
    omega
  let Δ' := w.W₁ + w.W₂ + ctx.X.card
  have hΔ_eq : Δ' + w.w_star = ctx.Δ := by
    have h1 := w.hsumΔ
    dsimp only [Δ', TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h1 ⊢
    omega
  let fk : ℕ → ℕ := fun h => layerW ctx.F h - Δ'
  have hseq_le := caseII_seq_le_D ctx w.hmem
  have ha'_le : ∀ z ∈ w.a', z ≤ ctx.D := fun z hz => hseq_le.1 z (List.mem_of_mem_drop hz)
  have hb'_le : ∀ z ∈ w.b', z ≤ ctx.D := fun z hz => hseq_le.2 z (List.mem_of_mem_drop hz)
  let x : ℕ → ℕ := fun k => if k = 0 then 0 else countGe w.a' k
  let y : ℕ → ℕ := fun ℓ => if ℓ = 0 then 0 else countGe w.b' ℓ
  have hx_ant : ∀ k, 1 ≤ k → k ≤ ctx.D → x (k + 1) ≤ x k := fun k hk1 _ => by
    simp only [x, if_neg (by omega : k + 1 ≠ 0), if_neg (by omega : k ≠ 0)]
    exact countGe_antitone_nat w.a' (by omega)
  have hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ctx.D → y (ℓ + 1) ≤ y ℓ := fun ℓ hℓ1 _ => by
    simp only [y, if_neg (by omega : ℓ + 1 ≠ 0), if_neg (by omega : ℓ ≠ 0)]
    exact countGe_antitone_nat w.b' (by omega)
  have hx_gt : ∀ j, ctx.D < j → x j = 0 := fun j hj => by
    simp only [x, if_neg (by omega : j ≠ 0)]
    exact countGe_eq_zero_of_head_lt w.ha' (lt_of_le_of_lt (ha'_le _ (List.getElem_mem _)) hj)
  have hy_gt : ∀ j, ctx.D < j → y j = 0 := fun j hj => by
    simp only [y, if_neg (by omega : j ≠ 0)]
    exact countGe_eq_zero_of_head_lt w.hb' (lt_of_le_of_lt (hb'_le _ (List.getElem_mem _)) hj)
  have hx1 : x 1 = w.a'.length := by simp [x, countGe_one_eq_length w.ha']
  have hy1 : y 1 = w.b'.length := by simp [y, countGe_one_eq_length w.hb']
  have hSa_sum : ∑ k ∈ Finset.Icc 1 ctx.D, countGe w.a' k = w.a'.length + excessSum w.a' := by
    rw [sum_Icc_countGe_eq_sum w.ha' (by omega) ha'_le, list_sum_eq_len_add_excessSum w.ha']
  have hSb_sum : ∑ ℓ ∈ Finset.Icc 1 ctx.D, countGe w.b' ℓ = w.b'.length + excessSum w.b' := by
    rw [sum_Icc_countGe_eq_sum w.hb' (by omega) hb'_le, list_sum_eq_len_add_excessSum w.hb']
  have hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a' := by
    have hsp : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs1 := hSa_sum
    rw [hsp, Finset.sum_insert (by simp), countGe_one_eq_length w.ha'] at hs1; omega
  have hYb_eq : ∑ ℓ ∈ Finset.Icc 2 ctx.D, countGe w.b' ℓ = excessSum w.b' := by
    have hsp : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs1 := hSb_sum
    rw [hsp, Finset.sum_insert (by simp), countGe_one_eq_length w.hb'] at hs1; omega
  have hx_sum : ∑ k ∈ Finset.Icc 1 ctx.D, x k = excessSum w.a' + w.a'.length := by
    have hcongr : ∑ k ∈ Finset.Icc 1 ctx.D, x k = ∑ k ∈ Finset.Icc 1 ctx.D, countGe w.a' k :=
      Finset.sum_congr rfl (fun k hk => if_neg (by have := (Finset.mem_Icc.mp hk).1; omega))
    rw [hcongr, hSa_sum, add_comm]
  have hy_sum : ∑ ℓ ∈ Finset.Icc 1 ctx.D, y ℓ = excessSum w.b' + w.b'.length := by
    have hcongr : ∑ ℓ ∈ Finset.Icc 1 ctx.D, y ℓ = ∑ ℓ ∈ Finset.Icc 1 ctx.D, countGe w.b' ℓ :=
      Finset.sum_congr rfl (fun ℓ hℓ => if_neg (by have := (Finset.mem_Icc.mp hℓ).1; omega))
    rw [hcongr, hSb_sum, add_comm]
  have heb1 := fitBdry_oneFit_eb1 w hb_notfit
  -- Subbranch 1: some layer in `Icc 1 D` has `fk hz = 0`:
  by_cases hzero : ∃ hz ∈ Finset.Icc 1 ctx.D, fk hz = 0
  · refine goal_of_sum_fk_le w ?_
    change ∑ h ∈ Finset.Icc 1 ctx.D, fk h ≤ ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus
    obtain ⟨hz, hhz, hfkz0⟩ := hzero
    let J := (Finset.Icc 1 ctx.D).filter (fun h => 1 ≤ fk h)
    have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := Finset.filter_subset ..
    have hsum_eq : ∑ h ∈ Finset.Icc 1 ctx.D, fk h = ∑ h ∈ J, fk h := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ctx.D) (fun h => 1 ≤ fk h)]
      have h0 : ∑ h ∈ (Finset.Icc 1 ctx.D).filter (fun h => ¬ 1 ≤ fk h), fk h = 0 :=
        Finset.sum_eq_zero (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
      rw [h0, add_zero]
    have hh₀_in_J : h₀ ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hh₀_bounds.2⟩, ?_⟩
      dsimp only [fk]; omega
    have hJ_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨h₀, hh₀_in_J⟩
    have hJ_card_le : J.card ≤ ctx.D - 1 := by
      have hsub_er : J ⊆ (Finset.Icc 1 ctx.D).erase hz := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhI, hpos⟩
        exact Finset.mem_erase.mpr ⟨by intro heq; subst heq; omega, hhI⟩
      have hcard_er : ((Finset.Icc 1 ctx.D).erase hz).card = ctx.D - 1 := by
        have := Finset.card_erase_add_one hhz; rw [Nat.card_Icc] at this; omega
      exact hcard_er ▸ Finset.card_le_card hsub_er
    have hex_uv : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ u0 ≤ ctx.D ∧ 1 ≤ v0 ∧ v0 ≤ ctx.D ∧
        u0 + v0 = h + 1 ∧ fk h + 1 ≤ x u0 + y v0 := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hfk1⟩
      have hh1 := (Finset.mem_Icc.mp hhI).1; have hhD := (Finset.mem_Icc.mp hhI).2
      have hWpos : 1 ≤ layerW ctx.F h := by dsimp only [fk] at hfk1; omega
      obtain ⟨u0, v0, hu1', hv1', huv, hle⟩ := fitBdry_k0_UV_le w hk0 hh1 hWpos
      refine ⟨u0, v0, hu1', by omega, hv1', by omega, huv, ?_⟩
      simp only [x, y, if_neg (by omega : u0 ≠ 0), if_neg (by omega : v0 ≠ 0)]
      dsimp only [fk] at hfk1 ⊢; omega
    let uJ : ℕ → ℕ := fun h => if hh : h ∈ J then (hex_uv h hh).choose else 1
    let vJ : ℕ → ℕ := fun h => if hh : h ∈ J then (hex_uv h hh).choose_spec.choose else 1
    have huvJ : ∀ h ∈ J, 1 ≤ uJ h ∧ uJ h ≤ ctx.D ∧ 1 ≤ vJ h ∧ vJ h ≤ ctx.D ∧ uJ h + vJ h = h + 1 := by
      intro h hh; simp only [uJ, vJ, dif_pos hh]
      have hsp := (hex_uv h hh).choose_spec.choose_spec
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
    have hab := abel_on_subset_u2 (by omega : 1 ≤ ctx.D) J hJ_sub uJ vJ huvJ x y
      hx_ant rfl hx_gt hy_ant rfl hy_gt
    dsimp only at hab
    rw [hx1, hy1, hx_sum, hy_sum] at hab
    let Ma := (Finset.Icc 1 ctx.D).sup (fun k => (J.filter (fun h => 1 ≤ uJ h ∧ uJ h ≤ k)).card - k)
    let Mb := (Finset.Icc 1 ctx.D).sup (fun ℓ => (J.filter (fun h => 1 ≤ vJ h ∧ vJ h ≤ ℓ)).card - ℓ)
    have hfk_le_xy : (∑ h ∈ J, fk h) + J.card ≤ ∑ h ∈ J, (x (uJ h) + y (vJ h)) := by
      calc (∑ h ∈ J, fk h) + J.card = ∑ h ∈ J, (fk h + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ h ∈ J, (x (uJ h) + y (vJ h)) := Finset.sum_le_sum (fun h hh => by
            simp only [uJ, vJ, dif_pos hh]; exact (hex_uv h hh).choose_spec.choose_spec.2.2.2.2.2)
    have hMs_le : Ma * w.a'.length + Mb * w.b'.length ≤ (ctx.D - 2) * w.w_star := by
      calc Ma * w.a'.length + Mb * w.b'.length ≤ Ma * w.w_star + Mb * w.w_star :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
        _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
        _ ≤ (ctx.D - 2) * w.w_star := Nat.mul_le_mul_right _ (by have := hab.1; omega)
    have hD_split : (ctx.D - 2) * w.w_star + 2 * w.w_star = ctx.D * w.w_star := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hab2 := hab.2
    change (∑ h ∈ J, (x (uJ h) + y (vJ h))) + _ ≤
      Ma * w.a'.length + Mb * w.b'.length + (excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) at hab2
    rw [hsum_eq]; omega
  -- Subbranch 2: `∀ h ∈ Icc 1 D, 1 ≤ fk h`:
  push Not at hzero
  have hall_fk : ∀ h ∈ Finset.Icc 1 ctx.D, 1 ≤ fk h := fun h hh => Nat.pos_of_ne_zero (hzero h hh)
  let I := Finset.Icc 1 ctx.D
  have hI_card : I.card = ctx.D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have hex_other : ∀ h ∈ I, h ≠ 1 → h ≠ h₁ → ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h) →
      ∃ u0 v0 : ℕ, 2 ≤ u0 ∧ u0 ≤ ctx.D ∧ 1 ≤ v0 ∧ v0 ≤ ctx.D ∧
        u0 + v0 = h + 1 ∧ fk h + 1 ≤ countGe w.a' u0 + countGe w.b' v0 := by
    intro h hh _ _ hnot1
    have hh1 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hfk1 := hall_fk h hh
    have hWpos : 1 ≤ layerW ctx.F h := by dsimp only [fk] at hfk1; omega
    obtain ⟨u0, v0, hu1', hv1', huv, hle⟩ := fitBdry_k0_UV_le w hk0 hh1 hWpos
    have hfk_le : fk h + 1 ≤ countGe w.a' u0 + countGe w.b' v0 := by
      dsimp only [fk] at hfk1 ⊢; omega
    have hu2 : 2 ≤ u0 := by
      by_contra hlt; have hu_eq : u0 = 1 := by omega
      have hv_eq : v0 = h := by omega
      rw [hu_eq, hv_eq, countGe_one_eq_length w.ha'] at hfk_le
      exact hnot1 hfk_le
    exact ⟨u0, v0, hu2, by omega, hv1', by omega, huv, hfk_le⟩
  let u : ℕ → ℕ := fun h =>
    if heq1 : h = 1 then 1
    else if heqh1 : h = h₁ then U₁
    else if hnot1 : ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h) then
      if hh : h ∈ I then (hex_other h hh heq1 heqh1 hnot1).choose else 1
    else 1
  let v : ℕ → ℕ := fun h =>
    if heq1 : h = 1 then 1
    else if heqh1 : h = h₁ then V₁
    else if hnot1 : ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h) then
      if hh : h ∈ I then (hex_other h hh heq1 heqh1 hnot1).choose_spec.choose else 1
    else h
  have hW1_le := fitBdry_k0_W1_le w hk0
  have huv_spec : ∀ h ∈ I, 1 ≤ u h ∧ u h ≤ ctx.D ∧ 1 ≤ v h ∧ v h ≤ ctx.D ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h) := by
    intro h hh
    have hh1 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hfk1 := hall_fk h hh
    by_cases heq1 : h = 1
    · subst heq1
      have hu1_eq : u 1 = 1 := rfl
      have hv1_eq : v 1 = 1 := rfl
      rw [hu1_eq, hv1_eq, countGe_one_eq_length w.ha', countGe_one_eq_length w.hb']
      refine ⟨le_rfl, by omega, le_rfl, by omega, rfl, ?_⟩
      dsimp only [fk] at hfk1 hW1_le ⊢; omega
    · by_cases heqh1 : h = h₁
      · subst heqh1
        simp only [u, v, dif_neg heq1, ↓reduceDIte]
        refine ⟨by omega, by omega, by omega, by omega, hUV₁, ?_⟩
        dsimp only [fk] at hfk1 ⊢; omega
      · by_cases hnot1 : ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h)
        · simp only [u, v, dif_neg heq1, dif_neg heqh1, dif_pos hnot1, dif_pos hh]
          have hsp := (hex_other h hh heq1 heqh1 hnot1).choose_spec.choose_spec
          exact ⟨by omega, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
        · push Not at hnot1
          simp only [u, v, dif_neg heq1, dif_neg heqh1, dif_neg (not_not.mpr hnot1),
            countGe_one_eq_length w.ha']
          exact ⟨le_rfl, by omega, by omega, hhD, by omega, hnot1⟩
  have huv_I : ∀ h ∈ I, 1 ≤ u h ∧ u h ≤ ctx.D ∧ 1 ≤ v h ∧ v h ≤ ctx.D ∧ u h + v h = h + 1 :=
    fun h hh => ⟨(huv_spec h hh).1, (huv_spec h hh).2.1, (huv_spec h hh).2.2.1,
      (huv_spec h hh).2.2.2.1, (huv_spec h hh).2.2.2.2.1⟩
  have hab := abel_on_subset_u2 (by omega : 1 ≤ ctx.D) I (Finset.Subset.refl _) u v huv_I x y
    hx_ant rfl hx_gt hy_ant rfl hy_gt
  dsimp only at hab
  rw [hI_card, hx1, hy1, hx_sum, hy_sum] at hab
  let Pa : ℕ → ℕ := fun k => (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Pb : ℕ → ℕ := fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma := (Finset.Icc 1 ctx.D).sup (fun k => Pa k - k)
  let Mb := (Finset.Icc 1 ctx.D).sup (fun ℓ => Pb ℓ - ℓ)
  let Abad := ∑ k ∈ (Finset.Icc 1 ctx.D).filter (fun k => Pa k - k < Ma), (x k - x (k + 1))
  have hab1 : Ma + Mb ≤ ctx.D - 1 := hab.1
  have hab2 : (∑ h ∈ I, (x (u h) + y (v h))) + Abad ≤
      Ma * w.a'.length + Mb * w.b'.length + (excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) := hab.2
  have hsum_fk_xy : (∑ h ∈ I, fk h) + ctx.D ≤ ∑ h ∈ I, (x (u h) + y (v h)) := by
    calc (∑ h ∈ I, fk h) + ctx.D = ∑ h ∈ I, (fk h + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hI_card, smul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ I, (x (u h) + y (v h)) := Finset.sum_le_sum (fun h hh => by
          have hsp := huv_spec h hh
          simp only [x, y, if_neg (by omega : u h ≠ 0), if_neg (by omega : v h ≠ 0)]
          exact hsp.2.2.2.2.2)
  let A := I.filter (fun h => 1 ≤ u h ∧ u h ≤ 1)
  let r := A.card
  have hA_card : A.card = r := rfl
  have h1_in_A : 1 ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    have hu1_eq : u 1 = 1 := rfl
    rw [hu1_eq]; exact ⟨le_rfl, le_rfl⟩
  have hh₀_in_A : h₀ ∈ A := by
    have hh₀I : h₀ ∈ I := Finset.mem_Icc.mpr ⟨by omega, hh₀_bounds.2⟩
    have hh₀_ne1 : h₀ ≠ 1 := by omega
    have hh₀_neh1 : h₀ ≠ h₁ := Ne.symm hh₁_ne_h₀
    have hfk0_le : fk h₀ + 1 ≤ w.a'.length + countGe w.b' h₀ := by dsimp only [fk]; omega
    refine Finset.mem_filter.mpr ⟨hh₀I, ?_⟩
    have hnot : ¬ ¬ (fk h₀ + 1 ≤ w.a'.length + countGe w.b' h₀) := not_not.mpr hfk0_le
    simp only [u, dif_neg hh₀_ne1, dif_neg hh₀_neh1, dif_neg hnot]
    exact ⟨le_rfl, le_rfl⟩
  have hr_ge2 : 2 ≤ r := by
    have hsub : ({1, h₀} : Finset ℕ) ⊆ A := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact h1_in_A
      · rw [Finset.mem_singleton.mp hz2]; exact hh₀_in_A
    have hcard2 : ({1, h₀} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    have := Finset.card_le_card hsub; rw [hcard2, hA_card] at this; exact this
  have hh₁_not_A : h₁ ∉ A := by
    intro hm
    have hu_le1 := (Finset.mem_filter.mp hm).2.2
    have heq1 : h₁ ≠ 1 := by omega
    simp only [u, dif_neg heq1, ↓reduceDIte] at hu_le1
    omega
  have hr_le_D1 : r ≤ ctx.D - 1 := by
    have hsub : A ⊆ I.erase h₁ := fun z hz =>
      Finset.mem_erase.mpr ⟨fun heq => hh₁_not_A (heq ▸ hz), (Finset.mem_filter.mp hz).1⟩
    have hcard_er : (I.erase h₁).card = ctx.D - 1 := by
      have hh₁I : h₁ ∈ I := Finset.mem_Icc.mpr ⟨by omega, hh₁_bounds.2⟩
      have := Finset.card_erase_add_one hh₁I; rw [hI_card] at this; omega
    have := Finset.card_le_card hsub; rw [hcard_er, hA_card] at this; exact this
  have hr1_le_Ma : r - 1 ≤ Ma := by
    have h1I : 1 ∈ Finset.Icc 1 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact Finset.le_sup (f := fun k => Pa k - k) h1I
  -- Easy Exit 2a: `w_star ≤ D ∨ Ma + Mb ≤ D - 2`:
  by_cases heasy : Ma + Mb ≤ ctx.D - 2 ∨ (Ma + Mb ≤ ctx.D - 1 ∧ w.w_star ≤ ctx.D)
  · refine goal_of_sum_fk_le w ?_
    have hcl := gap2_eb1_close (D := ctx.D) (w := w.w_star) (s := w.a'.length) (t := w.b'.length)
      (Sa := excessSum w.a' + w.a'.length) (Sb := excessSum w.b' + w.b'.length)
      (e := ctx.H.edgeSet.ncard) (bonus := ctx.Bonus)
      (Ma := Ma) (Mb := Mb) (by omega) hs_le ht_le hBonus1 heb1 heasy
    change ∑ h ∈ I, fk h ≤ ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus
    omega
  have hw_gt_D : ctx.D + 1 ≤ w.w_star := by push Not at heasy; omega
  have hMsum_eq : Ma + Mb = ctx.D - 1 := by push Not at heasy; omega
  -- Easy Exit 2b: `r - 1 < Ma`:
  by_cases hr_lt_Ma : r - 1 < Ma
  · refine goal_of_sum_fk_le w ?_
    have hMa_ge2 : 2 ≤ Ma := by omega
    have h1_bad : 1 ∈ (Finset.Icc 1 ctx.D).filter (fun k => Pa k - k < Ma) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hr_lt_Ma⟩
    have hx12_le_Abad : w.a'.length - countGe w.a' 2 ≤ Abad := by
      have h1 := Finset.single_le_sum (f := fun k => x k - x (k + 1)) (fun _ _ => Nat.zero_le _) h1_bad
      change x 1 - x 2 ≤ Abad at h1
      have hx2_eq : x 2 = countGe w.a' 2 := rfl
      rw [hx1, hx2_eq] at h1; exact h1
    have hx2_le_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
      simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
    let L := max w.a'.length w.b'.length
    have hL : L ≤ w.w_star := max_le hs_le ht_le
    have h2s_le : 2*w.a'.length+1 ≤ w.w_star+Abad+ctx.D+ctx.Bonus+(w.w_star-L) := by
      have bound := counts hw_gt_D
      dsimp only [L]
      rcases le_total w.a'.length w.b'.length with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have total : Ma-2+Mb = ctx.D-3 := by omega
    have cap : (Ma-2)*w.a'.length + Mb*w.b'.length ≤ (ctx.D-3)*L := by
      rw [← total, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left ..)) (Nat.mul_le_mul_left _ (le_max_right ..))
    have savings := Nat.le_mul_of_pos_left (w.w_star-L) (show 0 < ctx.D-3 by omega)
    have restore := Nat.mul_add (ctx.D-3) L (w.w_star-L)
    rw [Nat.add_sub_of_le hL] at restore
    have hMa_split : Ma * w.a'.length = 2 * w.a'.length + (Ma - 2) * w.a'.length := by
      have : 2 + (Ma - 2) = Ma := by omega
      calc Ma * w.a'.length = (2 + (Ma - 2)) * w.a'.length := by rw [this]
        _ = 2 * w.a'.length + (Ma - 2) * w.a'.length := Nat.add_mul ..
    have hD_mul : (ctx.D - 3) * w.w_star + w.w_star + 2 * w.w_star = ctx.D * w.w_star := by
      have : (ctx.D - 3) + 1 + 2 = ctx.D := by omega
      calc (ctx.D - 3) * w.w_star + w.w_star + 2 * w.w_star
          = ((ctx.D - 3) + 1 + 2) * w.w_star := by ring
        _ = ctx.D * w.w_star := by rw [this]
    change ∑ h ∈ I, fk h ≤ ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus
    omega
  have hMa_eq : Ma = r - 1 := by omega
  have hMb_eq_Dr : Mb = ctx.D - r := by omega
  obtain ⟨ℓ₀, hℓ₀, hMb_sup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 ctx.D)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => Pb ℓ - ℓ)
  change Mb = Pb ℓ₀ - ℓ₀ at hMb_sup
  let B := I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ₀)
  have hB_def : B.card = Pb ℓ₀ := rfl
  have hℓ₀1 := (Finset.mem_Icc.mp hℓ₀).1
  have hPb_le_D : Pb ℓ₀ ≤ ctx.D := by
    calc B.card ≤ I.card := Finset.card_filter_le ..
      _ = ctx.D := hI_card
  have hB_card : B.card = (ctx.D - r) + ℓ₀ := by rw [hB_def]; omega
  have hinter_sub : A ∩ B ⊆ Finset.Icc 1 ℓ₀ := fun h hh => by
    have hA := Finset.mem_filter.mp (Finset.mem_inter.mp hh).1
    have hB := Finset.mem_filter.mp (Finset.mem_inter.mp hh).2
    have hsum := (huv_spec h hA.1).2.2.2.2.1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hA.1).1, by omega⟩
  have hunion_sub : A ∪ B ⊆ I := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have hAB_cards := (Finset.card_union_add_card_inter A B).symm
  have hunion_le : (A ∪ B).card ≤ ctx.D := hI_card ▸ Finset.card_le_card hunion_sub
  have hinter_le : (A ∩ B).card ≤ ℓ₀ := by
    calc (A ∩ B).card ≤ (Finset.Icc 1 ℓ₀).card := Finset.card_le_card hinter_sub
      _ = ℓ₀ := by rw [Nat.card_Icc]; omega
  have hunion_eq : A ∪ B = I := Finset.eq_of_subset_of_card_le hunion_sub (by rw [hI_card]; omega)
  have hinter_eq : A ∩ B = Finset.Icc 1 ℓ₀ := Finset.eq_of_subset_of_card_le hinter_sub
    (by rw [Nat.card_Icc]; omega)
  by_cases paid : 3 ≤ r ∨ w.b'.length+3 ≤ w.a'.length+ctx.D+ctx.Bonus
  · refine fitBdry_k0_oneFit_slice_sum_close ctx w hfitA hb_notfit hs2 ht2 hs_le ht_le hX2_eq
      (by omega) paid hr_le_D1 A B (Finset.filter_subset ..) hA_card hunion_eq hinter_eq u v fk
      (fun h hh => ?_) (fun h hh => (Finset.mem_filter.mp hh).2.2) huv_spec (fun _ => rfl)
    rcases Finset.mem_filter.mp hh with ⟨hhI, _, hu1'⟩
    have hsp := huv_spec h hhI
    have hueq : u h = 1 := by omega
    have hveq : v h = h := by omega
    have hxy := hsp.2.2.2.2.2
    rw [hueq, hveq, countGe_one_eq_length w.ha'] at hxy
    exact hxy
  · have low : ¬ 3 ≤ r := fun q => paid (Or.inl q)
    have long : w.a'.length+ctx.D+ctx.Bonus < w.b'.length+3 := by
      by_contra! q; exact paid (Or.inr q)
    have hr_eq2 : r = 2 := by omega
    have hℓ₀_le2 : ℓ₀ ≤ 2 := by
      have hsub : Finset.Icc 1 ℓ₀ ⊆ A := hinter_eq ▸ Finset.inter_subset_left
      have := Finset.card_le_card hsub; rw [Nat.card_Icc, hA_card] at this; omega
    have hh₁_in_B : h₁ ∈ B := by
      have hh₁I : h₁ ∈ I := Finset.mem_Icc.mpr ⟨by omega, hh₁_bounds.2⟩
      exact (Finset.mem_union.mp (hunion_eq ▸ hh₁I)).resolve_left hh₁_not_A
    have hv_h₁_eq : v h₁ = V₁ := by
      have hh₁_ne1 : h₁ ≠ 1 := by omega
      simp [v, dif_neg hh₁_ne1]
    have hℓ₀_eq2 : ℓ₀ = 2 := by
      have hvle := (Finset.mem_filter.mp hh₁_in_B).2.2
      rw [hv_h₁_eq] at hvle; omega
    have hA_eq_12 : A = Finset.Icc 1 2 := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · rw [← hℓ₀_eq2, ← hinter_eq]; exact Finset.inter_subset_left
      · rw [Nat.card_Icc, hA_card]; omega
    have hh₀_eq2 : h₀ = 2 := by
      have hm : h₀ ∈ Finset.Icc 1 2 := hA_eq_12 ▸ hh₀_in_A
      have := (Finset.mem_Icc.mp hm).2; omega
    subst hh₀_eq2
    have hfk1_bd : fk 1 + 1 ≤ w.a'.length + w.b'.length := by
      have hsp := huv_spec 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hu_eq : u 1 = 1 := by simp [u]
      have hv_eq : v 1 = 1 := by simp [v]
      have hxy := hsp.2.2.2.2.2
      rw [hu_eq, hv_eq, countGe_one_eq_length w.ha', countGe_one_eq_length w.hb'] at hxy
      exact hxy
    have hfk2_bd : fk 2 + 1 ≤ w.a'.length + countGe w.b' 2 := by dsimp only [fk]; omega
    have hv_3D : ∀ h ∈ Finset.Icc 3 ctx.D, 2 ≤ u h ∧ (v h = 1 ∨ v h = 2) ∧
        u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h) := by
      intro h hh
      have hh1 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
      have hhI : h ∈ I := Finset.mem_Icc.mpr ⟨by omega, hhD⟩
      have hnotA : h ∉ A := by rw [hA_eq_12]; simp; omega
      have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
      have hv12 := (Finset.mem_filter.mp hB).2
      have hsp := huv_spec h hhI
      have hu_gt1 : ¬ u h ≤ 1 := fun hle => hnotA (Finset.mem_filter.mpr ⟨hhI, hsp.1, hle⟩)
      exact ⟨by omega, by omega, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    exact fitBdry_k0_oneFit_r2_l02_close ctx htop w hfitA (endpoint rfl hw_gt_D long) hb_notfit hw_gt_D
      hs2 ht2 hs_le ht_le hX2_eq hYb_eq
      (Finset.mem_Icc.mpr ⟨by omega, hh₁_bounds.2⟩) hnotZO₁
      u v fk (fun _ => rfl) hfk1_bd hfk2_bd hv_3D

/-- Short-list closure at an uncovered boundary. -/
theorem fitBdry_k0_oneFit_t_le_w_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_le : w.b'.length ≤ w.w_star)
    {h₁ U₁ V₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hU₁ : 2 ≤ U₁) (hV₁ : 1 ≤ V₁) (hUV₁ : U₁ + V₁ = h₁ + 1)
    (hle₁ : layerW ctx.F h₁ + w.w_star ≤ ctx.Δ + (countGe w.a' U₁ + countGe w.b' V₁ - 1))
    (hV₁_eq1 : V₁ = 1 → countGe w.a' h₁ = 0) :
    ctx.Goal :=
  by
    have small := fitBdry_Ea_lt_c w hu1 hfitA hnotZO₀
    have fit := w.hK_card
    have count : countGe w.a' 2 ≤ excessSum w.a' := by
      simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
    exact fitBdry_k0_oneFit_short ctx htop w hu1 hfitA (fun _ => by have := ctx.hD5; omega)
      (fun _ _ _ _ => ⟨Or.inl hnotZO₀,by omega⟩) hb_notfit ht_le hh₁ hnotZO₁ hgt₁ hU₁ hV₁ hUV₁ hle₁ hV₁_eq1

end Erdos561
