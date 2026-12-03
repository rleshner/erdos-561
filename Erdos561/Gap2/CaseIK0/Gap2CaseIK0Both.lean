module

public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Dom
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0MaxCut

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure `ℤ` helper for Regime 3 (`14 ≤ D`): `2 * T * hI1 + hI2` closes ALL `14 ≤ D` to `∞`! -/
private lemma gap2_k0_both_arith_ge14 {D T w z bstar save_D Y : ℤ}
    (hT : 7 ≤ T) (hD1 : 2 * T ≤ D) (_hD2 : D ≤ 2 * T + 1)
    (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar) (hw : D + 1 ≤ w) (hz : 1 ≤ z)
    (hsz : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar)
    (hI1 : Y ≤ 2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar)
    (hI2 : (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar + (T - 1) * (w + z + 2 + bstar)) :
    Y ≤ D * z + D + save_D := by
  by_contra hgt; push Not at hgt
  have h1 := mul_le_mul_of_nonneg_left hI1 (show (0 : ℤ) ≤ 3000 * (2 * T) by linarith)
  have h2 := mul_le_mul_of_nonneg_left hI2 (show (0 : ℤ) ≤ 3000 by norm_num)
  have h3 := mul_le_mul_of_nonneg_left (show 3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000 ≤ 3000 * Y by linarith)
    (show (0 : ℤ) ≤ 3 * T + 1 by linarith)
  have hdz : (z - 1) * (3000 * (2 * T) * (T + D - 4) + 3000 * (2 * D - T - 5) - (3 * T + 1) * (3000 * D - 3000)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  have hdw : (w - (D + 1)) * (3000 * (T - 1) - 1208 * (3 * T + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hbase : 3000 * (2 * T) * (2 * (T - 1) + 2 * (D - 2 - T) + bstar) +
      3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar)) <
      (3 * T + 1) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000) := by
    nlinarith
  have halg : 3000 * (2 * T) * (2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar) +
      3000 * (2 * (z + 1) * (D - 2 - T) + 2 * bstar + (T - 1) * (w + z + 2 + bstar)) -
      (3 * T + 1) * (3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000) =
      (z - 1) * (3000 * (2 * T) * (T + D - 4) + 3000 * (2 * D - T - 5) - (3 * T + 1) * (3000 * D - 3000)) +
      (w - (D + 1)) * (3000 * (T - 1) - 1208 * (3 * T + 1)) +
      (3000 * (2 * T) * (2 * (T - 1) + 2 * (D - 2 - T) + bstar) +
       3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar)) -
       (3 * T + 1) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000)) := by ring
  linarith

/-- Pure `ℕ` arithmetic closure for `Both Fit` at `M_a = D - 1` (`1 ≤ z < w`, `D + 1 ≤ w`):
combines Inequality 1 (`c₁ + c₂`), Inequality 2 (`|K* \ A'| = w + z + 2`), and the `D ≥ 10` / `D ≥ 14`
domination bounds to prove `Y ≤ D * z + D + save_D` for ALL `5 ≤ D`! -/
theorem gap2_k0_both_fit_Ma_max_arith {D w bstar z dom_val save_D Y : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1)
    (hz1 : 1 ≤ z) (hzw : z < w)
    (hdom10 : 10 ≤ D → 1000 * dom_val ≤ 572 * w + 286 + 170 * bstar)
    (hdom14 : 14 ≤ D → 1000 * dom_val ≤ 464 * w + 232 + 135 * bstar)
    (hsave : 10 ≤ D → w - z ≤ dom_val + gap2Q w bstar D + save_D)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar)) :
    Y ≤ D * z + D + save_D := by
  set T := D / 2
  have hT_lo : 2 * T ≤ D := Nat.mul_div_le D 2
  have hT_hi : D ≤ 2 * T + 1 := by omega
  have hT2 : 2 ≤ T := by omega
  by_cases hD9 : D ≤ 9
  · have hcoeff : 2 * (T - 1) + (D - 2 - T) ≤ D := by omega
    have h1 : 2 * z * (T - 1) + (z + 1) * (D - 2 - T) =
        z * (2 * (T - 1) + (D - 2 - T)) + (D - 2 - T) := by ring
    have h2 : z * (2 * (T - 1) + (D - 2 - T)) ≤ z * D := Nat.mul_le_mul_left z hcoeff
    have hconst : (D - 2 - T) + bstar ≤ D := by omega
    nlinarith
  · push Not at hD9
    have hD10 : 10 ≤ D := by omega
    have hsave' := hsave hD10
    have hq_mul : (D + 1) * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
      unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (D + 1)
    by_cases hD14 : 14 ≤ D
    · have hd14 := hdom14 hD14
      have hq15 : 15 * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
        have h1 := Nat.mul_le_mul_right (gap2Q w bstar D) (show 15 ≤ D + 1 by omega)
        omega
      have hsave_3000 : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar := by
        have h1 : 3000 * (dom_val + gap2Q w bstar D) ≤ 1792 * w + 896 + 605 * bstar := by omega
        omega
      have h1_c : ((D - 2 - T : ℕ) : ℤ) = (D : ℤ) - 2 - T := by omega
      have h2_c : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
      have hI1z : (Y : ℤ) ≤ 2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar := by
        zify at hI1; rw [h1_c, h2_c] at hI1; exact hI1
      have hI2z : ((T : ℤ) + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
          (T - 1) * (w + z + 2 + bstar) := by
        zify at hI2; rw [h1_c, h2_c] at hI2; exact hI2
      have hres := gap2_k0_both_arith_ge14 (D := D) (T := T) (w := w) (z := z) (bstar := bstar)
        (save_D := save_D) (Y := Y) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by exact_mod_cast hsave_3000) hI1z hI2z
      exact_mod_cast hres
    · have hd10 := hdom10 hD10
      have hq11 : 11 * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
        have h1 := Nat.mul_le_mul_right (gap2Q w bstar D) (show 11 ≤ D + 1 by omega)
        omega
      have hsave_11k : 2708 * w ≤ 11000 * save_D + 11000 * z + 4146 + 2870 * bstar := by
        have h1 : 11000 * (dom_val + gap2Q w bstar D) ≤ 8292 * w + 4146 + 2870 * bstar := by omega
        omega
      interval_cases hDeq : D <;>
        (subst hDeq; dsimp only [T] at hI1 hI2; norm_num at hI1 hI2; omega)

/-- **Wired Extreme `Both Fit` (`M_a = D - 1`, `D ∈ C_b` at `(1, D)`) Closure**:
Whenever `s' = w - z` (`1 ≤ s'`), `t' ≤ w`, `b'` fits (`excessSum b' + 2 * t' ≤ 2 * w + 1`),
`min s' t' ≤ matchingNum H`, `countGe b' b₁ ≤ bonus`, and for `10 ≤ D` we have `save_D`
from `shiftFam_k0_D_Cb_dom_bound`, proves:
`D * s' + (excessSum b' + t') - D - save_D ≤ D * w + H.edgeSet.ncard + bonus`! -/
theorem gap2_k0_both_fit_Ma_max_close {N D w a₁ b₁ bstar bonus save_D : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (ha3 : 3 ≤ a[0]'(isValidSeq_length_pos ha))
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    (hK_bdry : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb_le : ∀ y ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), y ≤ b₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (hb_fit : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hbonus_cg : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (D - 1) ≤ bonus)
    (hsave : 10 ≤ D → (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤
      domNumOn G K_star + gap2Q w bstar D + save_D) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    D * a'.length + (excessSum b' + b'.length) - D - save_D ≤ D * w + H.edgeSet.ncard + bonus := by
  intro W₁ W₂ a' b' H
  change a'.length ≤ w at hs
  change b'.length ≤ w at ht
  change 1 ≤ a'.length at hs_pos
  change 1 ≤ b'.length at ht_pos
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum b' + 2 * b'.length ≤ K_star.card at hb_fit
  change countGe b' (D - 1) ≤ bonus at hbonus_cg
  set z := w - a'.length
  have hK_div : K_star.card / 2 = w := by omega
  have hK_odd_div : K_star.card = 2 * (K_star.card / 2) + 1 := by omega
  have hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK1 => by
    have hKm : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1))
    have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hs_eq : a'.length = w - z := by omega
  have hz_lt : z < w := by omega
  have hnu_e : matchingNum H ≤ H.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
    rw [← hMcard, ← M.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact Finset.card_le_card (fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hMle he)
  -- Case 1: `z = 0` (`a'.length = w`)! `super_isolation_k0_p2z` gives `excessSum b' + b'.length ≤ H.edgeSet.ncard`!
  by_cases hz0 : z = 0
  · have hsup := (super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
      (z := 0) hs_pos (by change a'.length = K_star.card / 2 - 0; omega) (by omega)).1
    change excessSum (b'.drop (2 * 0)) + (b'.drop (2 * 0)).length ≤ H.edgeSet.ncard at hsup
    rw [Nat.mul_zero, List.drop_zero] at hsup
    have : D * a'.length = D * w := by rw [show a'.length = w by omega]
    omega
  -- Case 2: `a'.length ≤ b'.length`! From `hb_fit` and `a'.length ≤ matchingNum H ≤ e(H)`:
  by_cases hst : a'.length ≤ b'.length
  · have h1 : a'.length ≤ H.edgeSet.ncard := le_trans (by omega) hnu_e
    have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
    have h5z : 5 * z ≤ D * z := Nat.mul_le_mul_right z hD
    omega
  -- Case 3: `1 ≤ z < w` and `b'.length < a'.length` (so `b'.length ≤ matchingNum H`)!
  · have ht_le_nu : b'.length ≤ matchingNum H := by omega
    have hsup := super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
      (z := z) hs_pos (by change a'.length = K_star.card / 2 - z; omega) (by omega)
    have hmc := maxCut_kstar_combined_bounds (b_max := D - 1) hD ha hb_val hArr hK hK_odd
      (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv)) hK_bdry hKs₁ (X := X)
      hs_pos hs_eq hz_lt (fun y hy => le_trans (hb_le y hy) (by omega)) hsup.2.2
    have hI1_raw : b'.length + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (D / 2 - 1) +
        (z + 1) * (D - 2 - D / 2) + bonus + bstar := by
      have h1 : matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (D / 2 - 1) +
          (z + 1) * (D - 1 - 1 - D / 2) + countGe b' (D - 1) + bstar := hmc.1
      rw [show D - 1 - 1 = D - 2 by omega] at h1; omega
    have hI2_raw : (D / 2 + 1) * (b'.length + excessSum b') ≤ (D / 2 + 1) * H.edgeSet.ncard +
        2 * (z + 1) * (D - 2 - D / 2) + 2 * bonus + 2 * bstar + (D / 2 - 1) * (w + z + 2 + bstar) := by
      have h2 : (D / 2 + 1) * (matchingNum H + excessSum b') ≤ (D / 2 + 1) * H.edgeSet.ncard +
          2 * (z + 1) * (D - 1 - 1 - D / 2) + 2 * countGe b' (D - 1) + 2 * bstar +
          (D / 2 - 1) * (w + z + 2 + bstar) := hmc.2
      rw [show D - 1 - 1 = D - 2 by omega] at h2
      have hmul : (D / 2 + 1) * (b'.length + excessSum b') ≤ (D / 2 + 1) * (matchingNum H + excessSum b') :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    set Y := (b'.length + excessSum b') - (H.edgeSet.ncard + bonus)
    have hY_I1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar := by omega
    have hY_I2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
        (D / 2 - 1) * (w + z + 2 + bstar) := by
      by_cases hle : b'.length + excessSum b' ≤ H.edgeSet.ncard + bonus
      · have hY0 : Y = 0 := by omega
        rw [hY0, mul_zero]; exact Nat.zero_le _
      · have hadd : Y + (H.edgeSet.ncard + bonus) = b'.length + excessSum b' := by omega
        have hmul_eq : (D / 2 + 1) * Y + (D / 2 + 1) * H.edgeSet.ncard + (D / 2 + 1) * bonus =
            (D / 2 + 1) * (b'.length + excessSum b') := by
          rw [← hadd, Nat.mul_add, Nat.mul_add, add_assoc]
        have h2b : 2 * bonus ≤ (D / 2 + 1) * bonus := Nat.mul_le_mul_right bonus (by omega)
        omega
    have hd10 : 10 ≤ D → 1000 * domNumOn G K_star ≤ 572 * w + 286 + 170 * bstar := fun h10 => by
      have h := (domNumOn_oddDegDComp_bands (hcomp K_star hK) (by rw [hK_bstar]; exact hb)
        (fun h7 => by rw [hK_bstar]; exact hb7 h7)).2.2.2.2.1 h10
      rw [hK_div, hK_bstar] at h; exact h
    have hd14 : 14 ≤ D → 1000 * domNumOn G K_star ≤ 464 * w + 232 + 135 * bstar := fun h14 => by
      have h := (domNumOn_oddDegDComp_bands (hcomp K_star hK) (by rw [hK_bstar]; exact hb)
        (fun h7 => by rw [hK_bstar]; exact hb7 h7)).2.2.2.2.2.2.1 h14
      rw [hK_div, hK_bstar] at h; exact h
    have hY_le := gap2_k0_both_fit_Ma_max_arith (save_D := save_D) hD hw hb (by omega) hz_lt
      hd10 hd14 (fun h10 => by have := hsave h10; change a'.length ≤ _ at this; omega)
      hY_I1 hY_I2
    have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
    omega

end Erdos561
