module

public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Sub2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 0. Pure `ℕ`/`ℤ` Micro-Helpers (Zero-Heartbeat) -/

private lemma k0s1_nat_sub_one_le_neg_one {a w : ℕ} (ha : a ≤ w) (hw : 1 ≤ w) :
    ((a - 1 : ℕ) : ℤ) - (w : ℤ) ≤ -1 := by omega

private lemma k0s1_int_sub_mono {a b w : ℕ} (h : a ≤ b) :
    ((a - 1 : ℕ) : ℤ) - (w : ℤ) ≤ ((b - 1 : ℕ) : ℤ) - (w : ℤ) :=
  Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right h 1)) (w : ℤ)

private lemma k0s1_sub_le_add {a b c d w : ℕ} (h1 : a ≤ b - 1) (h2 : b ≤ c + 1 + d) :
    (a : ℤ) - (d : ℤ) - (w : ℤ) ≤ (c : ℤ) - (w : ℤ) := by omega

private lemma k0s1_D_aux {D w bstar : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) :
    D ≠ 1 ∧ D ≠ 3 ∧ 6 ≤ w ∧ bstar < w := ⟨by omega, by omega, by omega, by omega⟩

private lemma k0s1_D_uv2 {D a₁ b₁ uD vD : ℕ}
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hua : uD ≤ a₁) (hvb : vD ≤ b₁) (hsum : uD + vD = D + 1) :
    2 ≤ uD ∧ 2 ≤ vD := ⟨by omega, by omega⟩

private lemma k0s1_le_q2_m1 {f x2 q2 w tau : ℕ} (hf : f ≤ x2 - 1) (hx : x2 ≤ q2) (hq : 1 ≤ q2) :
    (f : ℤ) - (tau : ℤ) - (w : ℤ) ≤ (q2 : ℤ) - 1 - (w : ℤ) := by omega

private lemma k0s1_le_1D_bd {f s x2 w tau : ℕ} (hf : f ≤ s - x2 + (w - 2) / 3) (hxs : x2 ≤ s) (hw : 2 ≤ w) :
    (f : ℤ) - (tau : ℤ) - (w : ℤ) ≤ (s : ℤ) - (x2 : ℤ) + ((w - 2) / 3 : ℤ) - (w : ℤ) := by omega

private lemma k0s1_q_ge7_sum_le_w {D w bstar h u_h v_h : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (h7 : 7 ≤ h) (hu3 : 3 ≤ u_h) (hv3 : 3 ≤ v_h) (hsum : u_h + v_h = h + 1) :
    gap2Q w bstar u_h + gap2Q w bstar v_h ≤ w := by
  have hq3 := gap2Q_mul_le w bstar 3; have hq4 := gap2Q_mul_le w bstar 4; have hq5 := gap2Q_mul_le w bstar 5
  rcases (by omega : (4 ≤ u_h ∧ 4 ≤ v_h) ∨ (u_h = 3 ∧ 5 ≤ v_h) ∨ (5 ≤ u_h ∧ v_h = 3)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := gap2Q_anti w bstar h1; have := gap2Q_anti w bstar h2; omega
  · rw [h1]; have := gap2Q_anti w bstar h2; omega
  · rw [h2]; have := gap2Q_anti w bstar h1; omega

private lemma k0s1_q_45_sum_le_w {D w bstar uD vD : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hu4 : 4 ≤ uD) (hv4 : 4 ≤ vD) (hsum : uD + vD = D + 1) :
    gap2Q w bstar uD + gap2Q w bstar vD ≤ w := by
  have hq4 := gap2Q_mul_le w bstar 4; have hq5 := gap2Q_mul_le w bstar 5
  rcases (by omega : (4 ≤ uD ∧ 5 ≤ vD) ∨ (5 ≤ uD ∧ 4 ≤ vD)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (have := gap2Q_anti w bstar h1; have := gap2Q_anti w bstar h2; omega)

/-! ### 1. Subcase III.1 when `y₂ > q₂` (`k0s1_ygt_close`) -/

private lemma k0s1_ygt_mid_uv2 {N D w bstar h u_h v_h : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hh4 : 4 ≤ h) (hu2 : 2 ≤ u_h) (hv2 : 2 ≤ v_h) (hsum : u_h + v_h = h + 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hygt : gap2Q w bstar 2 < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) :
    let a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
    let b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u_h + countGe b' v_h - 1 : ℕ) : ℤ) - (tauAB H (u_h - 1) (v_h - 1) : ℤ) - (w : ℤ) ≤
      max (-1 : ℤ) (max (((countGe a' 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
        (if h = 5 then (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
         else if h = 6 then (((gap2Q w bstar 3 + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
         else -1)) := by
  intro a' b' H
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_m1 : (gap2Q w bstar 2 : ℤ) - (w : ℤ) ≤ -1 := by omega
  by_cases hv_eq2 : v_h = 2
  · rw [hv_eq2]
    by_cases hx0 : countGe a' u_h = 0
    · rw [hx0, zero_add]
      have : countGe b' 2 ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' (by decide)) ht
      exact le_trans (by omega) (le_max_left _ _)
    · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := u_h) (v := 2)
        hbstar (by omega) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u_h; omega)
      dsimp only at hq; rw [hw_eq] at hq
      change countGe b' 2 + countGe a' u_h ≤ gap2Q w bstar 2 + 1 + tauAB H (u_h - 1) (2 - 1) at hq
      exact le_trans (by omega) (le_max_left _ _)
  · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar hu2 hv2 hs ht
    dsimp only at hq
    have hqu : (gap2Q w bstar u_h : ℤ) - (w : ℤ) ≤ -1 :=
      le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (gap2Q_anti w bstar hu2)) _) hq2_m1
    have hqv : (gap2Q w bstar v_h : ℤ) - (w : ℤ) ≤ -1 :=
      le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (gap2Q_anti w bstar hv2)) _) hq2_m1
    refine le_trans hq (max_le (le_max_left _ _) (max_le ?_ (max_le (le_trans hqu (le_max_left _ _)) (le_trans hqv (le_max_left _ _)))))
    by_cases hu_eq2 : u_h = 2
    · rw [hu_eq2, show v_h = h - 1 by omega]
      have hle : min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) ≤
          countGe a' 2 + gap2Q w bstar (h - 1) := Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
      exact le_trans (k0s1_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      by_cases h5 : h = 5
      · simp only [h5, ↓reduceIte]
        have hle : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤
            gap2Q w bstar 3 + gap2Q w bstar 3 :=
          Nat.add_le_add (le_trans (min_le_right _ _) hqu3) (le_trans (min_le_right _ _) hqv3)
        exact le_trans (k0s1_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
      · by_cases h6 : h = 6
        · simp only [h6, ↓reduceIte]
          have hch : (u_h = 3 ∧ v_h = 4) ∨ (u_h = 4 ∧ v_h = 3) := by omega
          have hle : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤
              gap2Q w bstar 3 + gap2Q w bstar 4 := by
            rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
            · rw [Nat.add_comm (gap2Q w bstar 3)]; exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
          exact le_trans (k0s1_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
        · have hq_sum := k0s1_q_ge7_sum_le_w hD hw hb (by omega) (by omega) (by omega) hsum
          have hle : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤ w :=
            le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hq_sum
          exact le_trans (k0s1_nat_sub_one_le_neg_one hle (by omega)) (le_max_left _ _)

private lemma k0s1_ygt_D_inbox {N D w a₁ b₁ bstar uD vD : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hu2 : 2 ≤ uD) (hua : uD ≤ a₁) (hv2 : 2 ≤ vD) (hvb : vD ≤ b₁) (hsum : uD + vD = D + 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hygt : gap2Q w bstar 2 < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) :
    let a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
    let b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    (bstar ≤ 1 ∧ ((countGe a' uD + countGe b' vD - 1 : ℕ) : ℤ) - (tauAB H (uD - 1) (vD - 1) : ℤ) - w ≤
      max (-1 : ℤ) (max (((countGe a' 2 + gap2Q w bstar (D - 1) - 1 : ℕ) : ℤ) - w)
        (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w))) ∨
    (8 ≤ D ∧ ((countGe a' uD + countGe b' vD - 1 : ℕ) : ℤ) - (tauAB H (uD - 1) (vD - 1) : ℤ) - w ≤
      max (-1 : ℤ) (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)) := by
  intro a' b' H
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_m1 : (gap2Q w bstar 2 : ℤ) - (w : ℤ) ≤ -1 := by omega
  have hD_q := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar hu2 hv2 hs ht
  dsimp only at hD_q
  have hqu : (gap2Q w bstar uD : ℤ) - (w : ℤ) ≤ -1 :=
    le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (gap2Q_anti w bstar hu2)) _) hq2_m1
  have hqv : (gap2Q w bstar vD : ℤ) - (w : ℤ) ≤ -1 :=
    le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (gap2Q_anti w bstar hv2)) _) hq2_m1
  by_cases hD7 : D ≤ 7 ∨ min a₁ b₁ = 3
  · left; refine ⟨hD7.elim hb7 hb3, ?_⟩
    by_cases hv_eq2 : vD = 2
    · rw [hv_eq2]
      by_cases hx0 : countGe a' uD = 0
      · rw [hx0, zero_add]
        have : countGe b' 2 ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' (by decide)) ht
        exact le_trans (by omega) (le_max_left _ _)
      · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := uD) (v := 2)
          hbstar (by omega) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' uD; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change countGe b' 2 + countGe a' uD ≤ gap2Q w bstar 2 + 1 + tauAB H (uD - 1) (2 - 1) at hq
        exact le_trans (by omega) (le_max_left _ _)
    · refine le_trans hD_q (max_le (le_max_left _ _) (max_le ?_ (max_le (le_trans hqu (le_max_left _ _)) (le_trans hqv (le_max_left _ _)))))
      by_cases hu_eq2 : uD = 2
      · rw [hu_eq2, show vD = D - 1 by omega]
        have hle : min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (D - 1)) (gap2Q w bstar (D - 1)) ≤
            countGe a' 2 + gap2Q w bstar (D - 1) := Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
        exact le_trans (k0s1_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _))
      · have hle : min (countGe a' uD) (gap2Q w bstar uD) + min (countGe b' vD) (gap2Q w bstar vD) ≤
            gap2Q w bstar 3 + gap2Q w bstar 3 :=
          Nat.add_le_add (le_trans (min_le_right _ _) (gap2Q_anti w bstar (by omega)))
            (le_trans (min_le_right _ _) (gap2Q_anti w bstar (by omega)))
        exact le_trans (k0s1_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
  · push Not at hD7
    right; refine ⟨by omega, le_trans hD_q (max_le (le_max_left _ _) (max_le ?_ (max_le (le_trans hqu (le_max_left _ _)) (le_trans hqv (le_max_left _ _)))))⟩
    by_cases h45 : 4 ≤ uD ∧ 4 ≤ vD
    · have hq_sum := k0s1_q_45_sum_le_w (by omega) hw hb h45.1 h45.2 hsum
      have hle : min (countGe a' uD) (gap2Q w bstar uD) + min (countGe b' vD) (gap2Q w bstar vD) ≤ w :=
        le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hq_sum
      exact le_trans (k0s1_nat_sub_one_le_neg_one hle (by omega)) (le_max_left _ _)
    · have hle : min (countGe a' uD) (gap2Q w bstar uD) + min (countGe b' vD) (gap2Q w bstar vD) ≤
          gap2Q w bstar 3 + gap2Q w bstar (D - 2) := by
        rcases (by omega : (uD = 3 ∧ vD = D - 2) ∨ (uD = D - 2 ∧ vD = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
        · rw [Nat.add_comm (gap2Q w bstar 3)]; exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
      exact le_trans (k0s1_int_sub_mono hle) (le_max_right _ _)

private lemma k0s1_ygt_close {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hx2D : D - 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
    (hx2s : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hfit2 : 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ 2 * w + 1)
    (hmb3 : 3 * starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card ≤
      2 * w + 1 + ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2))
    (hmb_lt : starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hygt : gap2Q w bstar 2 < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (f u v α0 β0 : ℕ → ℕ)
    (hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1)
    (hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1)
    (hu1_ws : ∀ h ∈ Finset.Icc 2 D, u h = 1 → w - (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + D ≤
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 + 1)
    (hf1_m1 : (f 1 : ℤ) - (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤ -1)
    (hiso_1h : ∀ h, 2 ≤ h → f h ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h - 1 →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 (h - 1) : ℤ) - (w : ℤ) ≤
        (w : ℤ) - (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + 1 -
        countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 3)
    (hv1_m1 : ∀ h, 2 ≤ h → f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h +
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (h - 1) 0 : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (hf3_22 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set mb := starPackCap b' K_star.card
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have hw_eq : K_star.card / 2 = w := by omega
  have hy2t : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have hmb_gt : 3 * mb ≤ 3 * w - gap2Q w bstar 2 := by omega
  have hmb_m1 : (mb : ℤ) - (w : ℤ) ≤ -1 := by omega
  have hx2_pos : 1 ≤ countGe a' 2 := by omega
  have hy2_pos : 1 ≤ countGe b' 2 := by omega
  refine gap2_peel_to_sum_le (by omega) H f α0 β0 hαβ0 ?_
  let δ : ℕ → ℤ := fun h => if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α0 h) (β0 h) : ℤ)
  change ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0
  have h2_gt : δ 2 - w ≤ (mb : ℤ) - w ∨ δ 2 - w ≤ (gap2Q w bstar 2 : ℤ) - w := by
    have ⟨hu2, _, hv2, _, hsum, hfle⟩ := h123 2 (by decide)
    have ⟨hαe, hβe⟩ := hαβ_in 2 ⟨hu2, hv2⟩
    dsimp only [δ]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hαe, hβe]
    rcases (by omega : (u 2 = 1 ∧ v 2 = 2) ∨ (u 2 = 2 ∧ v 2 = 1)) with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · right; rw [h1, h2'] at hfle ⊢
      have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 1) (v := 2)
        hbstar le_rfl (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' 1; rw [hx1]; exact hs_pos)
      dsimp only at hq; rw [hw_eq] at hq
      change countGe b' 2 + countGe a' 1 ≤ gap2Q w bstar 2 + 1 + tauAB H (1 - 1) (2 - 1) at hq
      have hfle' : f 2 ≤ countGe b' 2 + countGe a' 1 - 1 := by rwa [Nat.add_comm] at hfle
      exact k0s1_sub_le_add (w := w) hfle' hq
    · left; rw [h1, h2'] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hx2_pos hb_not
      change countGe a' 2 + b'.length ≤ mb + 1 + tauAB H (2 - 1) 0 at hu43
      exact k0s1_sub_le_add (w := w) hfle hu43
  have h3_gt : δ 3 - w ≤ (mb : ℤ) - w ∨ δ 3 - w ≤ (gap2Q w bstar 2 : ℤ) - w ∨
      (countGe a' 2 + gap2Q w bstar 2 + 1 ≤ w ∧ δ 3 - w ≤ -1) ∨
      (w - a'.length + D ≤ countGe a' 2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - a'.length + 1 - countGe a' 2) := by
    have ⟨hu3, _, hv3, _, hsum, hfle⟩ := h123 3 (by decide)
    have ⟨hαe, hβe⟩ := hαβ_in 3 ⟨hu3, hv3⟩
    dsimp only [δ]; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, hαe, hβe]
    rcases (by omega : (u 3 = 1 ∧ v 3 = 3) ∨ (u 3 = 3 ∧ v 3 = 1) ∨ (u 3 = 2 ∧ v 3 = 2)) with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · right; right; right
      have hws := hu1_ws 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) h1
      rw [h1, h2'] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
      exact ⟨hws, le_trans (hiso_1h 3 (by decide) hfle) (by omega)⟩
    · rw [h1, h2'] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
      by_cases hx3p : 1 ≤ countGe a' 3
      · left
        have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hx3p hb_not
        change countGe a' 3 + b'.length ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
        exact k0s1_sub_le_add (w := w) hfle hu43
      · right; right; left
        have h3lb := hf3_22 hx2_pos hy2_pos
        have hx30 : countGe a' 3 = 0 := by omega
        rw [hx30, zero_add] at hfle
        exact ⟨by omega, by omega⟩
    · right; left; rw [h1, h2'] at hfle ⊢
      have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := 2)
        hbstar (by decide) (by decide) (by rw [hw_eq]; exact hygt) hx2_pos
      dsimp only at hq; rw [hw_eq] at hq
      change countGe b' 2 + countGe a' 2 ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (2 - 1) at hq
      have hfle' : f 3 ≤ countGe b' 2 + countGe a' 2 - 1 := by rwa [Nat.add_comm] at hfle
      exact k0s1_sub_le_add (w := w) hfle' hq
  have hmid_gt : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((countGe a' 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
        (if h = 5 then (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
         else if h = 6 then (((gap2Q w bstar 3 + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
         else -1)) := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp hh).1; have hhD : h ≤ D := le_trans (Finset.mem_Icc.mp hh).2 (Nat.sub_le D 1)
    dsimp only [δ]; simp only [show h ≠ 1 by omega, ↓reduceIte]
    rcases h4D h (Finset.mem_Icc.mpr ⟨hh4, hhD⟩) with ⟨hu1, _, hv1, _, hsum, hfle⟩ | ⟨hu1, _, _, _, hfle⟩ | ⟨_, hv1, _, _, hfle⟩
    · have ⟨hαe, hβe⟩ := hαβ_in h ⟨hu1, hv1⟩; rw [hαe, hβe]
      by_cases hu_eq1 : u h = 1
      · have hws := hu1_ws h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) hu_eq1
        have hvh : v h = h := by omega
        rw [hu_eq1, hvh] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
        exact le_trans (le_trans (hiso_1h h (by omega) hfle) (by omega)) (le_max_left _ _)
      · by_cases hv_eq1 : v h = 1
        · have huh : u h = h := by omega
          rw [hv_eq1, huh] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
          exact le_trans (hv1_m1 h (by omega) hfle) (max_le (le_max_left _ _) (le_trans hmb_m1 (le_max_left _ _)))
        · have hm := k0s1_ygt_mid_uv2 hD hw hb hh4 (by omega) (by omega) hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht hy1 hygt
          dsimp only at hm
          exact le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) hm
    · have : countGe a' (u h) ≤ w := le_trans (by rw [← hx1]; exact countGe_antitone_nat a' hu1) hs
      exact le_trans (by omega) (le_max_left _ _)
    · have : countGe b' (v h) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' hv1) ht
      exact le_trans (by omega) (le_max_left _ _)
  have hD_gt : (bstar ≤ 1 ∧ δ D - w ≤ max (-1 : ℤ) (max (((countGe a' 2 + gap2Q w bstar (D - 1) - 1 : ℕ) : ℤ) - w)
        (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w))) ∨
      (8 ≤ D ∧ δ D - w ≤ max (-1 : ℤ) (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)) := by
    have ⟨hne1, _, _, _⟩ := k0s1_D_aux hD hw hb
    rcases h4D D (Finset.mem_Icc.mpr ⟨le_trans (by decide) hD, le_rfl⟩) with ⟨hu1, hua, hv1, hvb, hsum, hfle⟩ | ⟨hu1, _, _, _, hfle⟩ | ⟨_, hv1, _, _, hfle⟩
    · have ⟨huD2, hvD2⟩ := k0s1_D_uv2 ha₁ hb₁ hab hua hvb hsum
      have ⟨hαe, hβe⟩ := hαβ_in D ⟨hu1, hv1⟩
      have hbd := k0s1_ygt_D_inbox hD hw ha₁ hb₁ hab hb hb7 hb3 huD2 hua hvD2 hvb hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht hy1 hygt
      dsimp only at hbd
      dsimp only [δ]; simp only [hne1, ↓reduceIte, hαe, hβe]
      have hle := Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) (tauAB H (u D - 1) (v D - 1) : ℤ)) (w : ℤ)
      rcases hbd with ⟨hb1, h1⟩ | ⟨hD8, h1⟩
      · exact Or.inl ⟨hb1, le_trans hle h1⟩
      · exact Or.inr ⟨hD8, le_trans hle h1⟩
    · have hle : countGe a' (u D) ≤ w := le_trans (by rw [← hx1]; exact countGe_antitone_nat a' hu1) hs
      have hDm1 : δ D - w ≤ -1 := by dsimp only [δ]; simp only [hne1, ↓reduceIte]; omega
      by_cases hD7 : D ≤ 7
      · exact Or.inl ⟨hb7 hD7, le_trans hDm1 (le_max_left _ _)⟩
      · exact Or.inr ⟨by omega, le_trans hDm1 (le_max_left _ _)⟩
    · have hle : countGe b' (v D) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' hv1) ht
      have hDm1 : δ D - w ≤ -1 := by dsimp only [δ]; simp only [hne1, ↓reduceIte]; omega
      by_cases hD7 : D ≤ 7
      · exact Or.inl ⟨hb7 hD7, le_trans hDm1 (le_max_left _ _)⟩
      · exact Or.inr ⟨by omega, le_trans hDm1 (le_max_left _ _)⟩
  exact gap2_a2iii_sub1_ygt hD hw hb hb7 hx2D hx2s hs hfit2 hmb_gt δ
    (by dsimp only [δ]; simp only [↓reduceIte]; exact hf1_m1) h2_gt h3_gt hmid_gt hD_gt

/-! ### 2. Subcase III.1 when `y₂ ≤ q₂` (`k0s1_yle_close`) -/

private lemma k0s1_yle_not1D {D w a₁ b₁ bstar s t x2 y2 x3p y3p mb uD vD : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hx2D : D - 1 ≤ x2) (hx2s : x2 ≤ s) (hs : s ≤ w) (hfit3p : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (hy2t : y2 ≤ t) (ht : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3p : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3p : y3p ≤ min y2 (gap2Q w bstar 3))
    (hmb3 : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - w ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - w ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - w ≤ (w : ℤ) - s + 1 - x2))
    (h3 : (δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
        δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - w ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1))))
    (hD_bd : δ D - w ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (2 ≤ uD ∧ uD ≤ a₁ ∧ 2 ≤ vD ∧ vD ≤ b₁ ∧ uD + vD = D + 1 ∧
       δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
         (if uD = 2 then (((x2 + min (gap2Q w bstar (D - 1)) y3p - 1 : ℕ) : ℤ) - w)
          else if vD = 2 then (((y2 + min (gap2Q w bstar (D - 1)) x3p - 1 : ℕ) : ℤ) - w)
          else if 8 ≤ D then min (((gap2Q w bstar 3 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w)
          else (((x3p + y3p - 1 : ℕ) : ℤ) - w)))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  by_cases hD7 : D ≤ 7 ∨ min a₁ b₁ = 3
  · have hb1 : bstar ≤ 1 := hD7.elim hb7 hb3
    have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ w := by unfold gap2Q; omega
    have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3p (min_le_right _ _)
    have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3p (min_le_right _ _)
    refine gap2_a2iii_sub1_yle_bstar1 hD hw hb1 hx2D hx2s hs hfit3p hy2t ht hy2q hbig hx3p hy3p hmb3 δ h1 h2 h3 ?_ ?_
    · intro h hh
      refine le_trans (hmid h hh) (max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ?_)))
      split_ifs with h5 h6
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h1' : min x3p (gap2Q w bstar 4) + y3p ≤ w :=
          le_trans (Nat.add_le_add (min_le_right _ _) hy3_q3) (by rw [Nat.add_comm]; exact hq34)
        have h2' : x3p + min y3p (gap2Q w bstar 4) ≤ w :=
          le_trans (Nat.add_le_add hx3_q3 (min_le_right _ _)) hq34
        exact le_trans (max_le (k0s1_nat_sub_one_le_neg_one h1' (by omega))
          (k0s1_nat_sub_one_le_neg_one h2' (by omega))) (le_max_left _ _)
      · exact le_max_left _ _
    · rcases hD_bd with hq | ⟨_, _, _, _, _, hdb⟩
      · exact le_trans hq (le_max_left _ _)
      · refine le_trans hdb (max_le (le_max_left _ _) ?_)
        split_ifs with hu hv h8
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        · exact le_trans (min_le_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · push Not at hD7
    refine gap2_a2iii_sub1_yle_large (by omega) hw hb hx2D hx2s hs hfit3p hy2t ht hy2q hbig hx3p hy3p hmb3 δ h1 h2 h3 hmid ?_
    rcases hD_bd with hq | ⟨_, hua, _, hvb, hsum, hdb⟩
    · exact le_trans hq (le_max_left _ _)
    · refine le_trans hdb (max_le (le_max_left _ _) ?_)
      have hu3 : uD ≠ 2 := by omega
      have hv3 : vD ≠ 2 := by omega
      have hD8 : 8 ≤ D := by omega
      simp only [hu3, hv3, hD8, ↓reduceIte]
      exact le_max_right _ _

private lemma k0s1_yle_hD_inbox {D w bstar x2 y2 x3 y3 uD vD : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    (hu2 : 2 ≤ uD) (hv2 : 2 ≤ vD) (hsum : uD + vD = D + 1)
    {au bv : ℕ} (hau2 : uD = 2 → au ≤ x2) (hau3 : 3 ≤ uD → au ≤ x3)
    (hbv2 : vD = 2 → bv ≤ y2) (hbv3 : 3 ≤ vD → bv ≤ y3) {dD : ℤ}
    (hD_q2 : dD ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (((min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) - 1 : ℕ) : ℤ) - w)) :
    let x3p := min x3 (gap2Q w bstar 3)
    let y3p := min y3 (gap2Q w bstar 3)
    dD ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (if uD = 2 then (((x2 + min (gap2Q w bstar (D - 1)) y3p - 1 : ℕ) : ℤ) - w)
       else if vD = 2 then (((y2 + min (gap2Q w bstar (D - 1)) x3p - 1 : ℕ) : ℤ) - w)
       else if 8 ≤ D then min (((gap2Q w bstar 3 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w)
         (((x3p + y3p - 1 : ℕ) : ℤ) - w)
       else (((x3p + y3p - 1 : ℕ) : ℤ) - w)) := by
  intro x3p y3p
  refine le_trans hD_q2 (max_le (le_max_left _ _) ?_)
  split_ifs with hu hv h8
  · have hvD : vD = D - 1 := by omega
    have h1 := hau2 hu; have h2 := hbv3 (by omega)
    have h3 : gap2Q w bstar vD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    rw [hvD] at h3 ⊢
    have hle : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar (D - 1)) ≤
        x2 + min (gap2Q w bstar (D - 1)) y3p := by dsimp only [y3p]; omega
    exact le_trans (k0s1_int_sub_mono hle) (le_max_right _ _)
  · have huD : uD = D - 1 := by omega
    have h1 := hbv2 hv; have h2 := hau3 (by omega)
    have h3 : gap2Q w bstar uD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    rw [huD] at h3 ⊢
    have hle : min au (gap2Q w bstar (D - 1)) + min bv (gap2Q w bstar vD) ≤
        y2 + min (gap2Q w bstar (D - 1)) x3p := by dsimp only [x3p]; omega
    exact le_trans (k0s1_int_sub_mono hle) (le_max_right _ _)
  · have h1 := hau3 (by omega); have h2 := hbv3 (by omega)
    have h3 : gap2Q w bstar uD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have h4 : gap2Q w bstar vD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have hle_xy : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ x3p + y3p := by
      dsimp only [x3p, y3p]; omega
    have hle_q36 : gap2Q w bstar uD + gap2Q w bstar vD ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by
      by_cases h45 : 4 ≤ uD ∧ 4 ≤ vD
      · have h45le : gap2Q w bstar 4 + gap2Q w bstar 5 ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by unfold gap2Q; omega
        rcases (by omega : (4 ≤ uD ∧ 5 ≤ vD) ∨ (5 ≤ uD ∧ 4 ≤ vD)) with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact le_trans (Nat.add_le_add (gap2Q_anti w bstar ha) (gap2Q_anti w bstar hb')) h45le
        · rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (gap2Q_anti w bstar hb') (gap2Q_anti w bstar ha)) h45le
      · rcases (by omega : (uD = 3 ∧ 6 ≤ vD) ∨ (6 ≤ uD ∧ vD = 3)) with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [ha]; exact Nat.add_le_add_left (gap2Q_anti w bstar hb') _
        · rw [hb', Nat.add_comm]; exact Nat.add_le_add_left (gap2Q_anti w bstar ha) _
    have hle_q : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ gap2Q w bstar 3 + gap2Q w bstar 6 :=
      le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hle_q36
    exact le_trans (le_min (k0s1_int_sub_mono hle_q) (k0s1_int_sub_mono hle_xy)) (le_max_right _ _)
  · have h1 := hau3 (by omega); have h2 := hbv3 (by omega)
    have h3 : gap2Q w bstar uD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have h4 : gap2Q w bstar vD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have hle_xy : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ x3p + y3p := by
      dsimp only [x3p, y3p]; omega
    exact le_trans (k0s1_int_sub_mono hle_xy) (le_max_right _ _)

private lemma k0s1_yle_small {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) {a b : List ℕ} {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {X : Finset (Fin N)}
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hmb_lt : starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hsmall : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ w + 1)
    (f u v α0 β0 : ℕ → ℕ)
    (hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1)
    (hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1)
    (hu1_ws : ∀ h ∈ Finset.Icc 2 D, u h = 1 → w - (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + D ≤
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 + 1)
    (hf1_m1 : (f 1 : ℤ) - (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤ -1)
    (hiso_1h : ∀ h, 2 ≤ h → f h ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h - 1 →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 (h - 1) : ℤ) - (w : ℤ) ≤
        (w : ℤ) - (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + 1 -
        countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 3)
    (hv1_m1 : ∀ h, 2 ≤ h → f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h +
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (h - 1) 0 : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  refine gap2_peel_to_sum_le (by omega) H f α0 β0 hαβ0 (Finset.sum_nonpos (fun h hh => ?_))
  by_cases h1 : h = 1
  · subst h1; simp only [↓reduceIte]; exact le_trans hf1_m1 (by decide)
  · simp only [h1, ↓reduceIte]
    have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
    have hhD := (Finset.mem_Icc.mp hh).2
    have hcase : (1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧ f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨ f h ≤ w - 1 := by
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩); exact Or.inl ⟨t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · exact Or.inl ⟨t1.1, t1.2.2.1, t1.2.2.2.2.1, t1.2.2.2.2.2⟩
        · have : countGe a' (u h) ≤ a'.length := by rw [← hx1]; exact countGe_antitone_nat a' t2.1
          exact Or.inr (by omega)
        · have : countGe b' (v h) ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' t3.2.1
          exact Or.inr (by omega)
    rcases hcase with ⟨hu1, hv1, hsum, hfle⟩ | hfw
    · have ⟨hαe, hβe⟩ := hαβ_in h ⟨hu1, hv1⟩; rw [hαe, hβe]
      by_cases hu_eq1 : u h = 1
      · have hws := hu1_ws h (Finset.mem_Icc.mpr ⟨hh2, hhD⟩) hu_eq1
        have hvh : v h = h := by omega
        rw [hu_eq1, hvh] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
        exact le_trans (hiso_1h h hh2 hfle) (by omega)
      · by_cases hv_eq1 : v h = 1
        · have huh : u h = h := by omega
          rw [hv_eq1, huh] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
          exact le_trans (hv1_m1 h hh2 hfle) (max_le (by decide) (by omega))
        · have := countGe_antitone_nat a' (show 2 ≤ u h by omega)
          have := countGe_antitone_nat b' (show 2 ≤ v h by omega); omega
    · omega

private lemma k0s1_yle_close {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hx2D : D - 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
    (hx2s : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hfit3 : 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 3 ≤ 2 * w + 1)
    (hx2_ex : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)))
    (hmb3 : 3 * starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card ≤
      2 * w + 1 + ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2))
    (hmb_lt : starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hy2q : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (f u v α0 β0 : ℕ → ℕ)
    (hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1)
    (hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1)
    (hu1_ws : ∀ h ∈ Finset.Icc 2 D, u h = 1 → w - (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + D ≤
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 + 1)
    (hf1_bd : (f 1 : ℤ) - (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤
      (max (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length : ℤ) - 1 - w)
    (hiso_1h : ∀ h, 2 ≤ h → f h ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h - 1 →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 (h - 1) : ℤ) - (w : ℤ) ≤
        (w : ℤ) - (a.drop (∑ K ∈ Ks₁, K.card / 2)).length + 1 -
        countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 3)
    (hv1_m1 : ∀ h, 2 ≤ h → f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h +
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (h - 1) 0 : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (hf2_21 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 ≤ f 2)
    (hf3_22 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hD_1D_Cb : u D = 1 → v D = 0 → 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      f D ≤ ((a.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2) + (w - 2) / 3)
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set s := a'.length; set t := b'.length
  set x2 := countGe a' 2; set y2 := countGe b' 2
  set x3 := countGe a' 3; set y3 := countGe b' 3
  set x3p := min x3 (gap2Q w bstar 3); set y3p := min y3 (gap2Q w bstar 3)
  set mb := starPackCap b' K_star.card
  change s ≤ w at hs; change t ≤ w at ht
  change excessSum a' + 2 * s ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * t at hb_not
  have hw_eq : K_star.card / 2 = w := by omega
  have hy2t : y2 ≤ t := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have hx32 : x3 ≤ x2 := countGe_antitone_nat a' (by decide)
  have hy32 : y3 ≤ y2 := countGe_antitone_nat b' (by decide)
  have hx2q : x2 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  have hx2_pos : 1 ≤ x2 := by omega
  have hy2_pos : 1 ≤ y2 := by omega
  have hfit3p : 2 * s + x2 + x3p ≤ 2 * w + 1 := by have : x3p ≤ x3 := min_le_left _ _; omega
  let α : ℕ → ℕ := fun h => if h = 3 ∧ u 3 = 2 ∧ v 3 = 2 then (bestTau3 H).1 else α0 h
  let β : ℕ → ℕ := fun h => if h = 3 ∧ u 3 = 2 ∧ v 3 = 2 then (bestTau3 H).2 else β0 h
  refine gap2_peel_to_sum_le (by omega) H f α β (fun h hh => by
    dsimp only [α, β]; split_ifs with h3
    · rw [h3.1]; exact bestTau3_sum H
    · exact hαβ0 h hh) ?_
  let δ : ℕ → ℤ := fun h => if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)
  change ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0
  have hδ1 : δ 1 - w ≤ (max s t : ℤ) - 1 - w := by dsimp only [δ]; simp only [↓reduceIte]; exact hf1_bd
  have hδ2 : δ 2 - w ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - w ≤ (w : ℤ) - s + 1 - x2) := by
    have ⟨hu2, _, hv2, _, hsum, hfle⟩ := h123 2 (by decide)
    have ⟨hαe, hβe⟩ := hαβ_in 2 ⟨hu2, hv2⟩
    dsimp only [δ, α, β]; simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide, false_and, ↓reduceIte, hαe, hβe]
    rcases (by omega : (u 2 = 1 ∧ v 2 = 2) ∨ (u 2 = 2 ∧ v 2 = 1)) with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · right
      have hws := hu1_ws 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
      have h2lb := hf2_21 hx2_pos
      rw [h1, h2'] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
      exact ⟨hws, by omega, le_trans (hiso_1h 2 le_rfl hfle) (by omega)⟩
    · left; rw [h1, h2'] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hx2_pos hb_not
      change x2 + t ≤ mb + 1 + tauAB H (2 - 1) 0 at hu43
      exact k0s1_sub_le_add (w := w) hfle hu43
  have hδ3 : (δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
        δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - w ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    have ⟨hu3, _, hv3, _, hsum, hfle⟩ := h123 3 (by decide)
    have ⟨hαe, hβe⟩ := hαβ_in 3 ⟨hu3, hv3⟩
    rcases (by omega : (u 3 = 1 ∧ v 3 = 3) ∨ (u 3 = 3 ∧ v 3 = 1) ∨ (u 3 = 2 ∧ v 3 = 2)) with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · right; right
      have hws := hu1_ws 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) h1
      dsimp only [δ, α, β]; simp only [show (3 : ℕ) ≠ 1 by decide, h1, h2', show ¬(1 = 2) by decide, false_and, and_false, ↓reduceIte, hαe, hβe]
      rw [h1, h2', hx1] at hfle; simp only [Nat.sub_self]
      have hx3le : x3p ≤ x3 := min_le_left _ _
      exact ⟨hws, le_trans (hiso_1h 3 (by decide) hfle) (by omega)⟩
    · right; left
      dsimp only [δ, α, β]; simp only [show (3 : ℕ) ≠ 1 by decide, h1, h2', show ¬(3 = 2) by decide, false_and, and_false, ↓reduceIte, hαe, hβe]
      rw [h1, h2', hy1] at hfle; simp only [Nat.sub_self]
      have h3lb := hf3_22 hx2_pos hy2_pos
      have hx3_pos : 1 ≤ x3 := by omega
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hx3_pos hb_not
      change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
      exact k0s1_sub_le_add (w := w) hfle hu43
    · left
      have hbest02 : tauAB H 0 2 ≤ tauAB H (α 3) (β 3) := by dsimp only [α, β]; simp [h1, h2', le_bestTau3_02]
      have hbest20 : tauAB H 2 0 ≤ tauAB H (α 3) (β 3) := by dsimp only [α, β]; simp [h1, h2', le_bestTau3_20]
      have hiso3 := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hs_pos ha_fit
      change y3 ≤ (K_star.card + 1 - (excessSum a' + 2 * s)) + tauAB H 0 (3 - 1) at hiso3
      simp only [show (3 - 1 : ℕ) = 2 by rfl] at hiso3
      have hx3p_le : x3p ≤ x3 := min_le_left _ _
      rw [h1, h2'] at hfle
      dsimp only [δ]; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
      refine ⟨by omega, by omega, fun hx3pos => ?_⟩
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide)
        (by change 1 ≤ x3; exact le_trans hx3pos hx3p_le) hb_not
      change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
      simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43; omega
  have hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1))) := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp hh).1; have hhD : h ≤ D := le_trans (Finset.mem_Icc.mp hh).2 (Nat.sub_le D 1)
    dsimp only [δ, α, β]; simp only [show h ≠ 1 by omega, show h ≠ 3 by omega, false_and, ↓reduceIte]
    rcases h4D h (Finset.mem_Icc.mpr ⟨hh4, hhD⟩) with ⟨hu1, _, hv1, _, hsum, hfle⟩ | ⟨hu1, _, _, _, hfle⟩ | ⟨_, hv1, _, _, hfle⟩
    · have ⟨hαe, hβe⟩ := hαβ_in h ⟨hu1, hv1⟩; rw [hαe, hβe]
      by_cases hu_eq1 : u h = 1
      · have hws := hu1_ws h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) hu_eq1
        have hvh : v h = h := by omega
        rw [hu_eq1, hvh] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
        exact le_trans (le_trans (hiso_1h h (by omega) hfle) (by omega)) (le_max_left _ _)
      · by_cases hv_eq1 : v h = 1
        · have huh : u h = h := by omega
          rw [hv_eq1, huh] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
          exact le_trans (hv1_m1 h (by omega) hfle) (max_le (le_max_left _ _) (le_trans (by omega) (le_max_left _ _)))
        · have hm := gap2_layer_mid_uv2_bound hD hw hb hh4 ⟨by omega, by omega⟩ hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
          dsimp only at hm
          rw [show min (countGe a' 2) (gap2Q w bstar 2) = x2 from min_eq_left hx2q,
            show min (countGe b' 2) (gap2Q w bstar 2) = y2 from min_eq_left hy2q] at hm
          exact le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) hm
    · have : countGe a' (u h) ≤ w := le_trans (by rw [← hx1]; exact countGe_antitone_nat a' hu1) hs
      exact le_trans (by omega) (le_max_left _ _)
    · have : countGe b' (v h) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' hv1) ht
      exact le_trans (by omega) (le_max_left _ _)
  have ⟨hne1, hne3, hw6, hbw⟩ := k0s1_D_aux hD hw hb
  rcases h4D D (Finset.mem_Icc.mpr ⟨le_trans (by decide) hD, le_rfl⟩) with ⟨hu1, hua, hv1, hvb, hsum, hfle⟩ | ⟨hu1, _, hv0, _, hfle⟩ | ⟨hu0, hv1, _, _, hfle⟩
  · have ⟨huD2, hvD2⟩ := k0s1_D_uv2 ha₁ hb₁ hab hua hvb hsum
    have ⟨hαe, hβe⟩ := hαβ_in D ⟨hu1, hv1⟩
    have hD_q2 := gap2_layer_uv_le_q2_bound hw6 hbw ha hb_val hArr hK hw_eq hKs₁ hbstar huD2 hvD2 hx2q hy2q
    dsimp only at hD_q2
    have hD_q2' : δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (((min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) - 1 : ℕ) : ℤ) - w) := by
      dsimp only [δ, α, β]; simp only [hne1, hne3, false_and, ↓reduceIte, hαe, hβe]
      exact le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) hD_q2
    exact k0s1_yle_not1D hD hw ha₁ hb₁ hab hb hb7 hb3 hx2D hx2s hs hfit3p hy2t ht hy2q hbig
      (min_le_min hx32 le_rfl) (min_le_min hy32 le_rfl) hmb3 δ hδ1 hδ2 hδ3 hmid
      (Or.inr ⟨huD2, hua, hvD2, hvb, hsum,
        k0s1_yle_hD_inbox hD hw huD2 hvD2 hsum
          (fun h => by rw [h]) (fun h => countGe_antitone_nat a' h)
          (fun h => by rw [h]) (fun h => countGe_antitone_nat b' h) hD_q2'⟩)
  · by_cases hu2 : 2 ≤ u D
    · have hle : countGe a' (u D) ≤ x2 := countGe_antitone_nat a' hu2
      have hD_q2 : δ D - w ≤ (gap2Q w bstar 2 : ℤ) - 1 - w := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0s1_le_q2_m1 (le_trans hfle (Nat.sub_le_sub_right hle 1)) hx2q (le_trans hx2_pos hx2q)
      exact k0s1_yle_not1D (uD := 0) (vD := 0) hD hw ha₁ hb₁ hab hb hb7 hb3 hx2D hx2s hs hfit3p hy2t ht hy2q hbig
        (min_le_min hx32 le_rfl) (min_le_min hy32 le_rfl) hmb3 δ hδ1 hδ2 hδ3 hmid (Or.inl hD_q2)
    · have huD1 : u D = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hu2)) hu1
      have hD_bd : δ D - w ≤ (s : ℤ) - x2 + ((w - 2) / 3 : ℤ) - w := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0s1_le_1D_bd (hD_1D_Cb huD1 hv0 hx2_pos) hx2s (le_trans (by decide) hw6)
      have hδ3' : (δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - w ∧
          δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
          (1 ≤ x3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
          δ 3 - w ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
        rcases hδ3 with ⟨ha', hb', hc'⟩ | h | h
        · exact Or.inl ⟨by omega, by omega, fun hx => by have := hc' hx; omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact gap2_k0_sub1_yle_D1D hD hw hb hb7 hx2D hx2s hs hfit3p hy2t ht hy2q hbig
        (le_trans (min_le_left _ _) hx32) (min_le_right _ _)
        (le_trans (min_le_left _ _) hy32) (min_le_right _ _) hmb3 δ hδ1 hδ2 hδ3' hmid (Or.inl hD_bd)
  · by_cases hv2 : 2 ≤ v D
    · have hle : countGe b' (v D) ≤ y2 := countGe_antitone_nat b' hv2
      have hD_q2 : δ D - w ≤ (gap2Q w bstar 2 : ℤ) - 1 - w := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0s1_le_q2_m1 (le_trans hfle (Nat.sub_le_sub_right hle 1)) hy2q (le_trans hy2_pos hy2q)
      exact k0s1_yle_not1D (uD := 0) (vD := 0) hD hw ha₁ hb₁ hab hb hb7 hb3 hx2D hx2s hs hfit3p hy2t ht hy2q hbig
        (min_le_min hx32 le_rfl) (min_le_min hy32 le_rfl) hmb3 δ hδ1 hδ2 hδ3 hmid (Or.inl hD_q2)
    · have hvD1 : v D = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hv2)) hv1
      have hD_bd : δ D - w ≤ (t : ℤ) - y2 + ((w - 2) / 3 : ℤ) - w := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0s1_le_1D_bd (hD_1D_Ca hu0 hvD1 hy2_pos) hy2t (le_trans (by decide) hw6)
      have hδ3' : (δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - w ∧
          δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
          (1 ≤ x3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
          δ 3 - w ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ δ 3 - w ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
        rcases hδ3 with ⟨ha', hb', hc'⟩ | h | h
        · exact Or.inl ⟨by omega, by omega, fun hx => by have := hc' hx; omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact gap2_k0_sub1_yle_D1D hD hw hb hb7 hx2D hx2s hs hfit3p hy2t ht hy2q hbig
        (le_trans (min_le_left _ _) hx32) (min_le_right _ _)
        (le_trans (min_le_left _ _) hy32) (min_le_right _ _) hmb3 δ hδ1 hδ2 hδ3' hmid (Or.inr hD_bd)

/-! ### 3. Unified Subcase III.1 & Unified `One Fits` Dispatchers -/

theorem gap2_k0_sub1_close {N D w a₁ b₁ bstar bonus : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hbonus : 1 ≤ bonus)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hb_le : ∀ y ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), y ≤ b₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (heb1 : (∑ k ∈ Finset.Icc 1 a₁, countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) k) +
      (∑ ℓ ∈ Finset.Icc 1 b₁, countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) ℓ) ≤
      2 * w + 1 + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (f u v : ℕ → ℕ)
    (hf2_21 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 ≤ f 2)
    (hf3_22 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h)
    (hD_1D_Cb : u D = 1 → v D = 0 → 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      f D ≤ ((a.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2) + (w - 2) / 3)
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3)
    (hPa_lt : ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1)).card - 1 <
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k))
    (hMsum : (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus := by
  by_cases hdone : ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus
  · exact hdone
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  change (∑ k ∈ Finset.Icc 1 a₁, countGe a' k) + (∑ ℓ ∈ Finset.Icc 1 b₁, countGe b' ℓ) ≤ 2 * w + 1 + H.edgeSet.ncard at heb1
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hx2s : countGe a' 2 ≤ a'.length := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hmb3 : 3 * starPackCap b' K_star.card ≤ 2 * w + 1 + (b'.length - countGe b' 2) := by
    have := starPackCap_3_bound hb'_val K_star.card; omega
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  have hsum3_le : countGe a' 2 + countGe a' 3 ≤ excessSum a' := by
    have hSa := sum_countGe_drop_eq (W := 0) ha'_val (ha_le _ (List.getElem_mem _))
    simp only [List.drop_zero] at hSa
    have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 a₁ := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_Icc]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => countGe a' k) hsub
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, hx1] at hle
    omega
  have hfit3 : 2 * a'.length + countGe a' 2 + countGe a' 3 ≤ 2 * w + 1 := by omega
  have hfit2 : 2 * a'.length + countGe a' 2 ≤ 2 * w + 1 := by omega
  -- Extract `Ma ≤ 2`, `D - 1 ≤ x2`, `hu1_ws` from `k0m_grid_abel_decomp` + `gap2_tight_b`:
  have huv_g : ∀ h ∈ Finset.Icc 1 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0) ∨ (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁) := fun h hh => by
    by_cases h3 : h ≤ 3
    · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
      exact Or.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
      · exact Or.inl ⟨t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨t2.1, t2.2.1, t2.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨t3.1, t3.2.1, t3.2.2.1⟩)
  have hdecomp := k0m_grid_abel_decomp ha₁ hb₁ hab u v huv_g
    (fun k => if k = 0 then 0 else countGe a' k) (fun ℓ => if ℓ = 0 then 0 else countGe b' ℓ)
    (fun k hk _ => by simp only [show k ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte]; exact countGe_antitone_nat a' (by omega))
    rfl (fun j hj => by simp only [show j ≠ 0 by omega, ↓reduceIte]; rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi; have := ha_le a'[i] (List.getElem_mem i.isLt); have := (Finset.mem_filter.mp hi).2; omega)
    (fun ℓ hℓ _ => by simp only [show ℓ ≠ 0 by omega, show ℓ + 1 ≠ 0 by omega, ↓reduceIte]; exact countGe_antitone_nat b' (by omega))
    rfl (fun j hj => by simp only [show j ≠ 0 by omega, ↓reduceIte]; rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi; have := hb_le b'[i] (List.getElem_mem i.isLt); have := (Finset.mem_filter.mp hi).2; omega)
  dsimp only at hdecomp
  have hsum_le : (∑ h ∈ Finset.Icc 1 D, f h) + D ≤
      ∑ h ∈ Finset.Icc 1 D, ((if u h = 0 then 0 else countGe a' (u h)) + (if v h = 0 then 0 else countGe b' (v h))) := by
    have hcard : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
    calc (∑ h ∈ Finset.Icc 1 D, f h) + D = ∑ h ∈ Finset.Icc 1 D, (f h + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun h hh => by
            have hfpos := hall h hh
            by_cases h3 : h ≤ 3
            · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
              simp only [show u h ≠ 0 by omega, show v h ≠ 0 by omega, ↓reduceIte]; omega
            · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
              · simp only [show u h ≠ 0 by omega, show v h ≠ 0 by omega, ↓reduceIte]; omega
              · simp only [show u h ≠ 0 by omega, t2.2.2.1, ↓reduceIte, add_zero]; omega
              · simp only [t3.1, show v h ≠ 0 by omega, ↓reduceIte, zero_add]; omega)
  set Ma := (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
  set Mb := (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ)
  set Abad := ∑ k ∈ (Finset.Icc 1 a₁).filter (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k < Ma),
    ((if k = 0 then 0 else countGe a' k) - (if k + 1 = 0 then 0 else countGe a' (k + 1)))
  set Bbad := ∑ ℓ ∈ (Finset.Icc 1 b₁).filter (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ < Mb),
    ((if ℓ = 0 then 0 else countGe b' ℓ) - (if ℓ + 1 = 0 then 0 else countGe b' (ℓ + 1)))
  have hAbad_ge : a'.length - countGe a' 2 ≤ Abad := by
    have h1mem : 1 ∈ (Finset.Icc 1 a₁).filter (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k < Ma) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hPa_lt⟩
    have hle := Finset.single_le_sum (f := fun k => (if k = 0 then 0 else countGe a' k) - (if k + 1 = 0 then 0 else countGe a' (k + 1)))
      (fun _ _ => Nat.zero_le _) h1mem
    simp only [show (1 : ℕ) ≠ 0 by decide, show (1 + 1 : ℕ) ≠ 0 by decide, ↓reduceIte, hx1] at hle; exact hle
  have hSa_c : ∑ k ∈ Finset.Icc 1 a₁, (if k = 0 then 0 else countGe a' k) = ∑ k ∈ Finset.Icc 1 a₁, countGe a' k :=
    Finset.sum_congr rfl (fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega])
  have hSb_c : ∑ ℓ ∈ Finset.Icc 1 b₁, (if ℓ = 0 then 0 else countGe b' ℓ) = ∑ ℓ ∈ Finset.Icc 1 b₁, countGe b' ℓ :=
    Finset.sum_congr rfl (fun ℓ hℓ => by simp [show ℓ ≠ 0 by have := (Finset.mem_Icc.mp hℓ).1; omega])
  have habel := hdecomp.2
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hx1, hy1, hSa_c, hSb_c] at habel
  change ∑ h ∈ Finset.Icc 1 D, ((if u h = 0 then 0 else countGe a' (u h)) + (if v h = 0 then 0 else countGe b' (v h))) + Abad + Bbad ≤
    Ma * a'.length + Mb * b'.length + (∑ k ∈ Finset.Icc 1 a₁, countGe a' k) + (∑ ℓ ∈ Finset.Icc 1 b₁, countGe b' ℓ) at habel
  have htight := gap2_tight_b (bonus := bonus) (Abad := Abad) (Bbad := Bbad)
    (by omega : 2 ≤ D) hs ht hMsum heb1 (by omega)
  have ⟨_, hx2D, _, hMa2_ws⟩ := gap2_a2iii_sub1_Ma_le_two hD (by omega : 1 ≤ Ma) hx2s hs hfit2 (by omega)
  have hu1_ws : ∀ h ∈ Finset.Icc 2 D, u h = 1 → w - a'.length + D ≤ countGe a' 2 + 1 := fun h hh hu1 => by
    have h1A : 1 ∈ (Finset.Icc 1 D).filter (fun j => 1 ≤ u j ∧ u j ≤ 1) := by
      have := h123 1 (by decide)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
    have hhA : h ∈ (Finset.Icc 1 D).filter (fun j => 1 ≤ u j ∧ u j ≤ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, by omega, by omega⟩
    have hcard : 2 ≤ ((Finset.Icc 1 D).filter (fun j => 1 ≤ u j ∧ u j ≤ 1)).card := by
      calc 2 = ({1, h} : Finset ℕ).card := by rw [Finset.card_pair (by have := (Finset.mem_Icc.mp hh).1; omega)]
        _ ≤ _ := Finset.card_le_card (by intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'; exact h1A; rwa [Finset.mem_singleton.mp hj'])
    exact hMa2_ws (by omega)
  suffices hmain : ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard by omega
  let α0 : ℕ → ℕ := fun h => if 1 ≤ u h ∧ 1 ≤ v h then u h - 1 else 0
  let β0 : ℕ → ℕ := fun h => if 1 ≤ u h ∧ 1 ≤ v h then v h - 1 else h - 1
  have hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1 := fun h hh => by
    dsimp only [α0, β0]; split_ifs with huv
    · rcases huv_g h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3 <;> omega
    · omega
  have hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1 := fun h huv => ⟨if_pos huv, if_pos huv⟩
  have hf1_bd : (f 1 : ℤ) - (matchingNum H : ℤ) - (w : ℤ) ≤ (max a'.length b'.length : ℤ) - 1 - w := by
    have t := h123 1 (by decide); rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
  have hf1_m1 : (f 1 : ℤ) - (matchingNum H : ℤ) - (w : ℤ) ≤ -1 := le_trans hf1_bd (by omega)
  have hiso_1h : ∀ h, 2 ≤ h → f h ≤ a'.length + countGe b' h - 1 →
      (f h : ℤ) - (tauAB H 0 (h - 1) : ℤ) - (w : ℤ) ≤ (w : ℤ) - a'.length + 1 - countGe a' 2 - countGe a' 3 := fun h hh hfle => by
    have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) hh hs_pos ha_fit
    change countGe b' h ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (h - 1) at hiso
    omega
  have hv1_m1 : ∀ h, 2 ≤ h → f h ≤ countGe a' h + b'.length - 1 →
      (f h : ℤ) - (tauAB H (h - 1) 0 : ℤ) - (w : ℤ) ≤ max (-1 : ℤ) ((starPackCap b' K_star.card : ℤ) - w) := fun h hh hfle => by
    by_cases hx0 : countGe a' h = 0
    · rw [hx0, zero_add] at hfle; exact le_trans (by omega) (le_max_left _ _)
    · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh (by change 1 ≤ countGe a' h; omega) hb_not
      change countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 at hu43
      exact le_trans (k0s1_sub_le_add (w := w) hfle hu43) (le_max_right _ _)
  by_cases hygt : gap2Q w bstar 2 < countGe b' 2
  · exact k0s1_ygt_close hD hw ha₁ hb₁ hab hb hb7 hb3 ha hb_val hArr hK hK_odd hKs₁ hbstar hs ht hs_pos
      hb_not hx1 hy1 hx2D hx2s hfit2 hmb3 hmb_lt hygt f u v α0 β0 hαβ0 hαβ_in hu1_ws hf1_m1 hiso_1h hv1_m1 hf3_22 h123 h4D
  · push Not at hygt
    by_cases hsmall : countGe a' 2 + countGe b' 2 ≤ w + 1
    · exact k0s1_yle_small hD hs ht hx1 hy1 hmb_lt hsmall f u v α0 β0 hαβ0 hαβ_in hu1_ws hf1_m1 hiso_1h hv1_m1 h123 h4D
    · push Not at hsmall
      exact k0s1_yle_close hD hw ha₁ hb₁ hab hb hb7 hb3 ha hb_val hArr hK hK_odd hKs₁ hbstar hs ht hs_pos
        ha_fit hb_not hx1 hy1 hx2D hx2s hfit3 (le_trans (Nat.le_add_right _ _) hsum3_le) hmb3 hmb_lt hygt hsmall f u v α0 β0 hαβ0 hαβ_in hu1_ws
        hf1_bd hiso_1h hv1_m1 hf2_21 hf3_22 h123 h4D hD_1D_Cb hD_1D_Ca

/-- **Unified `k = 0` One-Fits (`a'` fits, `b'` does not fit) Closure** for ALL `5 ≤ D`! -/
theorem gap2_k0_one_fits_close {N D w a₁ b₁ bstar bonus : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hbonus : 1 ≤ bonus)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hb_le : ∀ y ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), y ≤ b₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (heb1 : (∑ k ∈ Finset.Icc 1 a₁, countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) k) +
      (∑ ℓ ∈ Finset.Icc 1 b₁, countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) ℓ) ≤
      2 * w + 1 + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (f u v : ℕ → ℕ)
    (hf2_21 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 ≤ f 2)
    (hf2_12 : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 2)
    (hf3_22 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h)
    (hD_1D_Cb : u D = 1 → v D = 0 → 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      f D ≤ ((a.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2) + (w - 2) / 3)
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3)
    (hMsum : (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus := by
  have hPa_le : ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1)).card - 1 ≤
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) :=
    Finset.le_sup (f := fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  by_cases hlt : ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1)).card - 1 <
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
  · exact gap2_k0_sub1_close hD hw ha₁ hb₁ hab hb hb7 hb3 hbonus ha hb_val hArr hK hK_odd hKs₁ hbstar
      ha_le hb_le hs ht hs_pos ht_pos hnu ha_fit hb_not heb1 f u v hf2_21 hf3_22 h123 h4D hall hD_1D_Cb hD_1D_Ca hlt hMsum
  · exact le_trans (gap2_k0_sub2_close hD hw ha₁ hb₁ hab hb hb7 hb3 ha hb_val hArr hK hK_odd hKs₁ hbstar
      ha_le hs ht hs_pos ht_pos hnu ha_fit hb_not f u v hf2_12 hf3_22 h123 h4D hall hD_1D_Ca (by omega) hMsum)
      (Nat.le_add_right _ _)

end Erdos561
