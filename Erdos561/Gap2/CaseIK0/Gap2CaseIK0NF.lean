module

public import Erdos561.Gap2.Arith.Gap2CaseIK0MixedArith
public import Erdos561.Gap2.Single.Gap2SingleA2II

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma k0nf_nat_sub_one_le_neg_one {a w : ℕ} (ha : a ≤ w) (hw : 1 ≤ w) :
    ((a - 1 : ℕ) : ℤ) - (w : ℤ) ≤ -1 := by omega

private lemma k0nf_int_sub_mono {a b w : ℕ} (h : a ≤ b) :
    ((a - 1 : ℕ) : ℤ) - (w : ℤ) ≤ ((b - 1 : ℕ) : ℤ) - (w : ℤ) :=
  Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right h 1)) (w : ℤ)

private lemma k0nf_sub_le_add {a b c d w : ℕ} (h1 : a ≤ b - 1) (h2 : b ≤ c + 1 + d) :
    (a : ℤ) - (d : ℤ) - (w : ℤ) ≤ (c : ℤ) - (w : ℤ) := by omega

private lemma k0nf_pos_of_big {w x2 y2 f3 z t : ℕ}
    (hbig : w + 1 < x2 + y2) (hlb : x2 + y2 - 1 ≤ f3) (hle : f3 ≤ z + t - 1) (ht : t ≤ w) :
    1 ≤ z := by omega

private lemma k0nf_D_aux {D w bstar : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) :
    D ≠ 1 ∧ D ≠ 3 ∧ 6 ≤ w ∧ bstar < w := ⟨by omega, by omega, by omega, by omega⟩

private lemma k0nf_D_uv2 {D a₁ b₁ uD vD : ℕ}
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hua : uD ≤ a₁) (hvb : vD ≤ b₁) (hsum : uD + vD = D + 1) :
    2 ≤ uD ∧ 2 ≤ vD := ⟨by omega, by omega⟩

private lemma k0nf_le_q2_m1 {f x2 q2 w tau : ℕ} (hf : f ≤ x2 - 1) (hx : x2 ≤ q2) (hq : 1 ≤ q2) :
    (f : ℤ) - (tau : ℤ) - (w : ℤ) ≤ (q2 : ℤ) - 1 - (w : ℤ) := by omega

private lemma k0nf_le_1D_bd {f s x2 w tau : ℕ} (hf : f ≤ s - x2 + (w - 2) / 3) (hs : s ≤ w) (hx : x2 ≤ s) (hw : 2 ≤ w) :
    (f : ℤ) - (tau : ℤ) - (w : ℤ) ≤ ((w - 2) / 3 : ℤ) - (x2 : ℤ) := by omega

private lemma k0nf_case2_D1D_wrap {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hx2s : x2 ≤ s) (hs : s ≤ w) (hy2t : y2 ≤ t) (ht : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ gap2Q w bstar 3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hma3 : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb3 : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ) (hδ1 : δ 1 - w ≤ -1) (hδ2 : δ 2 - w ≤ (max ma mb : ℤ) - w)
    (hδ3 : (δ 3 - w ≤ (max ma mb : ℤ) - w) ∨
      (δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
       (1 ≤ y3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p + s - ma - 1 : ℕ) : ℤ) - w) ∧
       (1 ≤ x3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1))))
    (hD_bd : δ D - w ≤ ((w - 2) / 3 : ℤ) - x2 ∨ δ D - w ≤ ((w - 2) / 3 : ℤ) - y2) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  rcases hD_bd with hCb | hCa
  · have hδ2' : δ 2 - w ≤ (ma : ℤ) - w ∨ δ 2 - w ≤ (mb : ℤ) - w := by
      by_cases h : mb ≤ ma
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hδ3' : (δ 3 - w ≤ (ma : ℤ) - w ∨ δ 3 - w ≤ (mb : ℤ) - w) ∨
        (δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - w ∧
         (1 ≤ x3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w) ∧
         (1 ≤ y3p → δ 3 - w ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)) := by
      rcases hδ3 with hm | ⟨h30, h3a, h3b⟩
      · left; by_cases h : mb ≤ ma
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr ⟨by omega, fun hx => by have := h3b hx; omega, fun hy => by have := h3a hy; omega⟩
    exact gap2_k0_nf_case2_D1D hD hw hb hb7 hx2s hs hy2t ht hx2q hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma3 hmb3 δ hδ1 hδ2' hδ3' hmid hCb
  · have hδ2' : δ 2 - w ≤ (mb : ℤ) - w ∨ δ 2 - w ≤ (ma : ℤ) - w := by
      by_cases h : ma ≤ mb
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hδ3' : (δ 3 - w ≤ (mb : ℤ) - w ∨ δ 3 - w ≤ (ma : ℤ) - w) ∨
        (δ 3 - w ≤ (y2 : ℤ) + x2 - 1 - w ∧
         (1 ≤ y3p → δ 3 - w ≤ (y2 : ℤ) + x2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w) ∧
         (1 ≤ x3p → δ 3 - w ≤ (y2 : ℤ) + x2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) := by
      rcases hδ3 with hm | ⟨h30, h3a, h3b⟩
      · left; by_cases h : ma ≤ mb
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr ⟨by omega, fun hy => by have := h3a hy; omega, fun hx => by have := h3b hx; omega⟩
    have hmid_sw : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
        max (-1 : ℤ) (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((y3p + x3p - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min y3p (gap2Q w bstar 4) + x3p - 1 : ℕ) : ℤ) - w)
               (((y3p + min x3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))) := fun h hh => by
      refine le_trans (hmid h hh) (max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_)))
      split_ifs with h5 h6
      · rw [add_comm x3p y3p]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · rw [add_comm (min x3p (gap2Q w bstar 4)) y3p, add_comm x3p (min y3p (gap2Q w bstar 4)), max_comm]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_max_left _ _
    exact gap2_k0_nf_case2_D1D hD hw hb hb7 hy2t ht hx2s hs hy2q hx2q (by omega)
      hy3_y2 hy3_q3 hx3_x2 hx3_q3 hmb3 hma3 δ hδ1 hδ2' hδ3' hmid_sw hCa

private lemma k0nf_case1_uv3_arith {D w bstar h u_h v_h x2 y2 au bv : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hu3 : 3 ≤ u_h) (hv3 : 3 ≤ v_h) (hsum : u_h + v_h = h + 1)
    (hxu2 : au ≤ x2) (hyv2 : bv ≤ y2) :
    let m2 := min (min x2 y2) (gap2Q w bstar 2)
    (((min au (gap2Q w bstar u_h) + min bv (gap2Q w bstar v_h) - 1 : ℕ) : ℤ) - w) ≤
      max (if m2 = 1 then (0 : ℤ) else -1)
        (max (((m2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
             (((min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else -1)) := by
  intro m2
  have hm1_le : (-1 : ℤ) ≤ if m2 = 1 then (0 : ℤ) else -1 := by split_ifs <;> decide
  have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar hu3
  have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar hv3
  have hq32 : gap2Q w bstar 3 ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by decide)
  have hq43 : gap2Q w bstar 4 ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by decide)
  by_cases h5 : h = 5
  · simp only [h5, ↓reduceIte]
    have hle : min au (gap2Q w bstar u_h) + min bv (gap2Q w bstar v_h) ≤
        min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 := by dsimp only [m2]; omega
    exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
  · by_cases h6 : h = 6
    · simp only [h6, ↓reduceIte]
      have h34 : (u_h = 3 ∧ v_h = 4) ∨ (u_h = 4 ∧ v_h = 3) := by omega
      have hle : min au (gap2Q w bstar u_h) + min bv (gap2Q w bstar v_h) ≤
          max (min m2 (gap2Q w bstar 3) + gap2Q w bstar 4) (min m2 (gap2Q w bstar 4) + gap2Q w bstar 3) := by
        rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [m2] <;> omega
      have hmeq : max (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
          (((min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w) =
          ((max (min m2 (gap2Q w bstar 3) + gap2Q w bstar 4)
            (min m2 (gap2Q w bstar 4) + gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w := by omega
      rw [hmeq]; exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
    · simp only [h5, h6, ↓reduceIte]
      have hq3 := gap2Q_mul_le w bstar 3; have hq4 := gap2Q_mul_le w bstar 4; have hq5 := gap2Q_mul_le w bstar 5
      have hsum_q : gap2Q w bstar u_h + gap2Q w bstar v_h ≤ w := by
        rcases (by omega : (4 ≤ u_h ∧ 4 ≤ v_h) ∨ (3 ≤ u_h ∧ 5 ≤ v_h) ∨ (5 ≤ u_h ∧ 3 ≤ v_h)) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := gap2Q_anti w bstar h1; have := gap2Q_anti w bstar h2; omega
        · have := gap2Q_anti w bstar h2; omega
        · have := gap2Q_anti w bstar h1; omega
      have hle : min au (gap2Q w bstar u_h) + min bv (gap2Q w bstar v_h) ≤ w :=
        le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hsum_q
      exact le_trans (k0nf_nat_sub_one_le_neg_one hle (by omega)) (le_trans hm1_le (le_max_left _ _))

private lemma k0nf_case1_uv2_bound {N D w bstar h u_h v_h : ℕ} {G : SimpleGraph (Fin N)}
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
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hgt : gap2Q w bstar 2 < max (countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
      (countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)) :
    let a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
    let b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let m2 := min (min (countGe a' 2) (countGe b' 2)) (gap2Q w bstar 2)
    ((countGe a' u_h + countGe b' v_h - 1 : ℕ) : ℤ) - (tauAB H (u_h - 1) (v_h - 1) : ℤ) - (w : ℤ) ≤
      max (if m2 = 1 then (0 : ℤ) else -1)
        (max (((m2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
             (((min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else -1)) := by
  intro a' b' H m2
  set x2 := countGe a' 2; set y2 := countGe b' 2
  have hm1_le : (-1 : ℤ) ≤ if m2 = 1 then (0 : ℤ) else -1 := by split_ifs <;> decide
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_lt_w : gap2Q w bstar 2 < w := by omega
  have hx2w : x2 ≤ w := le_trans (by rw [← hx1]; exact countGe_antitone_nat a' (by decide)) hs
  have hy2w : y2 ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' (by decide)) ht
  by_cases hu_eq2 : u_h = 2
  · have hv_eq : v_h = h - 1 := by omega
    rcases lt_max_iff.mp hgt with hxgt | hygt
    · by_cases hyv0 : countGe b' v_h = 0
      · rw [hu_eq2, hyv0, add_zero]
        exact le_trans (by change (((x2 - 1 : ℕ) : ℤ) - _ - w) ≤ -1; omega) (le_trans hm1_le (le_max_left _ _))
      · have hq := lemma43_q_obstruction ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := v_h)
          hbstar (by decide) (by omega) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ countGe b' v_h; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change x2 + countGe b' v_h ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (v_h - 1) at hq
        rw [hu_eq2]
        exact le_trans (by change (((x2 + countGe b' v_h - 1 : ℕ) : ℤ) - _ - w) ≤ -1; omega)
          (le_trans hm1_le (le_max_left _ _))
    · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar hu2 hv2 hs ht
      dsimp only at hq
      have hq_le : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
      rw [hu_eq2, hv_eq] at hq ⊢
      have hle : min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) ≤
          m2 + gap2Q w bstar (h - 1) := by dsimp only [m2, x2, y2] at hygt ⊢; omega
      exact le_trans hq (max_le (le_trans hm1_le (le_max_left _ _))
        (max_le (le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _)))
          (max_le (le_trans (by omega) (le_trans hm1_le (le_max_left _ _)))
            (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))))
  · by_cases hv_eq2 : v_h = 2
    · have hu_eq : u_h = h - 1 := by omega
      rcases lt_max_iff.mp hgt with hxgt | hygt
      · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar hu2 hv2 hs ht
        dsimp only at hq
        have hq_le : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
        rw [hv_eq2, hu_eq] at hq ⊢
        have hle : min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) + min (countGe b' 2) (gap2Q w bstar 2) ≤
            m2 + gap2Q w bstar (h - 1) := by dsimp only [m2, x2, y2] at hxgt ⊢; omega
        exact le_trans hq (max_le (le_trans hm1_le (le_max_left _ _))
          (max_le (le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _)))
            (max_le (le_trans (by omega) (le_trans hm1_le (le_max_left _ _)))
              (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))))
      · by_cases hxu0 : countGe a' u_h = 0
        · rw [hv_eq2, hxu0, zero_add]
          exact le_trans (by change (((y2 - 1 : ℕ) : ℤ) - _ - w) ≤ -1; omega) (le_trans hm1_le (le_max_left _ _))
        · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := u_h) (v := 2)
            hbstar (by omega) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u_h; omega)
          dsimp only at hq; rw [hw_eq] at hq
          change y2 + countGe a' u_h ≤ gap2Q w bstar 2 + 1 + tauAB H (u_h - 1) (2 - 1) at hq
          rw [hv_eq2]
          exact le_trans (by change (((countGe a' u_h + y2 - 1 : ℕ) : ℤ) - _ - w) ≤ -1; omega)
            (le_trans hm1_le (le_max_left _ _))
    · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar hu2 hv2 hs ht
      dsimp only at hq
      have hxu2 : countGe a' u_h ≤ x2 := countGe_antitone_nat a' (by omega)
      have hyv2 : countGe b' v_h ≤ y2 := countGe_antitone_nat b' (by omega)
      have hqu2 : gap2Q w bstar u_h ≤ gap2Q w bstar 2 := gap2Q_anti w bstar hu2
      have hqv2 : gap2Q w bstar v_h ≤ gap2Q w bstar 2 := gap2Q_anti w bstar hv2
      have h3core := k0nf_case1_uv3_arith hD hw hb (by omega) (by omega) hsum hxu2 hyv2
      dsimp only at h3core
      have hqu_m1 : (gap2Q w bstar u_h : ℤ) - (w : ℤ) ≤ -1 := by omega
      have hqv_m1 : (gap2Q w bstar v_h : ℤ) - (w : ℤ) ≤ -1 := by omega
      refine le_trans hq (max_le (le_trans hm1_le (le_max_left _ _))
        (max_le h3core (max_le (le_trans hqu_m1 (le_trans hm1_le (le_max_left _ _)))
          (le_trans hqv_m1 (le_trans hm1_le (le_max_left _ _))))))

private lemma k0nf_case2a_not1D {D w a₁ b₁ bstar x2 y2 x3p y3p ma mb uD vD : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hxs : x2 ≤ w) (hyt : y2 ≤ w) (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hma : 3 * ma ≤ 2 * w + 1 + (w - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (w - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - w ≤ -1)
    (h2 : δ 2 - w ≤ (max ma mb : ℤ) - w)
    (h3 : δ 3 - w ≤ (max ma mb : ℤ) - w)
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
          else if 8 ≤ D then min (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w)
          else (((x3p + y3p - 1 : ℕ) : ℤ) - w)))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  set m2 := min x2 y2
  have hm2_le : m2 ≤ gap2Q w bstar 2 := le_trans (min_le_left _ _) hx2q
  have hm2_big : w + 1 < m2 + gap2Q w bstar 2 := by dsimp only [m2]; omega
  have hmb_le : (max ma mb : ℤ) - w ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) := by dsimp only [m2]; omega
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  refine gap2_a2ii_case2a hD hw hb hb7 hm2_le hm2_big δ h1 (le_trans h2 hmb_le) (le_trans h3 hmb_le) ?_ ?_
  · intro h hh
    refine le_trans (hmid h hh) (max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_)))
    · have hle : x2 + min (gap2Q w bstar (h - 1)) y3p ≤ min m2 (gap2Q w bstar (h - 1)) + gap2Q w bstar 2 := by
        dsimp only [m2]; omega
      exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hle : y2 + min (gap2Q w bstar (h - 1)) x3p ≤ min m2 (gap2Q w bstar (h - 1)) + gap2Q w bstar 2 := by
        dsimp only [m2]; omega
      exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _))
    · split_ifs with h5 h6
      · have hle : x3p + y3p ≤ min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 := by dsimp only [m2]; omega
        exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h1' : min x3p (gap2Q w bstar 4) + y3p ≤ gap2Q w bstar 3 + gap2Q w bstar 4 :=
          le_trans (Nat.add_le_add (min_le_right _ _) hy3_q3) (by rw [Nat.add_comm])
        have h2' : x3p + min y3p (gap2Q w bstar 4) ≤ gap2Q w bstar 3 + gap2Q w bstar 4 :=
          Nat.add_le_add hx3_q3 (min_le_right _ _)
        exact le_trans (max_le (k0nf_int_sub_mono h1') (k0nf_int_sub_mono h2'))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_max_left _ _
  · by_cases hD7 : D ≤ 7 ∨ min a₁ b₁ = 3
    · left; refine ⟨hD7.elim hb7 hb3, ?_⟩
      rcases hD_bd with hq | ⟨_, _, _, _, _, hdb⟩
      · exact le_trans hq (le_max_left _ _)
      · refine le_trans hdb (max_le (le_max_left _ _) ?_)
        split_ifs with hu hv h8
        · have hle : x2 + min (gap2Q w bstar (D - 1)) y3p ≤ min m2 (gap2Q w bstar (D - 1)) + gap2Q w bstar 2 := by
            dsimp only [m2]; omega
          exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hle : y2 + min (gap2Q w bstar (D - 1)) x3p ≤ min m2 (gap2Q w bstar (D - 1)) + gap2Q w bstar 2 := by
            dsimp only [m2]; omega
          exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hle : x3p + y3p ≤ min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 := by dsimp only [m2]; omega
          exact le_trans (min_le_right _ _) (le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have hle : x3p + y3p ≤ min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 := by dsimp only [m2]; omega
          exact le_trans (k0nf_int_sub_mono hle) (le_trans (le_max_right _ _) (le_max_right _ _))
    · push Not at hD7
      right; refine ⟨by omega, ?_⟩
      rcases hD_bd with hq | ⟨_, hua, _, hvb, hsum, hdb⟩
      · exact le_trans hq (le_max_left _ _)
      · refine le_trans hdb (max_le (le_max_left _ _) ?_)
        have hu3 : uD ≠ 2 := by omega
        have hv3 : vD ≠ 2 := by omega
        have hD8 : 8 ≤ D := by omega
        simp only [hu3, hv3, hD8, ↓reduceIte]
        exact le_trans (min_le_left _ _) (le_max_right _ _)

private lemma k0nf_case2b_not1D {D w a₁ b₁ bstar s t x2 y2 x3p y3p ma mb uD vD : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hxs : x2 ≤ s) (hsw : s ≤ w) (hyt : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - w ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - w ≤ (max ma mb : ℤ) - w)
    (h30 : δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w)
    (h3a : 1 ≤ y3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (h3b : 1 ≤ x3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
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
          else if 8 ≤ D then min (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w)
          else (((x3p + y3p - 1 : ℕ) : ℤ) - w)))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  by_cases hD7 : D ≤ 7 ∨ min a₁ b₁ = 3
  · have hb1 : bstar ≤ 1 := hD7.elim hb7 hb3
    have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ w := by unfold gap2Q; omega
    have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
    have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
    refine gap2_a2ii_case2b_bstar1 hD hw hb1 hxs hsw hyt htw hx2q hy2q hbig hx3 hy3 hma hmb δ h1 h2 h30 h3a h3b ?_ ?_
    · intro h hh
      refine le_trans (hmid h hh) (max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ?_)))
      split_ifs with h5 h6
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h1' : min x3p (gap2Q w bstar 4) + y3p ≤ w :=
          le_trans (Nat.add_le_add (min_le_right _ _) hy3_q3) (by rw [Nat.add_comm]; exact hq34)
        have h2' : x3p + min y3p (gap2Q w bstar 4) ≤ w :=
          le_trans (Nat.add_le_add hx3_q3 (min_le_right _ _)) hq34
        exact le_trans (max_le (k0nf_nat_sub_one_le_neg_one h1' (by omega))
          (k0nf_nat_sub_one_le_neg_one h2' (by omega))) (le_max_left _ _)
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
    refine gap2_a2ii_case2b_large (by omega) hw hb hxs hsw hyt htw hx2q hy2q hbig hx3 hy3 hma hmb δ h1 h2 h30 h3a h3b hmid ?_
    rcases hD_bd with hq | ⟨_, hua, _, hvb, hsum, hdb⟩
    · exact le_trans hq (le_max_left _ _)
    · refine le_trans hdb (max_le (le_max_left _ _) ?_)
      have hu3 : uD ≠ 2 := by omega
      have hv3 : vD ≠ 2 := by omega
      have hD8 : 8 ≤ D := by omega
      simp only [hu3, hv3, hD8, ↓reduceIte]
      have hqD6 : gap2Q w bstar (D - 2) ≤ gap2Q w bstar 6 := gap2Q_anti w bstar (by omega)
      have hle : gap2Q w bstar 3 + gap2Q w bstar (D - 2) ≤ gap2Q w bstar 3 + gap2Q w bstar 6 :=
        Nat.add_le_add_left hqD6 _
      exact le_trans (min_le_min (k0nf_int_sub_mono hle) le_rfl) (le_max_right _ _)

private lemma k0nf_case0 {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D)
    {a b : List ℕ} {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {X : Finset (Fin N)}
    (f u v α0 β0 : ℕ → ℕ)
    (hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1)
    (hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hma_lt : starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card <
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hmb_lt : starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hsmall : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ w + 1)
    (hf1_bd : (f 1 : ℤ) - (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤ -1)
    (h_u1_bd : ∀ h, 2 ≤ h → countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h - 1 ≥ f h →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 (h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card : ℤ) - w))
    (h_v1_bd : ∀ h, 2 ≤ h → countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 - 1 ≥ f h →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (h - 1) 0 : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  refine gap2_peel_to_sum_le (by omega) H f α0 β0 hαβ0 (Finset.sum_nonpos (fun h hh => ?_))
  by_cases h1 : h = 1
  · subst h1; simp only [↓reduceIte]; exact le_trans hf1_bd (by decide)
  · simp only [h1, ↓reduceIte]
    have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
    have hhD : h ≤ D := (Finset.mem_Icc.mp hh).2
    have h_in_or_out : (1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧ f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨
        (f h ≤ w - 1) := by
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩); exact Or.inl ⟨t.1, t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · exact Or.inl ⟨t1.1, t1.2.2.1, t1.2.2.2.2.1, t1.2.2.2.2.2⟩
        · have : countGe a' (u h) ≤ a'.length := by rw [← hx1]; exact countGe_antitone_nat a' t2.1
          exact Or.inr (by omega)
        · have : countGe b' (v h) ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' t3.2.1
          exact Or.inr (by omega)
    rcases h_in_or_out with ⟨hu1, hv1, hsum, hfle⟩ | hfw
    · have ⟨hαe, hβe⟩ := hαβ_in h ⟨hu1, hv1⟩
      rw [hαe, hβe]
      by_cases hu_eq1 : u h = 1
      · rw [hu_eq1, show v h = h by omega] at hfle ⊢; simp only [Nat.sub_self]
        exact le_trans (h_u1_bd h hh2 hfle) (max_le (by omega) (by omega))
      · by_cases hv_eq1 : v h = 1
        · rw [hv_eq1, show u h = h by omega] at hfle ⊢; simp only [Nat.sub_self]
          exact le_trans (h_v1_bd h hh2 hfle) (max_le (by omega) (by omega))
        · have := countGe_antitone_nat a' (show 2 ≤ u h by omega)
          have := countGe_antitone_nat b' (show 2 ≤ v h by omega); omega
    · omega

private lemma k0nf_case1 {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (ha_not : K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hma3 : 3 * starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card ≤
      2 * w + 1 + ((a.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2))
    (hmb3 : 3 * starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card ≤
      2 * w + 1 + ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2))
    (hbig : w + 1 < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (hgt : gap2Q w bstar 2 < max (countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
      (countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2))
    (f u v α0 β0 : ℕ → ℕ)
    (hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1)
    (hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1)
    (hf1_bd : (f 1 : ℤ) - (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤ -1)
    (h2_bd : (f 2 : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (α0 2) (β0 2) : ℤ) - w ≤
      (max (starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card)
        (starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card) : ℤ) - w)
    (h_u1_bd : ∀ h, 2 ≤ h → countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h - 1 ≥ f h →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 (h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card : ℤ) - w))
    (h_v1_bd : ∀ h, 2 ≤ h → countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 - 1 ≥ f h →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (h - 1) 0 : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (hf3_lb : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set s := a'.length; set t := b'.length
  set x2 := countGe a' 2; set y2 := countGe b' 2
  set x3p := min (countGe a' 3) (gap2Q w bstar 3); set y3p := min (countGe b' 3) (gap2Q w bstar 3)
  set ma := starPackCap a' K_star.card; set mb := starPackCap b' K_star.card
  set m2 := min (min x2 y2) (gap2Q w bstar 2)
  have hw_eq : K_star.card / 2 = w := by omega
  have hx2s : x2 ≤ s := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hy2t : y2 ≤ t := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have hx2_pos : 1 ≤ x2 := by omega
  have hy2_pos : 1 ≤ y2 := by omega
  have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  have hm2_pos : 1 ≤ m2 := by dsimp only [m2]; omega
  have hm2_le : m2 ≤ gap2Q w bstar 2 := min_le_right _ _
  have hma_le : (ma : ℤ) - w ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) := by dsimp only [m2]; omega
  have hmb_le : (mb : ℤ) - w ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) := by dsimp only [m2]; omega
  have hmb_max : (max ma mb : ℤ) - w ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) := by
    have : (max ma mb : ℤ) - w = max ((ma : ℤ) - w) ((mb : ℤ) - w) := by omega
    rw [this]; exact max_le hma_le hmb_le
  have hq32 : gap2Q w bstar 3 ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by decide)
  have hx3p_le : x3p ≤ min x2 (gap2Q w bstar 3) := min_le_min (countGe_antitone_nat a' (by decide)) le_rfl
  have hy3p_le : y3p ≤ min y2 (gap2Q w bstar 3) := min_le_min (countGe_antitone_nat b' (by decide)) le_rfl
  have hm1_le : (-1 : ℤ) ≤ if m2 = 1 then (0 : ℤ) else -1 := by split_ifs <;> decide
  have hma_m1 : (ma : ℤ) - w ≤ if m2 = 1 then (0 : ℤ) else -1 := by
    split_ifs with hm
    · exact le_trans hma_le (by omega)
    · have : 3 * ma ≤ 2 * w + 1 + (w - 2) := by dsimp only [m2] at hm; omega
      omega
  have hmb_m1 : (mb : ℤ) - w ≤ if m2 = 1 then (0 : ℤ) else -1 := by
    split_ifs with hm
    · exact le_trans hmb_le (by omega)
    · have : 3 * mb ≤ 2 * w + 1 + (w - 2) := by dsimp only [m2] at hm; omega
      omega
  refine gap2_peel_to_sum_le (by omega) H f α0 β0 hαβ0 ?_
  refine gap2_a2ii_case1 hD hw hb hb7 hm2_pos hm2_le
    (fun h => if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α0 h) (β0 h) : ℤ))
    (by simp only [↓reduceIte]; exact hf1_bd)
    (by simp only [show ¬(2 = 1) by decide, ↓reduceIte]; exact le_trans h2_bd hmb_max) ?_ ?_
  · simp only [show ¬(3 = 1) by decide, ↓reduceIte]
    have ⟨hu3, _, hv3, _, hsum, hfle⟩ := h123 3 (by decide)
    have ⟨hαe, hβe⟩ := hαβ_in 3 ⟨hu3, hv3⟩
    rw [hαe, hβe]
    rcases (by omega : (u 3 = 1 ∧ v 3 = 3) ∨ (u 3 = 3 ∧ v 3 = 1) ∨ (u 3 = 2 ∧ v 3 = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
      have hfle' : f 3 ≤ countGe b' 3 + s - 1 := by rwa [Nat.add_comm] at hfle
      have hy3_pos : 1 ≤ countGe b' 3 := k0nf_pos_of_big hbig hf3_lb hfle' hs
      have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hy3_pos ha_not
      change countGe b' 3 + s ≤ ma + 1 + tauAB H 0 (3 - 1) at hu43
      have hle_ma := k0nf_sub_le_add (w := w) hfle' hu43
      exact le_trans (le_trans hle_ma hma_le) (le_max_left _ _)
    · rw [h1, h2] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
      have hx3_pos : 1 ≤ countGe a' 3 := k0nf_pos_of_big hbig hf3_lb hfle ht
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hx3_pos hb_not
      change countGe a' 3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
      have hle_mb := k0nf_sub_le_add (w := w) hfle hu43
      exact le_trans (le_trans hle_mb hmb_le) (le_max_left _ _)
    · rw [h1, h2] at hfle ⊢
      rcases lt_max_iff.mp hgt with hxgt | hygt
      · have hq := lemma43_q_obstruction ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := 2)
          hbstar (by decide) (by decide) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ y2; exact hy2_pos)
        dsimp only at hq; rw [hw_eq] at hq
        change x2 + y2 ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (2 - 1) at hq
        exact le_trans (k0nf_sub_le_add (w := w) hfle hq) (le_max_right _ _)
      · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := 2)
          hbstar (by decide) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ x2; exact hx2_pos)
        dsimp only at hq; rw [hw_eq] at hq
        change y2 + x2 ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (2 - 1) at hq
        exact le_trans (k0nf_sub_le_add (w := w) (by rw [Nat.add_comm] at hfle; exact hfle) hq) (le_max_right _ _)
  · intro h hh
    have hh4 := (Finset.mem_Icc.mp hh).1
    have hne1 : h ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    rcases h4D h hh with ⟨hu1, _, hv1, _, hsum, hfle⟩ | ⟨hu1, _, _, hfle⟩ | ⟨_, hv1, _, hfle⟩
    · have ⟨hαe, hβe⟩ := hαβ_in h ⟨hu1, hv1⟩
      rw [hαe, hβe]
      by_cases hu_eq1 : u h = 1
      · rw [hu_eq1, show v h = h by omega] at hfle ⊢; simp only [Nat.sub_self]
        exact le_trans (h_u1_bd h (by omega) hfle) (max_le (le_trans hm1_le (le_max_left _ _))
          (le_trans hma_m1 (le_max_left _ _)))
      · by_cases hv_eq1 : v h = 1
        · rw [hv_eq1, show u h = h by omega] at hfle ⊢; simp only [Nat.sub_self]
          exact le_trans (h_v1_bd h (by omega) hfle) (max_le (le_trans hm1_le (le_max_left _ _))
            (le_trans hmb_m1 (le_max_left _ _)))
        · have huv := k0nf_case1_uv2_bound hD hw hb hh4 (by omega) (by omega) hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht hx1 hy1 hgt
          dsimp only at huv
          exact le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) huv
    · have hle : countGe a' (u h) ≤ w := le_trans (by rw [← hx1]; exact countGe_antitone_nat a' hu1) hs
      exact le_trans (le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr (le_trans hfle (Nat.sub_le_sub_right hle 1))) _) w)
        (by have := k0nf_nat_sub_one_le_neg_one hle (by omega); omega)) (le_trans hm1_le (le_max_left _ _))
    · have hle : countGe b' (v h) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' hv1) ht
      exact le_trans (le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr (le_trans hfle (Nat.sub_le_sub_right hle 1))) _) w)
        (by have := k0nf_nat_sub_one_le_neg_one hle (by omega); omega)) (le_trans hm1_le (le_max_left _ _))

private lemma k0nf_case2_hD_inbox {D w bstar x2 y2 x3 y3 uD vD : ℕ}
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
       else if 8 ≤ D then min (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)
         (((x3p + y3p - 1 : ℕ) : ℤ) - w)
       else (((x3p + y3p - 1 : ℕ) : ℤ) - w)) := by
  intro x3p y3p
  refine le_trans hD_q2 (max_le (le_max_left _ _) ?_)
  split_ifs with hu hv h8
  · have hvD : vD = D - 1 := by omega
    have h1 : au ≤ x2 := hau2 hu
    have h2 : bv ≤ y3 := hbv3 (by omega)
    have h3 : gap2Q w bstar vD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    rw [hvD] at h3 ⊢
    have hle : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar (D - 1)) ≤
        x2 + min (gap2Q w bstar (D - 1)) y3p := by dsimp only [y3p]; omega
    exact le_trans (k0nf_int_sub_mono hle) (le_max_right _ _)
  · have huD : uD = D - 1 := by omega
    have h1 : bv ≤ y2 := hbv2 hv
    have h2 : au ≤ x3 := hau3 (by omega)
    have h3 : gap2Q w bstar uD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    rw [huD] at h3 ⊢
    have hle : min au (gap2Q w bstar (D - 1)) + min bv (gap2Q w bstar vD) ≤
        y2 + min (gap2Q w bstar (D - 1)) x3p := by dsimp only [x3p]; omega
    exact le_trans (k0nf_int_sub_mono hle) (le_max_right _ _)
  · have h1 : au ≤ x3 := hau3 (by omega)
    have h2 : bv ≤ y3 := hbv3 (by omega)
    have h3 : gap2Q w bstar uD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have h4 : gap2Q w bstar vD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have hle_xy : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ x3p + y3p := by
      dsimp only [x3p, y3p]; omega
    have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
    by_cases h3uv : uD = 3 ∨ vD = 3
    · have h5 : gap2Q w bstar uD + gap2Q w bstar vD ≤ gap2Q w bstar 3 + gap2Q w bstar (D - 2) := by
        rcases h3uv with hu3 | hv3
        · rw [hu3, show vD = D - 2 by omega]
        · rw [hv3, show uD = D - 2 by omega, Nat.add_comm]
      have hle_q : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤
          gap2Q w bstar 3 + gap2Q w bstar (D - 2) :=
        le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h5
      exact le_trans (le_min (k0nf_int_sub_mono hle_q) (k0nf_int_sub_mono hle_xy)) (le_max_right _ _)
    · by_cases hD8 : D = 8
      · have h45le : gap2Q w bstar 4 + gap2Q w bstar 5 ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by
          unfold gap2Q; omega
        have h5 : gap2Q w bstar uD + gap2Q w bstar vD ≤ gap2Q w bstar 3 + gap2Q w bstar (D - 2) := by
          rw [hD8]; rcases (by omega : (uD = 4 ∧ vD = 5) ∨ (uD = 5 ∧ vD = 4)) with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · rw [ha, hb']; exact h45le
          · rw [ha, hb', Nat.add_comm]; exact h45le
        have hle_q : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤
            gap2Q w bstar 3 + gap2Q w bstar (D - 2) :=
          le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h5
        exact le_trans (le_min (k0nf_int_sub_mono hle_q) (k0nf_int_sub_mono hle_xy)) (le_max_right _ _)
      · by_cases hD9 : D = 9
        · rcases (by omega : (uD = 5 ∧ vD = 5) ∨ (uD = 4 ∧ vD = 6) ∨ (uD = 6 ∧ vD = 4)) with
            ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · have h55le : gap2Q w bstar 5 + gap2Q w bstar 5 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
            have hle_sum : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ gap2Q w bstar 2 := by
              rw [ha, hb']; exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h55le
            exact le_trans (by omega) (le_max_left _ _)
          · have h46le : gap2Q w bstar 4 + gap2Q w bstar 6 ≤ gap2Q w bstar 3 + gap2Q w bstar 7 := by
              unfold gap2Q; omega
            have hle_q : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤
                gap2Q w bstar 3 + gap2Q w bstar (D - 2) := by
              rw [hD9, ha, hb']; exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h46le
            exact le_trans (le_min (k0nf_int_sub_mono hle_q) (k0nf_int_sub_mono hle_xy)) (le_max_right _ _)
          · have h46le : gap2Q w bstar 4 + gap2Q w bstar 6 ≤ gap2Q w bstar 3 + gap2Q w bstar 7 := by
              unfold gap2Q; omega
            have hle_q : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤
                gap2Q w bstar 3 + gap2Q w bstar (D - 2) := by
              rw [hD9, ha, hb']; rw [Nat.add_comm (min au _)]
              exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h46le
            exact le_trans (le_min (k0nf_int_sub_mono hle_q) (k0nf_int_sub_mono hle_xy)) (le_max_right _ _)
        · have hle_q2 : gap2Q w bstar uD + gap2Q w bstar vD ≤ gap2Q w bstar 2 := by
            by_cases h55 : 5 ≤ uD ∧ 5 ≤ vD
            · have h55le : gap2Q w bstar 5 + gap2Q w bstar 5 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
              exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h55.1) (gap2Q_anti w bstar h55.2)) h55le
            · have h47le : gap2Q w bstar 4 + gap2Q w bstar 7 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
              rcases (by omega : (4 ≤ uD ∧ 7 ≤ vD) ∨ (7 ≤ uD ∧ 4 ≤ vD)) with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
              · exact le_trans (Nat.add_le_add (gap2Q_anti w bstar ha) (gap2Q_anti w bstar hb')) h47le
              · rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (gap2Q_anti w bstar hb') (gap2Q_anti w bstar ha)) h47le
          have hle_sum : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ gap2Q w bstar 2 :=
            le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hle_q2
          exact le_trans (by omega) (le_max_left _ _)
  · have h1 : au ≤ x3 := hau3 (by omega)
    have h2 : bv ≤ y3 := hbv3 (by omega)
    have h3 : gap2Q w bstar uD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have h4 : gap2Q w bstar vD ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    have hle_xy : min au (gap2Q w bstar uD) + min bv (gap2Q w bstar vD) ≤ x3p + y3p := by
      dsimp only [x3p, y3p]; omega
    exact le_trans (k0nf_int_sub_mono hle_xy) (le_max_right _ _)

private lemma k0nf_case2 {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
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
    (ha_not : K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hx1 : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 = (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hy1 : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 =
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hma3 : 3 * starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card ≤
      2 * w + 1 + ((a.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2))
    (hmb3 : 3 * starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card ≤
      2 * w + 1 + ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2))
    (hbig : w + 1 < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (hx2q : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ gap2Q w bstar 2)
    (hy2q : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ gap2Q w bstar 2)
    (f u v α0 β0 : ℕ → ℕ)
    (hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1)
    (hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1)
    (hf1_bd : (f 1 : ℤ) - (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤
      (max (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
        (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length : ℤ) - 1 - w)
    (h2_bd : (f 2 : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (α0 2) (β0 2) : ℤ) - w ≤
      (max (starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card)
        (starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card) : ℤ) - w)
    (h_u1_bd : ∀ h, 2 ≤ h → countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 1 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h - 1 ≥ f h →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 (h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card : ℤ) - w))
    (h_v1_bd : ∀ h, 2 ≤ h → countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 1 - 1 ≥ f h →
      (f h : ℤ) - (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (h - 1) 0 : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (hf3_lb : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧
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
  set ma := starPackCap a' K_star.card; set mb := starPackCap b' K_star.card
  have hw_eq : K_star.card / 2 = w := by omega
  have hx2s : x2 ≤ s := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hy2t : y2 ≤ t := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have hx32 : x3 ≤ x2 := countGe_antitone_nat a' (by decide)
  have hy32 : y3 ≤ y2 := countGe_antitone_nat b' (by decide)
  have hx2_pos : 1 ≤ x2 := by omega
  have hy2_pos : 1 ≤ y2 := by omega
  let α : ℕ → ℕ := fun h => if h = 3 ∧ u 3 = 2 ∧ v 3 = 2 then (bestTau3 H).1 else α0 h
  let β : ℕ → ℕ := fun h => if h = 3 ∧ u 3 = 2 ∧ v 3 = 2 then (bestTau3 H).2 else β0 h
  have hαβ : ∀ h ∈ Finset.Icc 2 D, α h + β h = h - 1 := fun h hh => by
    dsimp only [α, β]; split_ifs with h3
    · rw [h3.1]; exact bestTau3_sum H
    · exact hαβ0 h hh
  refine gap2_peel_to_sum_le (by omega) H f α β hαβ ?_
  let δ : ℕ → ℤ := fun h => if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)
  change ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0
  have hδ1 : δ 1 - w ≤ (max s t : ℤ) - 1 - w := by dsimp only [δ]; simp only [↓reduceIte]; exact hf1_bd
  have hδ2 : δ 2 - w ≤ (max ma mb : ℤ) - w := by
    dsimp only [δ, α, β]; simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide, false_and, ↓reduceIte]
    exact h2_bd
  have hδ3 : (δ 3 - w ≤ (max ma mb : ℤ) - w) ∨
      (δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
       (1 ≤ y3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p + s - ma - 1 : ℕ) : ℤ) - w) ∧
       (1 ≤ x3p → δ 3 - w ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) := by
    have ⟨hu3, _, hv3, _, hsum, hfle⟩ := h123 3 (by decide)
    have ⟨hαe, hβe⟩ := hαβ_in 3 ⟨hu3, hv3⟩
    rcases (by omega : (u 3 = 1 ∧ v 3 = 3) ∨ (u 3 = 3 ∧ v 3 = 1) ∨ (u 3 = 2 ∧ v 3 = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; dsimp only [δ, α, β]
      simp only [show (3 : ℕ) ≠ 1 by decide, h1, h2, show ¬(1 = 2) by decide, false_and, and_false, ↓reduceIte]
      rw [hαe, hβe, h1, h2]; rw [h1, h2, hx1] at hfle; simp only [Nat.sub_self]
      have hy3_pos : 1 ≤ y3 := by omega
      have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hy3_pos ha_not
      change y3 + s ≤ ma + 1 + tauAB H 0 (3 - 1) at hu43; omega
    · left; dsimp only [δ, α, β]
      simp only [show (3 : ℕ) ≠ 1 by decide, h1, h2, show ¬(3 = 2) by decide, false_and, and_false, ↓reduceIte]
      rw [hαe, hβe, h1, h2]; rw [h1, h2, hy1] at hfle; simp only [Nat.sub_self]
      have hx3_pos : 1 ≤ x3 := by omega
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hx3_pos hb_not
      change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43; omega
    · right
      have hα3 : α 3 = (bestTau3 H).1 := by dsimp only [α]; simp [h1, h2]
      have hβ3 : β 3 = (bestTau3 H).2 := by dsimp only [β]; simp [h1, h2]
      have h02 := le_bestTau3_02 H; have h20 := le_bestTau3_20 H
      rw [h1, h2] at hfle
      dsimp only [δ]; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, hα3, hβ3]
      refine ⟨by omega, fun hy3p => ?_, fun hx3p => ?_⟩
      · have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide)
          (by change 1 ≤ y3; exact le_trans hy3p (min_le_left _ _)) ha_not
        change y3 + s ≤ ma + 1 + tauAB H 0 (3 - 1) at hu43
        simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43
        have : y3p ≤ y3 := min_le_left _ _; omega
      · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide)
          (by change 1 ≤ x3; exact le_trans hx3p (min_le_left _ _)) hb_not
        change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
        simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43
        have : x3p ≤ x3 := min_le_left _ _; omega
  have hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
             (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
           else -1))) := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp hh).1; have hhD : h ≤ D := le_trans (Finset.mem_Icc.mp hh).2 (Nat.sub_le D 1)
    have hne1 : h ≠ 1 := by omega
    have hne3 : h ≠ 3 := by omega
    dsimp only [δ, α, β]; simp only [hne1, hne3, false_and, ↓reduceIte]
    rcases h4D h (Finset.mem_Icc.mpr ⟨hh4, hhD⟩) with ⟨hu1, _, hv1, _, hsum, hfle⟩ | ⟨hu1, _, _, hfle⟩ | ⟨_, hv1, _, hfle⟩
    · have ⟨hαe, hβe⟩ := hαβ_in h ⟨hu1, hv1⟩
      rw [hαe, hβe]
      by_cases hu_eq1 : u h = 1
      · rw [hu_eq1, show v h = h by omega] at hfle ⊢; simp only [Nat.sub_self]
        exact le_trans (h_u1_bd h (by omega) hfle) (max_le (le_max_left _ _) (le_trans (by omega) (le_max_left _ _)))
      · by_cases hv_eq1 : v h = 1
        · rw [hv_eq1, show u h = h by omega] at hfle ⊢; simp only [Nat.sub_self]
          exact le_trans (h_v1_bd h (by omega) hfle) (max_le (le_max_left _ _) (le_trans (by omega) (le_max_left _ _)))
        · have hm := gap2_layer_mid_uv2_bound hD hw hb hh4 ⟨by omega, by omega⟩ hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
          dsimp only at hm
          rw [show min (countGe a' 2) (gap2Q w bstar 2) = x2 from min_eq_left hx2q,
            show min (countGe b' 2) (gap2Q w bstar 2) = y2 from min_eq_left hy2q] at hm
          exact le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) hm
    · have : countGe a' (u h) ≤ s := by rw [← hx1]; exact countGe_antitone_nat a' hu1
      exact le_trans (by omega) (le_max_left _ _)
    · have : countGe b' (v h) ≤ t := by rw [← hy1]; exact countGe_antitone_nat b' hv1
      exact le_trans (by omega) (le_max_left _ _)
  have hma3w : 3 * ma ≤ 2 * w + 1 + (w - x2) := le_trans hma3 (Nat.add_le_add_left (Nat.sub_le_sub_right hs x2) _)
  have hmb3w : 3 * mb ≤ 2 * w + 1 + (w - y2) := le_trans hmb3 (Nat.add_le_add_left (Nat.sub_le_sub_right ht y2) _)
  have hδ1m1 : δ 1 - w ≤ -1 := le_trans hδ1 (by have : max s t ≤ w := max_le hs ht; omega)
  have hnot1D : ∀ (hD_bd : δ D - w ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (2 ≤ u D ∧ u D ≤ a₁ ∧ 2 ≤ v D ∧ v D ≤ b₁ ∧ u D + v D = D + 1 ∧
       δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
         (if u D = 2 then (((x2 + min (gap2Q w bstar (D - 1)) y3p - 1 : ℕ) : ℤ) - w)
          else if v D = 2 then (((y2 + min (gap2Q w bstar (D - 1)) x3p - 1 : ℕ) : ℤ) - w)
          else if 8 ≤ D then min (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w)
          else (((x3p + y3p - 1 : ℕ) : ℤ) - w)))), ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := fun hD_bd => by
    rcases hδ3 with h3m | ⟨h30, h3a, h3b⟩
    · exact k0nf_case2a_not1D hD hw ha₁ hb₁ hab hb hb7 hb3 (le_trans hx2s hs) (le_trans hy2t ht) hx2q hy2q hbig
        (min_le_min hx32 le_rfl) (min_le_min hy32 le_rfl) hma3w hmb3w δ hδ1m1 hδ2 h3m hmid hD_bd
    · exact k0nf_case2b_not1D hD hw ha₁ hb₁ hab hb hb7 hb3 hx2s hs hy2t ht hx2q hy2q hbig
        (min_le_min hx32 le_rfl) (min_le_min hy32 le_rfl) hma3 hmb3 δ hδ1 hδ2 h30 h3a h3b hmid hD_bd
  have ⟨hne1, hne3, hw6, hbw⟩ := k0nf_D_aux hD hw hb
  rcases h4D D (Finset.mem_Icc.mpr ⟨le_trans (by decide) hD, le_rfl⟩) with ⟨hu1, hua, hv1, hvb, hsum, hfle⟩ | ⟨hu1, _, hv0, hfle⟩ | ⟨hu0, hv1, _, hfle⟩
  · have ⟨huD2, hvD2⟩ := k0nf_D_uv2 ha₁ hb₁ hab hua hvb hsum
    have ⟨hαe, hβe⟩ := hαβ_in D ⟨hu1, hv1⟩
    have hD_q2 := gap2_layer_uv_le_q2_bound hw6 hbw
      ha hb_val hArr hK hw_eq hKs₁ hbstar huD2 hvD2 hx2q hy2q
    dsimp only at hD_q2
    have hD_q2' : δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (((min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) - 1 : ℕ) : ℤ) - w) := by
      dsimp only [δ, α, β]; simp only [hne1, hne3, false_and, ↓reduceIte, hαe, hβe]
      exact le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) hD_q2
    exact hnot1D (Or.inr ⟨huD2, hua, hvD2, hvb, hsum,
      k0nf_case2_hD_inbox hD hw huD2 hvD2 hsum
        (fun h => by rw [h]) (fun h => countGe_antitone_nat a' h)
        (fun h => by rw [h]) (fun h => countGe_antitone_nat b' h) hD_q2'⟩)
  · by_cases hu2 : 2 ≤ u D
    · have hle : countGe a' (u D) ≤ x2 := countGe_antitone_nat a' hu2
      have hD_q2 : δ D - w ≤ (gap2Q w bstar 2 : ℤ) - 1 - w := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0nf_le_q2_m1 (le_trans hfle (Nat.sub_le_sub_right hle 1)) hx2q (le_trans hx2_pos hx2q)
      exact hnot1D (Or.inl hD_q2)
    · have huD1 : u D = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hu2)) hu1
      have hD_bd : δ D - w ≤ ((w - 2) / 3 : ℤ) - x2 := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0nf_le_1D_bd (hD_1D_Cb huD1 hv0 hx2_pos) hs hx2s (le_trans (by decide) hw6)
      exact k0nf_case2_D1D_wrap hD hw hb hb7 hx2s hs hy2t ht hx2q hy2q hbig
        (le_trans (min_le_left _ _) hx32) (min_le_right _ _)
        (le_trans (min_le_left _ _) hy32) (min_le_right _ _)
        hma3 hmb3 δ hδ1m1 hδ2 hδ3 hmid (Or.inl hD_bd)
  · by_cases hv2 : 2 ≤ v D
    · have hle : countGe b' (v D) ≤ y2 := countGe_antitone_nat b' hv2
      have hD_q2 : δ D - w ≤ (gap2Q w bstar 2 : ℤ) - 1 - w := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0nf_le_q2_m1 (le_trans hfle (Nat.sub_le_sub_right hle 1)) hy2q (le_trans hy2_pos hy2q)
      exact hnot1D (Or.inl hD_q2)
    · have hvD1 : v D = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hv2)) hv1
      have hD_bd : δ D - w ≤ ((w - 2) / 3 : ℤ) - y2 := by
        dsimp only [δ]; simp only [hne1, ↓reduceIte]
        exact k0nf_le_1D_bd (hD_1D_Ca hu0 hvD1 hy2_pos) ht hy2t (le_trans (by decide) hw6)
      exact k0nf_case2_D1D_wrap hD hw hb hb7 hx2s hs hy2t ht hx2q hy2q hbig
        (le_trans (min_le_left _ _) hx32) (min_le_right _ _)
        (le_trans (min_le_left _ _) hy32) (min_le_right _ _)
        hma3 hmb3 δ hδ1m1 hδ2 hδ3 hmid (Or.inr hD_bd)

/-- **Full `k = 0` Neither-Fits (`Sa' + s' > 2*w + 1 ∧ Sb' + t' > 2*w + 1`) Closure**:
handles in-box layers + arbitrary `C_a ∪ C_b` layers on `Icc 4 D` unconditionally for ALL `5 ≤ D`! -/
theorem gap2_k0_neither_fits_close {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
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
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_not : K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (f u v : ℕ → ℕ)
    (hf3_lb : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hD_1D_Cb : u D = 1 → v D = 0 → 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      f D ≤ ((a.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2) + (w - 2) / 3)
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard := by
  intro H
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  change a'.length ≤ w at hs
  change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hma3 : 3 * starPackCap a' K_star.card ≤ 2 * w + 1 + (a'.length - countGe a' 2) := by
    have := starPackCap_3_bound ha'_val K_star.card; omega
  have hmb3 : 3 * starPackCap b' K_star.card ≤ 2 * w + 1 + (b'.length - countGe b' 2) := by
    have := starPackCap_3_bound hb'_val K_star.card; omega
  have hma_lt := starPackCap_lt_of_not_fit ha'_val ha_not
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  have hf1_bd : (f 1 : ℤ) - (matchingNum H : ℤ) - (w : ℤ) ≤ (max a'.length b'.length : ℤ) - 1 - w := by
    have ⟨hu1, _, hv1, _, hsum, hfle⟩ := h123 1 (by decide)
    rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at hfle; omega
  have hf1_m1 : (f 1 : ℤ) - (matchingNum H : ℤ) - (w : ℤ) ≤ -1 := le_trans hf1_bd (by omega)
  have h_u1_bd : ∀ h, 2 ≤ h → countGe a' 1 + countGe b' h - 1 ≥ f h →
      (f h : ℤ) - (tauAB H 0 (h - 1) : ℤ) - (w : ℤ) ≤ max (-1 : ℤ) ((starPackCap a' K_star.card : ℤ) - w) := fun h hh hfle => by
    rw [hx1] at hfle
    by_cases hy0 : countGe b' h = 0
    · rw [hy0] at hfle; exact le_trans (by omega) (le_max_left _ _)
    · have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := h) hh
        (by change 1 ≤ countGe b' h; omega) ha_not
      change countGe b' h + a'.length ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) at hu43
      exact le_trans (by omega) (le_max_right _ _)
  have h_v1_bd : ∀ h, 2 ≤ h → countGe a' h + countGe b' 1 - 1 ≥ f h →
      (f h : ℤ) - (tauAB H (h - 1) 0 : ℤ) - (w : ℤ) ≤ max (-1 : ℤ) ((starPackCap b' K_star.card : ℤ) - w) := fun h hh hfle => by
    rw [hy1] at hfle
    by_cases hx0 : countGe a' h = 0
    · rw [hx0] at hfle; exact le_trans (by omega) (le_max_left _ _)
    · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh
        (by change 1 ≤ countGe a' h; omega) hb_not
      change countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 at hu43
      exact le_trans (by omega) (le_max_right _ _)
  let α0 : ℕ → ℕ := fun h => if 1 ≤ u h ∧ 1 ≤ v h then u h - 1 else 0
  let β0 : ℕ → ℕ := fun h => if 1 ≤ u h ∧ 1 ≤ v h then v h - 1 else h - 1
  have hαβ0 : ∀ h ∈ Finset.Icc 2 D, α0 h + β0 h = h - 1 := fun h hh => by
    have hh2 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    dsimp only [α0, β0]; split_ifs with huv
    · by_cases h3 : h ≤ 3
      · have := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩); omega
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3 <;> omega
    · omega
  have hαβ_in : ∀ h, 1 ≤ u h ∧ 1 ≤ v h → α0 h = u h - 1 ∧ β0 h = v h - 1 := fun h huv =>
    ⟨if_pos huv, if_pos huv⟩
  by_cases hsmall : countGe a' 2 + countGe b' 2 ≤ w + 1
  · exact k0nf_case0 hD f u v α0 β0 hαβ0 hαβ_in hs ht hx1 hy1 hma_lt hmb_lt hsmall
      hf1_m1 h_u1_bd h_v1_bd h123 h4D
  · push Not at hsmall
    have hx2s : countGe a' 2 ≤ a'.length := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
    have hy2t : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
    have hx2_pos : 1 ≤ countGe a' 2 := by omega
    have hy2_pos : 1 ≤ countGe b' 2 := by omega
    have h2_bd : (f 2 : ℤ) - (tauAB H (α0 2) (β0 2) : ℤ) - w ≤
        (max (starPackCap a' K_star.card) (starPackCap b' K_star.card) : ℤ) - w := by
      have ⟨hu2, _, hv2, _, hsum, hfle⟩ := h123 2 (by decide)
      have ⟨hαe, hβe⟩ := hαβ_in 2 ⟨hu2, hv2⟩
      rw [hαe, hβe]
      rcases (by omega : (u 2 = 1 ∧ v 2 = 2) ∨ (u 2 = 2 ∧ v 2 = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hfle ⊢; rw [hx1] at hfle; simp only [Nat.sub_self]
        have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hy2_pos ha_not
        change countGe b' 2 + a'.length ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (2 - 1) at hu43; omega
      · rw [h1, h2] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
        have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hx2_pos hb_not
        change countGe a' 2 + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (2 - 1) 0 at hu43; omega
    by_cases hgt : gap2Q w bstar 2 < max (countGe a' 2) (countGe b' 2)
    · exact k0nf_case1 hD hw hb hb7 ha hb_val hArr hK hK_odd hKs₁ hbstar hs ht ha_not hb_not
        hx1 hy1 hma3 hmb3 hsmall hgt f u v α0 β0 hαβ0 hαβ_in hf1_m1 h2_bd h_u1_bd h_v1_bd hf3_lb h123 h4D
    · push Not at hgt
      exact k0nf_case2 hD hw ha₁ hb₁ hab hb hb7 hb3 ha hb_val hArr hK hK_odd hKs₁ hbstar hs ht ha_not hb_not
        hx1 hy1 hma3 hmb3 hsmall (le_trans (le_max_left _ _) hgt) (le_trans (le_max_right _ _) hgt)
        f u v α0 β0 hαβ0 hαβ_in hf1_bd h2_bd h_u1_bd h_v1_bd hf3_lb h123 h4D hD_1D_Cb hD_1D_Ca

end Erdos561
