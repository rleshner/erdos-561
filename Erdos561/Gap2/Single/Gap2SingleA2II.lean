module

public import Erdos561.Gap2.Core.Gap2SymmGrid
public import Erdos561.Gap2.Core.Gap2CaseA2II

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Simultaneous Peel Reduction & Best `h = 3` Choice -/

/-- Pick the better of `(0, 2)` and `(2, 0)` for `tauAB H` at `h = 3`. -/
noncomputable def bestTau3 {N : ℕ} (H : SimpleGraph (Fin N)) : ℕ × ℕ :=
  if tauAB H 2 0 ≤ tauAB H 0 2 then (0, 2) else (2, 0)

lemma bestTau3_sum {N : ℕ} (H : SimpleGraph (Fin N)) :
    (bestTau3 H).1 + (bestTau3 H).2 = 2 := by
  unfold bestTau3; split_ifs <;> rfl

lemma le_bestTau3_02 {N : ℕ} (H : SimpleGraph (Fin N)) :
    tauAB H 0 2 ≤ tauAB H (bestTau3 H).1 (bestTau3 H).2 := by
  unfold bestTau3; split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

lemma le_bestTau3_20 {N : ℕ} (H : SimpleGraph (Fin N)) :
    tauAB H 2 0 ≤ tauAB H (bestTau3 H).1 (bestTau3 H).2 := by
  unfold bestTau3; split_ifs with h
  · exact h
  · exact le_rfl

/-- Connects `simultaneous_nu_tauAB_peel` to the `ℤ` layer-excess sum `∑_{h=1}^D (δ h - w) ≤ 0`. -/
theorem gap2_peel_to_sum_le {N D w : ℕ} (hD : 2 ≤ D) (H : SimpleGraph (Fin N))
    (f : ℕ → ℕ) (α β : ℕ → ℕ)
    (hαβ : ∀ h ∈ Finset.Icc 2 D, α h + β h = h - 1)
    (hsum : ∑ h ∈ Finset.Icc 1 D,
      ((if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ)
        else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) - (w : ℤ)) ≤ 0) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard := by
  have hpeel := simultaneous_nu_tauAB_peel H D α β hαβ
  have hI : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hcard : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  rw [hI, Finset.sum_insert (by simp)] at hsum
  simp only [↓reduceIte] at hsum
  have hrest : ∑ h ∈ Finset.Icc 2 D,
      (if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) =
      (∑ h ∈ Finset.Icc 2 D, (f h : ℤ)) - ∑ h ∈ Finset.Icc 2 D, (tauAB H (α h) (β h) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    have hne : h ≠ 1 := by have := (Finset.mem_Icc.mp hh).1; omega
    simp [hne]
  rw [hrest] at hsum
  have hf_sum : ∑ h ∈ Finset.Icc 1 D, (f h : ℤ) = (f 1 : ℤ) + ∑ h ∈ Finset.Icc 2 D, (f h : ℤ) := by
    rw [hI, Finset.sum_insert (by simp)]
  have hpeelZ : (matchingNum H : ℤ) + ∑ h ∈ Finset.Icc 2 D, (tauAB H (α h) (β h) : ℤ) ≤
      (H.edgeSet.ncard : ℤ) := by exact_mod_cast hpeel
  have hgoalZ : (∑ h ∈ Finset.Icc 1 D, (f h : ℤ)) ≤ (D : ℤ) * w + H.edgeSet.ncard := by linarith
  exact_mod_cast hgoalZ

/-! ### 2. Case A2-II: Neither Fits (`Sa + s > K*.card ∧ Sb + t > K*.card`, `D + 1 ≤ w`) -/

/-- Unified per-layer `q`-bound on `(u, v)` with `u + v = h + 1, 2 ≤ u, 2 ≤ v`:
gives `(x u + y v - 1) - tauAB H (u - 1) (v - 1) - w ≤ max (-1) (min (x u) q_u + min (y v) q_v - 1 - w)`. -/
lemma gap2_layer_uv_q_bound {N w bstar u v : ℕ} {G : SimpleGraph (Fin N)}
    (hw1 : 1 ≤ w)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u + countGe b' v - 1 : ℕ) : ℤ) - (tauAB H (u - 1) (v - 1) : ℤ) - (w : ℤ) ≤
      max (-1 : ℤ)
        (max (((min (countGe a' u) (gap2Q w bstar u) + min (countGe b' v) (gap2Q w bstar v) - 1 : ℕ) : ℤ) - w)
          (max ((gap2Q w bstar u : ℤ) - w) ((gap2Q w bstar v : ℤ) - w))) := by
  intro W₁ W₂ a' b' H
  have ha'_len : countGe a' u ≤ w := calc
    countGe a' u ≤ a'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a'.length => u ≤ a'[i]))
    _ ≤ w := hs
  have hb'_len : countGe b' v ≤ w := calc
    countGe b' v ≤ b'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => v ≤ b'[i]))
    _ ≤ w := ht
  by_cases hxu0 : countGe a' u = 0
  · refine le_trans ?_ (le_max_left _ _); rw [hxu0, zero_add]; omega
  · by_cases hyv0 : countGe b' v = 0
    · refine le_trans ?_ (le_max_left _ _); rw [hyv0, add_zero]; omega
    · by_cases hxgt : gap2Q w bstar u < countGe a' u
      · have hq := lemma43_q_obstruction ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
          hbstar hu (by omega) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ countGe b' v; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change countGe a' u + countGe b' v ≤ gap2Q w bstar u + 1 + tauAB H (u - 1) (v - 1) at hq
        exact le_trans (by omega : _ ≤ (gap2Q w bstar u : ℤ) - w)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · by_cases hygt : gap2Q w bstar v < countGe b' v
        · have hq := lemma43_q_obstruction_symm ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
            hbstar (by omega) hv (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u; omega)
          dsimp only at hq; rw [hw_eq] at hq
          change countGe b' v + countGe a' u ≤ gap2Q w bstar v + 1 + tauAB H (u - 1) (v - 1) at hq
          exact le_trans (by omega : _ ≤ (gap2Q w bstar v : ℤ) - w)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have hxle : min (countGe a' u) (gap2Q w bstar u) = countGe a' u := min_eq_left (by omega)
          have hyle : min (countGe b' v) (gap2Q w bstar v) = countGe b' v := min_eq_left (by omega)
          rw [hxle, hyle]
          exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Reusable `h ∈ Icc 4 (D - 1)` layer bound when `u h ≥ 2, v h ≥ 2` (used in BOTH Case A2-II & A2-III). -/
lemma gap2_layer_mid_uv2_bound {N D w bstar h u_h v_h : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hh4 : 4 ≤ h) (huv_ge2 : 2 ≤ u_h ∧ 2 ≤ v_h) (hsum : u_h + v_h = h + 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u_h + countGe b' v_h - 1 : ℕ) : ℤ) - (tauAB H (u_h - 1) (v_h - 1) : ℤ) - (w : ℤ) ≤
      max (-1 : ℤ)
        (max (((min (countGe a' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
          (max (((min (countGe b' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
               (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))) := by
  intro W₁ W₂ a' b' H
  have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar huv_ge2.1 huv_ge2.2 hs ht
  dsimp only at hq
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq5 := gap2Q_mul_le w bstar 5
  have hqu_lt : gap2Q w bstar u_h ≤ gap2Q w bstar 2 := gap2Q_anti w bstar huv_ge2.1
  have hqv_lt : gap2Q w bstar v_h ≤ gap2Q w bstar 2 := gap2Q_anti w bstar huv_ge2.2
  have hq2_lt_w : gap2Q w bstar 2 < w := by omega
  clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
  refine le_trans hq (max_le (le_max_left _ _) (max_le ?_ (max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_left _ _)))))
  clear hq
  by_cases hu2 : u_h = 2
  · have hv_eq : v_h = h - 1 := by omega
    have hyv3 : countGe b' v_h ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
    have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    rw [hu2, hv_eq]
    have hle : min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) ≤ min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) := by
      rw [hv_eq] at hyv3 hqv3; exact le_min (min_le_right _ _) (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3))
    have hstep : (((min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) - 1 : ℕ) : ℤ) - w) ≤
        (((min (countGe a' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w) :=
      Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_left hle _) 1)) w
    exact le_trans hstep (le_trans (le_max_left _ _) (le_max_right _ _))
  · by_cases hv2 : v_h = 2
    · have hu_eq : u_h = h - 1 := by omega
      have hxu3 : countGe a' u_h ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
      have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      rw [hv2, hu_eq]
      have hle : min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) ≤ min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) := by
        rw [hu_eq] at hxu3 hqu3; exact le_min (min_le_right _ _) (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3))
      have hstep : (((min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) + min (countGe b' 2) (gap2Q w bstar 2) - 1 : ℕ) : ℤ) - w) ≤
          (((min (countGe b' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w) := by
        rw [Nat.add_comm (min (countGe a' (h - 1)) _)]
        exact Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_left hle _) 1)) w
      exact le_trans hstep (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · have hxu3 : countGe a' u_h ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
      have hyv3 : countGe b' v_h ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
      have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      by_cases h5 : h = 5
      · subst h5; simp only [↓reduceIte]
        have h1 : min (countGe a' u_h) (gap2Q w bstar u_h) ≤ min (countGe a' 3) (gap2Q w bstar 3) := min_le_min hxu3 hqu3
        have h2 : min (countGe b' v_h) (gap2Q w bstar v_h) ≤ min (countGe b' 3) (gap2Q w bstar 3) := min_le_min hyv3 hqv3
        have hstep : (((min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) - 1 : ℕ) : ℤ) - w) ≤
            (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w) :=
          Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add h1 h2) 1)) w
        exact le_trans hstep (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · by_cases h6 : h = 6
        · subst h6; simp only [show ¬(6 = 5) by decide, ↓reduceIte]
          have hch : (u_h = 3 ∧ v_h = 4) ∨ (u_h = 4 ∧ v_h = 3) := by omega
          rcases hch with ⟨hu3, hv4⟩ | ⟨hu4, hv3⟩
          · rw [hu3, hv4]
            have h1 : min (countGe b' 4) (gap2Q w bstar 4) ≤ min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) := by
              rw [hv4] at hyv3 hqv3; exact le_min (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3)) (min_le_right _ _)
            have hstep : (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 4) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w) ≤
                (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w) :=
              Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_left h1 _) 1)) w
            exact le_trans hstep (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          · rw [hu4, hv3]
            have h1 : min (countGe a' 4) (gap2Q w bstar 4) ≤ min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) := by
              rw [hu4] at hxu3 hqu3; exact le_min (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3)) (min_le_right _ _)
            have hstep : (((min (countGe a' 4) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w) ≤
                (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w) :=
              Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_right h1 _) 1)) w
            exact le_trans hstep (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · have hq_sum : gap2Q w bstar u_h + gap2Q w bstar v_h ≤ w := by
            have h45 : (4 ≤ u_h ∧ 4 ≤ v_h) ∨ (u_h = 3 ∧ 5 ≤ v_h) ∨ (5 ≤ u_h ∧ v_h = 3) := by omega
            rcases h45 with ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, rfl⟩
            · have := gap2Q_anti w bstar h1; have := gap2Q_anti w bstar h2; omega
            · have := gap2Q_anti w bstar h2; omega
            · have := gap2Q_anti w bstar h1; omega
          have hsum_le : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤ w :=
            le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hq_sum
          exact le_trans (by omega) (le_max_left _ _)

/-- Sharper `(u, v)` bound when `x_2 ≤ q_2 ∧ y_2 ≤ q_2` (`2 ≤ u, 2 ≤ v`): replaces `max (-1)` with
`max (q_2 - 1 - w)` since `x_u ≤ q_2`, `y_v ≤ q_2`, and `u ≥ 3 ⇒ q_u ≤ q_2 - 1`! -/
lemma gap2_layer_uv_le_q2_bound {N w bstar u v : ℕ} {G : SimpleGraph (Fin N)}
    (hw6 : 6 ≤ w) (hb_lt : bstar < w)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hx2q : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ gap2Q w bstar 2)
    (hy2q : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ gap2Q w bstar 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u + countGe b' v - 1 : ℕ) : ℤ) - (tauAB H (u - 1) (v - 1) : ℤ) - (w : ℤ) ≤
      max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (((min (countGe a' u) (gap2Q w bstar u) + min (countGe b' v) (gap2Q w bstar v) - 1 : ℕ) : ℤ) - w) := by
  intro W₁ W₂ a' b' H
  have hxu2 : countGe a' u ≤ countGe a' 2 := countGe_antitone_nat a' hu
  have hyv2 : countGe b' v ≤ countGe b' 2 := countGe_antitone_nat b' hv
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq3_lt : gap2Q w bstar 3 + 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  by_cases hxu0 : countGe a' u = 0
  · refine le_trans ?_ (le_max_left _ _); rw [hxu0, zero_add]
    have : countGe b' v ≤ gap2Q w bstar 2 := le_trans hyv2 hy2q
    omega
  · by_cases hyv0 : countGe b' v = 0
    · refine le_trans ?_ (le_max_left _ _); rw [hyv0, add_zero]
      have : countGe a' u ≤ gap2Q w bstar 2 := le_trans hxu2 hx2q
      omega
    · by_cases hxgt : gap2Q w bstar u < countGe a' u
      · have hu3 : 3 ≤ u := by
          by_contra hlt; have hu2 : u = 2 := by omega
          subst hu2; change countGe a' 2 ≤ gap2Q w bstar 2 at hx2q; omega
        have hqu : gap2Q w bstar u ≤ gap2Q w bstar 3 := gap2Q_anti w bstar hu3
        have hq := lemma43_q_obstruction ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
          hbstar hu (by omega) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ countGe b' v; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change countGe a' u + countGe b' v ≤ gap2Q w bstar u + 1 + tauAB H (u - 1) (v - 1) at hq
        exact le_trans (by omega) (le_max_left _ _)
      · by_cases hygt : gap2Q w bstar v < countGe b' v
        · have hv3 : 3 ≤ v := by
            by_contra hlt; have hv2 : v = 2 := by omega
            subst hv2; change countGe b' 2 ≤ gap2Q w bstar 2 at hy2q; omega
          have hqv : gap2Q w bstar v ≤ gap2Q w bstar 3 := gap2Q_anti w bstar hv3
          have hq := lemma43_q_obstruction_symm ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
            hbstar (by omega) hv (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u; omega)
          dsimp only at hq; rw [hw_eq] at hq
          change countGe b' v + countGe a' u ≤ gap2Q w bstar v + 1 + tauAB H (u - 1) (v - 1) at hq
          exact le_trans (by omega) (le_max_left _ _)
        · have hxle : min (countGe a' u) (gap2Q w bstar u) = countGe a' u := min_eq_left (by omega)
          have hyle : min (countGe b' v) (gap2Q w bstar v) = countGe b' v := min_eq_left (by omega)
          rw [hxle, hyle]; exact le_trans (by omega) (le_max_right _ _)

end Erdos561
