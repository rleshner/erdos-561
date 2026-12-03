module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitMinK
public import Erdos561.Gap3.Core.Gap3CaseIK0

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- From `D * W ≤ 2 * e_const(Ks)` (`4 ≤ D`) and `Ks.length - Ks_min.length ≤ r`, we get
`D * W ≤ 2 * e_const(Ks_min) + D * r`, and hence `W + cb2 ≤ e_const(Ks_min) + r` whenever
`1 ≤ cb2` and `W₂ + r + cb2 ≤ W`. -/
lemma minK_W_add_cb2_le {N D W r W₂ cb2 : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks Ks_min : List (Finset (Fin N))} (hnd : Ks.Nodup) (hsub : Ks_min.Sublist Ks)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_le_min : W ≤ (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hr_ge : Ks.length - Ks_min.length ≤ r)
    (hcb2_W : W₂ + r + cb2 ≤ W) :
    let e_min := (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum
    D * W ≤ 2 * e_min + D * r ∧
    (1 ≤ cb2 → W + cb2 ≤ e_min + r) ∧
    W + (cb2 - 1) ≤ e_min + r := by
  intro e_min
  let ef : Finset (Fin N) → ℕ := fun K => (D - bdryDef G D K) / 2
  have hnd_min : Ks_min.Nodup := hnd.sublist hsub
  have hsub_tf : Ks_min.toFinset ⊆ Ks.toFinset := fun K hK =>
    List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hK))
  let Drop := Ks.toFinset \ Ks_min.toFinset
  have hDrop_card : Drop.card = Ks.length - Ks_min.length := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub_tf
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd_min] at h1
    dsimp only [Drop]; omega
  have hsum_split : (∑ K ∈ Drop, ef K) + e_min = (Ks.map ef).sum := by
    have h1 := Finset.sum_sdiff hsub_tf (f := ef)
    rw [List.sum_toFinset _ hnd, List.sum_toFinset _ hnd_min] at h1
    exact h1
  have hDrop_2e : 2 * ∑ K ∈ Drop, ef K ≤ D * Drop.card := by
    calc 2 * ∑ K ∈ Drop, ef K
        = ∑ K ∈ Drop, 2 * ef K := Finset.mul_sum ..
      _ ≤ ∑ _K ∈ Drop, D := Finset.sum_le_sum (fun K _ => by dsimp only [ef]; omega)
      _ = D * Drop.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hDr_le : D * Drop.card ≤ D * r := Nat.mul_le_mul_left D (by omega)
  have hDW : D * W ≤ 2 * e_min + D * r := by
    dsimp only [ef, e_min] at hsum_split hDrop_2e ⊢; omega
  refine ⟨hDW, ?_, ?_⟩
  · intro hcb1
    have hr_le_W : r ≤ W := by omega
    have h4 : 4 * (W - r) ≤ D * (W - r) := Nat.mul_le_mul_right _ hD
    have hDsub : D * (W - r) = D * W - D * r := Nat.mul_sub_left_distrib D W r
    have h2sub : 2 * (W - r) ≤ e_min := by omega
    omega
  · by_cases hcb1 : 1 ≤ cb2
    · have hr_le_W : r ≤ W := by omega
      have h4 : 4 * (W - r) ≤ D * (W - r) := Nat.mul_le_mul_right _ hD
      have hDsub : D * (W - r) = D * W - D * r := Nat.mul_sub_left_distrib D W r
      have h2sub : 2 * (W - r) ≤ e_min := by omega
      omega
    · have : cb2 - 1 = 0 := by omega
      omega

private lemma minK_case1_highdeg_Bne_arith {D k m s' t' cb2 Wtop w_star e_min r eH eHR Sa' : ℕ}
    (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hnot_full : ¬ (k = 1 ∧ m = D - 2))
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t')
    (hW_cb2 : Wtop + (cb2 - 1) ≤ e_min + r)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : 2 * (t' - 1) + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_min + r + eH := by
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left _ (by omega)
  by_cases hd2 : 2 ≤ D - k - m
  · have hd_sp : (D - k - m) * (t' - 1) = 2 * (t' - 1) + (D - k - m - 2) * (t' - 1) := by
      have heq : D - k - m = 2 + (D - k - m - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
      have heq : k = 1 + (k - 1) := by omega
      conv_lhs => rw [heq, Nat.add_mul, one_mul]
    have h2 : (D - k - m - 2) * (t' - 1) ≤ (D - k - m - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (D - k - m - 2) * w_star + (k - 1) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (D - k - m - 2) + (k - 1) = D := by omega
      calc _ = (2 + 1 + m + (D - k - m - 2) + (k - 1)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    linarith only [hd_sp, hk_sp, h1, h2, h3, hwD, hSa', hs', heH, hW_cb2]
  · have hk2 : 2 ≤ k := by omega
    have hd1 : D - k - m = 1 := by omega
    rw [hd1, one_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (cb2 - 1) + (k - 2) * (cb2 - 1) := by
      have heq : k = 1 + 1 + (k - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
    have h3 : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (k - 2) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (k - 2) = D := by omega
      calc _ = (2 + 1 + m + (k - 2)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    have hcb_le_t : cb2 - 1 ≤ t' - 1 := by omega
    linarith only [hk_sp, h1, h3, hwD, hSa', hs', heH, hcb_le_t, hW_cb2]

private lemma minK_case1_tau_lt_Bne_arith {D k m s' t' cb2 Wtop w_star e_min r eH tau Sa' : ℕ}
    (hD : 4 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (hs'_pos : 1 ≤ s') (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t')
    (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ e_min + r)
    (hW_le_min : Wtop ≤ e_min)
    (htau_eH : tau ≤ eH)
    (hiso : Sa' + s' + t' ≤ 2 * w_star + 2 + tau) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_min + r + eH := by
  have hd1 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hk1 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h1 : m * (s' - 1) + m ≤ m * w_star := by
    calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = m * s' := by rw [Nat.sub_add_cancel hs'_pos]
      _ ≤ m * w_star := Nat.mul_le_mul_left _ hs'
  have h2 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1) = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hwD : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  by_cases hcb : 1 ≤ cb2
  · have hcb_sub : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb
    have hWcb := hW_cb2_pos hcb
    linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hcb_sub, hWcb, hiso, htau_eH]
  · have hcb0 : cb2 - 1 = 0 := by omega
    rw [hcb0] at hk1 h3 ⊢
    have hD2 : 1 ≤ m + (D - k - m - 1) ∨ 2 ≤ k := by omega
    rcases hD2 with hge1 | hk2
    · linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hW_le_min, hiso, htau_eH, hge1]
    · have h3' : (k - 1) * 0 + 1 ≤ (k - 1) * w_star := by
        simp only [mul_zero, zero_add]; exact le_trans (by omega) (Nat.mul_le_mul_left (k - 1) (by omega : 1 ≤ w_star))
      linarith only [hd1, hk1, h1, h2, h3', hwD, ht_sub, hW_le_min, hiso, htau_eH]

private lemma minK_case1_lowdeg_k_ge2_arith {D m k s' t' cb2 Wtop w_star e_min r eH eHR k2 Sa' : ℕ}
    (hk : 2 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_k2 : cb2 ≤ k2)
    (hW_cb2 : Wtop + (cb2 - 1) ≤ e_min + r)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : (t' - 1) + k2 + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_min + r + eH := by
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left m (by omega)
  have h2 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h3 : (D - k - m - 1) * (t' - 1) ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have h4 : k * (cb2 - 1) ≤ (k - 2) * w_star + (cb2 - 1) + cb2 := by
    have hka : k * (cb2 - 1) = (k - 2) * (cb2 - 1) + 2 * (cb2 - 1) := by
      have heq : k = (k - 2) + 2 := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hkb : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsum_w : 2 * w_star + w_star + m * w_star + (D - k - m - 1) * w_star + (k - 2) * w_star = D * w_star := by
    have heq : 2 + 1 + m + (D - k - m - 1) + (k - 2) = D := by omega
    calc 2 * w_star + w_star + m * w_star + (D - k - m - 1) * w_star + (k - 2) * w_star
        = (2 + 1 + m + (D - k - m - 1) + (k - 2)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  linarith only [h1, h2, h3, h4, hsum_w, hs', hcb2_k2, hW_cb2, hSa', heH]

private lemma minK_case1_lowdeg_C_global_arith {D k m W₁ W₂ r w_star s t s' t' cb2 cb2_top Wtop e_min eH eHR k2 Ks1c bKs2 bVR Sa : ℕ}
    (hD : 4 ≤ D) (hk_le : k ≤ 1) (hm : 1 ≤ m) (hkm : k + m ≤ D - 2)
    (hs_eq : s = W₁ + s') (ht_eq : t = W₂ + r + t')
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hW_le_min : Wtop ≤ e_min)
    (hDW : D * Wtop ≤ 2 * e_min + D * r)
    (hD4_emin : D = 4 → e_min ≤ W₁ + W₂ + 2)
    (hcb2_top : cb2_top ≤ W₂ + r + cb2)
    (hcb2_W : cb2_top ≤ Wtop)
    (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ e_min + r)
    (hC_st : t + 2 ≤ s)
    (hKs1_W1 : 2 * Ks1c ≤ W₁)
    (hbKs2_2W2 : bKs2 ≤ 2 * W₂) (hbKs2_small : D ≤ 5 → bKs2 ≤ W₂)
    (hSa : Sa + s + bVR ≤ 2 * W₁ + 2 * w_star + Ks1c + 1 + 2 * eHR)
    (heH : (t' - 1) + k2 + eHR ≤ eH)
    (hmatch : eHR ≤ bVR + k2 + r + bKs2) :
    Sa + (k + m) * s + (D - k - m) * t + k * cb2_top + Wtop - D ≤
      D * (W₁ + W₂ + r + w_star) + e_min + eH := by
  apply Nat.sub_le_iff_le_add.mpr
  have h1 : (k + m) * s = s + (k + m - 1) * s := by
    have heq : k + m = 1 + (k + m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h2 : (k + m - 1) * s ≤ (k + m - 1) * W₁ + (k + m - 1) * w_star := by
    calc (k + m - 1) * s = (k + m - 1) * (W₁ + s') := by rw [hs_eq]
      _ = (k + m - 1) * W₁ + (k + m - 1) * s' := Nat.mul_add ..
      _ ≤ (k + m - 1) * W₁ + (k + m - 1) * w_star := Nat.add_le_add_left (Nat.mul_le_mul_left _ hs') _
  have h3 : (D - k - m) * t = (D - k - m) * (W₂ + r) + (D - k - m) * t' := by
    rw [ht_eq, Nat.mul_add]
  have h4 : (D - k - m) * t' = t' + (D - k - m - 1) * t' := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hD_exp : D * (W₁ + W₂ + r + w_star) = D * W₁ + D * W₂ + D * r + D * w_star := by ring
  have hW1_split : 2 * W₁ + (k + m - 1) * W₁ + (D - k - m - 1) * W₁ = D * W₁ := by
    have heq : 2 + (k + m - 1) + (D - k - m - 1) = D := by omega
    calc 2 * W₁ + (k + m - 1) * W₁ + (D - k - m - 1) * W₁
        = (2 + (k + m - 1) + (D - k - m - 1)) * W₁ := by ring
      _ = D * W₁ := by rw [heq]
  have hW2r_split : (D - k - m) * (W₂ + r) + (k + m) * W₂ + (k + m) * r = D * W₂ + D * r := by
    have heq : (D - k - m) + (k + m) = D := by omega
    calc (D - k - m) * (W₂ + r) + (k + m) * W₂ + (k + m) * r
        = ((D - k - m) + (k + m)) * W₂ + ((D - k - m) + (k + m)) * r := by ring
      _ = D * W₂ + D * r := by rw [heq]
  have hw_split : 2 * w_star + (k + m - 1) * w_star + (D - k - m - 1) * w_star = D * w_star := by
    have heq : 2 + (k + m - 1) + (D - k - m - 1) = D := by omega
    calc 2 * w_star + (k + m - 1) * w_star + (D - k - m - 1) * w_star
        = (2 + (k + m - 1) + (D - k - m - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have heH' : t' + k2 + eHR ≤ eH + 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
  · simp only [zero_add, Nat.sub_zero, zero_mul, add_zero] at h1 h2 h3 h4 hW1_split hW2r_split hw_split ⊢
    have hr_le : r ≤ m * r := Nat.le_mul_of_pos_left r hm
    by_cases htrans : m = 1 ∧ 6 ≤ D ∧ W₁ < W₂
    · rcases htrans with ⟨rfl, hD6, hW12⟩
      have ht'_sh : t' + W₂ + 2 ≤ w_star + W₁ := by omega
      have ht'_mul : (D - 1 - 1) * t' + W₂ + 2 ≤ (D - 1 - 1) * w_star + W₁ := by
        have hsp : (D - 1 - 1) * t' = t' + (D - 3) * t' := by
          have heq : D - 1 - 1 = 1 + (D - 3) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have hrest : (D - 3) * t' ≤ (D - 3) * w_star := Nat.mul_le_mul_left _ ht'
        have hwsp : w_star + (D - 3) * w_star = (D - 1 - 1) * w_star := by
          have heq : 1 + (D - 3) = D - 1 - 1 := by omega
          calc w_star + (D - 3) * w_star = (1 + (D - 3)) * w_star := by ring
            _ = (D - 1 - 1) * w_star := by rw [heq]
        omega
      have hW1_d : 2 * W₁ ≤ (D - 1 - 1) * W₁ := Nat.mul_le_mul_right W₁ (by omega)
      linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
        hSa, hmatch, hW_le_min, hKs1_W1, hbKs2_2W2, hr_le, ht'_mul, hW1_d, hD6]
    · have ht'_mul : (D - m - 1) * t' ≤ (D - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
      have hW1_d : Ks1c + bKs2 ≤ (D - m - 1) * W₁ + m * W₂ := by
        by_cases hm2 : 2 ≤ m
        · have hW2_m : 2 * W₂ ≤ m * W₂ := Nat.mul_le_mul_right W₂ hm2
          have hW1_1 : W₁ ≤ (D - m - 1) * W₁ := Nat.le_mul_of_pos_left W₁ (by omega)
          omega
        · have hm1 : m = 1 := by omega
          subst hm1
          by_cases hD5 : D ≤ 5
          · have hb1 := hbKs2_small hD5
            have hW1_1 : W₁ ≤ (D - 1 - 1) * W₁ := Nat.le_mul_of_pos_left W₁ (by omega)
            omega
          · have hW2_le_W1 : W₂ ≤ W₁ := by omega
            have hW1_2 : 2 * W₁ ≤ (D - 1 - 1) * W₁ := Nat.mul_le_mul_right W₁ (by omega)
            omega
      linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
        hSa, hmatch, hW_le_min, hr_le, ht'_mul, hW1_d, hD]
  · simp only [one_mul] at h1 h2 h3 h4 hW1_split hW2r_split hw_split ⊢
    have hW_cb : cb2 + Wtop ≤ e_min + r := by
      by_cases hcb1 : 1 ≤ cb2
      · have := hW_cb2_pos hcb1; omega
      ·
        omega
    by_cases hm2 : 2 ≤ m
    · have ht'_mul : (D - 1 - m - 1) * t' ≤ (D - 1 - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
      have hW2_m : 3 * W₂ ≤ (1 + m) * W₂ := Nat.mul_le_mul_right W₂ (by omega)
      have hW1_1 : W₁ ≤ (D - 1 - m - 1) * W₁ := Nat.le_mul_of_pos_left W₁ (by omega)
      have hr_3 : 3 * r ≤ (1 + m) * r := Nat.mul_le_mul_right r (by omega)
      linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
        hSa, hmatch, hcb2_top, hW_cb, hKs1_W1, hbKs2_2W2, ht'_mul, hW2_m, hW1_1, hr_3, hD]
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hD5 : 5 ≤ D
      · have hW2r_trans : W₂ + r + t' + 2 ≤ W₁ + w_star := by omega
        have ht'_mul : (D - 1 - 1 - 1) * t' + W₂ + r + 2 ≤ (D - 1 - 1 - 1) * w_star + W₁ := by
          have hsp : (D - 1 - 1 - 1) * t' = t' + (D - 4) * t' := by
            have heq : D - 1 - 1 - 1 = 1 + (D - 4) := by omega
            conv_lhs => rw [heq, Nat.add_mul, one_mul]
          have hrest : (D - 4) * t' ≤ (D - 4) * w_star := Nat.mul_le_mul_left _ ht'
          have hwsp : w_star + (D - 4) * w_star = (D - 1 - 1 - 1) * w_star := by
            have heq : 1 + (D - 4) = D - 1 - 1 - 1 := by omega
            calc w_star + (D - 4) * w_star = (1 + (D - 4)) * w_star := by ring
              _ = (D - 1 - 1 - 1) * w_star := by rw [heq]
          omega
        have hW1_2 : 2 * W₁ ≤ (D - 1 - 1 - 1) * W₁ := Nat.mul_le_mul_right W₁ (by omega)
        linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
          hSa, hmatch, hcb2_top, hW_cb, hKs1_W1, hbKs2_2W2, ht'_mul, hW1_2, hD5]
      · have hD4 : D = 4 := by omega
        subst hD4
        have hemin4 := hD4_emin rfl
        have hb4 := hbKs2_small (by omega)
        have hkey : Ks1c + 2 * Wtop ≤ W₁ + W₂ + r + e_min + 1 := by omega
        simp only [Nat.reduceSub, one_mul] at h1 h2 h3 h4 hW1_split hW2r_split hw_split ⊢
        linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
          hSa, hmatch, hcb2_W, hkey, hb4, ht']

private lemma minK_case1_lowdeg_k2_lt_cb2_arith {D m k s' t' cb2 Wtop w_star e_min eH k2 Sa' : ℕ}
    (hD : 4 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (hs'_pos : 1 ≤ s') (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_pos : 1 ≤ cb2) (hW_ec : Wtop ≤ e_min)
    (hiso : Sa' + s' + cb2 ≤ 2 * w_star + 2 + k2) (heH : k2 + t' ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_min + eH := by
  have hm_add : m * (s' - 1) + m ≤ m * w_star := by
    calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = m * s' := by rw [Nat.sub_add_cancel hs'_pos]
      _ ≤ m * w_star := Nat.mul_le_mul_left m hs'
  have h2 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h3 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1)
        = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h4 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h5 : (k - 1) * (cb2 - 1) + (k - 1) ≤ (k - 1) * w_star := by
    calc (k - 1) * (cb2 - 1) + (k - 1)
        = (k - 1) * ((cb2 - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (k - 1) * cb2 := by rw [Nat.sub_add_cancel hcb2_pos]
      _ ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hsum_w : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have hsub_t' : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  have hsub_cb : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb2_pos
  have hD_ge : 1 ≤ m + (D - k - m - 1) + (k - 1) := by omega
  linarith

private lemma minK_case1_full_BC_close {D W₁ W₂ r w_star s t s' t' cb2 Wtop e_min eH eG : ℕ}
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ} (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hD : 4 ≤ D) (hs_eq : s = a_top.length) (ht_eq : t = b_top.length)
    (hs'_eq : s' = s - W₁) (ht'_eq : t' = t - (W₂ + r))
    (hW1_lt : W₁ < s) (hW2r_lt : W₂ + r < t)
    (hs'_le : s' ≤ w_star) (hcb2_eq : cb2 = countGe (b_top.drop (W₂ + r)) 2)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + Wtop)
    (hW1_eq : layerW F 1 = s + t - 1)
    {B C : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 2 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C) (hB1 : B.card = 1) (hCm : C.card = D - 2)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hWh_C : ∀ h ∈ C, layerW F h ≤ s - 1)
    (hW_le_min : Wtop ≤ e_min) (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ e_min + r)
    (heH_ge : t' - 1 ≤ eH)
    (hG_lb : D * (W₁ + W₂ + r) + D * w_star + e_min + eH ≤ eG) :
    targetLFam F ≤ eG := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hCeq : C = Finset.Icc 3 D := Finset.eq_of_subset_of_card_le hC_sub (by rw [Nat.card_Icc]; omega)
  have h2B : 2 ∈ B := by
    obtain ⟨b0, hb0⟩ := hBne
    have hnotC : b0 ∉ C := Finset.disjoint_left.mp hBC_disj hb0
    have hb0_I := Finset.mem_Icc.mp (hB_sub hb0)
    have heq : b0 = 2 := by
      by_contra hne; exact hnotC (by rw [hCeq]; exact Finset.mem_Icc.mpr ⟨by omega, hb0_I.2⟩)
    exact heq ▸ hb0
  have hsp : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
  have hsum_full : ∑ h ∈ Finset.Icc 1 D, layerW F h + D ≤ D * s + t + countGe b_top 2 := by
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hW2_b := hWh_B 2 h2B
    simp only [Nat.reduceSub] at hW2_b; rw [ns_countGe_one_eq_length ha_v, ← hs_eq] at hW2_b
    have hsumC : ∑ h ∈ Finset.Icc 3 D, layerW F h ≤ (D - 2) * (s - 1) := by
      calc ∑ h ∈ Finset.Icc 3 D, layerW F h ≤ ∑ _h ∈ Finset.Icc 3 D, (s - 1) :=
            Finset.sum_le_sum (fun h hh => hWh_C h (hCeq ▸ hh))
        _ = (D - 2) * (s - 1) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have hmul_s : D * s = s + s + (D - 2) * s := by
      have heq : D = 1 + 1 + (D - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
    have hsub_s : (D - 2) * (s - 1) + (D - 2) = (D - 2) * s := by
      calc (D - 2) * (s - 1) + (D - 2) = (D - 2) * ((s - 1) + 1) := by rw [Nat.mul_add, mul_one]
        _ = (D - 2) * s := by rw [Nat.sub_add_cancel (by omega)]
    have hW1_sub : layerW F 1 + 1 = s + t := by omega
    have hW2_sub : layerW F 2 + 1 ≤ s + countGe b_top 2 := by omega
    have hD2 : (D - 2) + 2 = D := by omega
    linarith only [hW1_sub, hW2_sub, hsumC, hmul_s, hsub_s, hD2]
  have hcb2_dr := countGe_le_add_drop hb_v.2.2 (W₂ + r) 2
  have hmul_D : D * s ≤ D * W₁ + D * w_star := by
    calc D * s = D * (W₁ + s') := by congr 1; omega
      _ = D * W₁ + D * s' := Nat.mul_add ..
      _ ≤ D * W₁ + D * w_star := Nat.add_le_add_left (Nat.mul_le_mul_left D hs'_le) _
  have hmul_W2r : 2 * W₂ + 3 * r ≤ D * (W₂ + r) := by
    have h1 : 4 * (W₂ + r) ≤ D * (W₂ + r) := Nat.mul_le_mul_right _ hD
    omega
  have hDΔ : D * (W₁ + W₂ + r) = D * W₁ + D * (W₂ + r) := by
    have heq : W₁ + W₂ + r = W₁ + (W₂ + r) := by omega
    rw [heq, Nat.mul_add]
  have hsub_t' : (t' - 1) + 1 = t' := Nat.sub_add_cancel (by omega)
  have ht_sp : t = W₂ + r + t' := by omega
  have hW_cb : Wtop + cb2 ≤ e_min + r := by
    by_cases hcb1 : 1 ≤ cb2
    · exact hW_cb2_pos hcb1
    ·
      omega
  omega

set_option maxHeartbeats 800000 in
/-- **Gap 3 Leaf 3 `1 ∈ T(Ks_min, X_min)` Closure (`gap3_leaf3_minK_case1_close`)**:
Closes `1 ∈ T(Ks_min, X_min)` on the minimum-weight admissible sublist `(Ks_min, X_min)` for all
`4 ≤ D`, `1 ≤ W`, and `C_hit ≠ ∅`. -/
theorem gap3_leaf3_minK_case1_close
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (Ks_min : List (Finset (Fin N))) (X_min : Finset (Fin N))
    (hsub_min : Ks_min.Sublist Ks) (hnd_min : Ks_min.Nodup) (hdisj_min : Ks_min.Pairwise Disjoint)
    (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (hnuK_min : ∀ K ∈ Ks_min, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hW_le_min : layerW (shiftFam n m d S 0) (D + 1) ≤
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hr_ge : Ks.length - Ks_min.length ≤ X_min.card)
    (he_del_min : G.edgeSet.ncard = D * (Ks_min.map (fun K => (K.card - 1) / 2)).sum +
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks_min).edgeSet.ncard)
    (he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).edgeSet.ncard ≤
      (delIntEdgesList G Ks_min).edgeSet.ncard)
    (h1_in_T : ∀ y ∈ achievableSet Ks_min X_min, y < a_top.length →
      ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) - y < b_top.length → False) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks_min.map (fun K => (K.card - 1) / 2)).sum
  set e_min := (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X_min.card
  set H := deleteVertsEdges (delIntEdgesList G Ks_min) X_min
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb0 : D * Δ + e_min + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have : D * Δ = D * w_tot + D * X_min.card := Nat.mul_add ..; omega
  -- Trivial escape: `layerW F 1 ≤ Δ`:
  by_cases htriv : layerW F 1 ≤ Δ
  · have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ := by
      calc ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ ∑ _h ∈ Finset.Icc 1 D, Δ :=
            Finset.sum_le_sum (fun h hh => le_trans (layerW_antitone_h F (Finset.mem_Icc.mp hh).1) htriv)
        _ = D * Δ := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    omega
  -- Exact gap partition `(K_star, Ks₁)` on `(Ks_min, X_min)`:
  obtain ⟨hW1_eq, hW2_eq, hWh_ge3, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hw_eq : (Ks_min.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_min K hK); omega)
  have hDelta_ach : Δ ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks_min.toFinset, Finset.Subset.rfl, X_min.card, le_rfl, by rw [List.sum_toFinset _ hnd_min, hw_eq]⟩
  have hs_le_Delta : a_top.length ≤ Δ := by
    by_contra hlt; push Not at hlt
    exact h1_in_T Δ hDelta_ach hlt (by have := isValidSeq_length_pos hb_v; omega)
  have hnot_ach : a_top.length - 1 ∉ achievableSet Ks_min X_min := fun hach =>
    h1_in_T (a_top.length - 1) hach (by have := isValidSeq_length_pos ha_v; omega) (by omega)
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hW1_lt, hW1K_ge⟩ :=
    exists_gap_partition_of_not_achievable Ks_min hnd_min X_min (t_val := a_top.length - 1)
      (by have := isValidSeq_length_pos ha_v; omega) hnot_ach
  set Ks₂ := (Ks_min.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set Δ' := W₁ + W₂ + X_min.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X_min.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X_min.card)
  set cb2 := countGe b' 2
  have hDelta_split : Δ = Δ' + w_star := by
    have hsum_all : ∑ K ∈ Ks_min.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd_min, hw_eq]
    have herase : w_star + ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks_min.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hG_lb : D * Δ' + D * w_star + e_min + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have : D * Δ = D * Δ' + D * w_star := by rw [hDelta_split, Nat.mul_add]
    omega
  have hW1_lt_s : W₁ < s := by omega
  have hW1_ach : W₁ ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), 0, Nat.zero_le _, by simp [W₁]⟩
  have ht_le_rem : t ≤ Δ - W₁ := by
    by_contra hlt; push Not at hlt; exact h1_in_T W₁ hW1_ach hW1_lt_s hlt
  have hs'_pos : 1 ≤ s' := by omega
  have hs'_le : s' ≤ w_star := by omega
  have hW2r_lt_t : W₂ + X_min.card < t := by omega
  have ht'_pos : 1 ≤ t' := by omega
  have ht'_le : t' ≤ w_star := by omega
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have hK_card : K_star.card = 2 * w_star + 1 := by rcases (hcomp_min K_star hK_mem).hodd with ⟨w, hw⟩; omega
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm))
  have hcb2_eq_sub : cb2 = countGe b_top 2 - (W₂ + X_min.card) := ns_countGe_drop_antitone hb_v.2.2 (W₂ + X_min.card) 2
  have hcb2_le_t' : cb2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb2_W_sum : W₂ + X_min.card + cb2 ≤ layerW F (D + 1) ∨ cb2 = 0 := by
    by_cases h0 : cb2 = 0
    · exact Or.inr h0
    · exact Or.inl (by omega)
  have hW_cb2_pos : 1 ≤ cb2 → layerW F (D + 1) + cb2 ≤ e_min + X_min.card := fun h1 => by
    rcases hcb2_W_sum with hle | h0
    · exact (minK_W_add_cb2_le hD hnd hsub_min hWtop_2e hW_le_min hr_ge hle).2.1 h1
    · omega
  have hW_cb2 : layerW F (D + 1) + (cb2 - 1) ≤ e_min + X_min.card := by
    by_cases h1 : 1 ≤ cb2
    · have := hW_cb2_pos h1; omega
    · have : cb2 - 1 = 0 := by omega
      omega
  -- Exact `(B, C)` partition on `Icc 2 D` with `C.Nonempty` from `hChit`:
  let isB : ℕ → Prop := fun h =>
    countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 ∧
    (h = 2 ∨ s - 1 ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
  let isC : ℕ → Prop := fun h =>
    countGe a_top h + t - 1 < s - 1 ∧ countGe a_top (h - 1) + countGe b_top 2 - 1 < s - 1
  set B := (Finset.Icc 2 D).filter isB
  set C := (Finset.Icc 3 D).filter isC
  have hB_sub : B ⊆ Finset.Icc 2 D := Finset.filter_subset ..
  have hC_sub : C ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr (fun h hB hC => by
    have hb := (Finset.mem_filter.mp hB).2; have hc := (Finset.mem_filter.mp hC).2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hC).1).1
    rcases hb.2 with rfl | hle <;> omega)
  have hCne : C.Nonempty := by
    rcases hChit with ⟨h, hhI, hhlt⟩
    have hle := hWh_ge3 h hhI; change layerW F h ≤ _ at hle
    exact ⟨h, Finset.mem_filter.mpr ⟨hhI, by omega, by omega⟩⟩
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_le : C.card ≤ D - 2 := by have := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at this; omega
  have hBC_le : B.card + C.card ≤ D - 1 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub (fun h hh => by
      have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩))
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ C), layerW F h ≤ countGe a_top h + t - 1 := by
    intro h hh; rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotBC⟩
    have hnotB : ¬ isB h := fun hB => hnotBC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hB⟩))
    by_cases h2 : h = 2
    · subst h2; change layerW F 2 = _ at hW2_eq; rw [hW2_eq]
      simp only [isB, Nat.reduceSub, true_or, and_true, not_lt, ns_countGe_one_eq_length ha_v] at hnotB
      exact max_le le_rfl hnotB
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hnotC : ¬ isC h := fun hC => hnotBC (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI3, hC⟩))
      have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
      dsimp only [isB, isC] at hnotB hnotC
      have h1 : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ countGe a_top h + t - 1 := by
        by_contra hlt; push Not at hlt
        exact hnotC ⟨by omega, by by_contra hge; exact hnotB ⟨hlt, Or.inr (by omega)⟩⟩
      have h2' : s - 1 ≤ countGe a_top h + t - 1 := by
        by_contra hlt; push Not at hlt; exact hnotC ⟨hlt, by omega⟩
      exact le_trans hle (max_le (max_le le_rfl h1) h2')
  have hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := by
    intro h hB; rcases Finset.mem_filter.mp hB with ⟨hI, h1, h2⟩
    by_cases heq2 : h = 2
    · subst heq2; change layerW F 2 = _ at hW2_eq; rw [hW2_eq]
      simp only [Nat.reduceSub, ns_countGe_one_eq_length ha_v] at h1 ⊢
      exact max_le (le_of_lt h1) le_rfl
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
      exact le_trans hle (max_le (max_le (le_of_lt h1) le_rfl) (h2.elim (fun h => absurd h heq2) id))
  have hWh_C : ∀ h ∈ C, layerW F h ≤ s - 1 := fun h hC => by
    rcases Finset.mem_filter.mp hC with ⟨hI3, h1, h2⟩
    have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
    exact le_trans hle (max_le (max_le (le_of_lt h1) (le_of_lt h2)) le_rfl)
  obtain ⟨hdrop_C0, hdrop_B1⟩ := sum_layerW_k0_drop_Csave (W₁ := W₁) (W₂ := W₂) (r := X_min.card)
    (by omega) ha_v hb_v ha_le_D hW1_lt_s hW2r_lt_t hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C
  have hif_le : (if 2 ∈ B then s' else countGe a' 2) ≤ s' := by
    have hca'2 : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
    split_ifs <;> omega
  have hr_le_Csave : X_min.card ≤ C.card * (W₂ + X_min.card) :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hC_pos)
  -- Helper: given `U_all : Finset (Fin N)` with `U_all.card = t' - 1`, `R := E(Ks₁) ∪ E(K*) ∪ (H - U_all)` contains `a_top`:
  have hcopy_of_U : ∀ (U_all : Finset (Fin N)), U_all.card = t' - 1 →
      starForestL a_top ⊑
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H U_all).Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ } := fun U_all hUcard => by
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H U_all).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
    · exact hred
    · exfalso; obtain ⟨cB⟩ := hblue
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X_min ∨ y ∈ X_min ∨ x ∈ U_all ∨ y ∈ U_all ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_cases hexK : ∃ K ∈ Ks_min, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks_min).Adj x y :=
            (delIntEdgesList_adj_iff G Ks_min x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
          by_cases hxX : x ∈ X_min; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X_min; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X_min) (U₂ := U_all) (H₂ := ⊥) hb_v hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle; omega
  -- Greedy peel `H` at `d_min = 2` up to `t' - 1` steps:
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
  have hhighdeg : U_B.card = t' - 1 → targetLFam F ≤ G.edgeSet.ncard := fun hUB_eq => by
    set H_R := deleteVertsEdges H U_B
    have heH_HR : 2 * (t' - 1) + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by omega
    obtain ⟨cA⟩ := hcopy_of_U U_B hUB_eq
    have hRed_Sa' : excessSum a' + s' ≤ 2 * w_star + H_R.edgeSet.ncard := by
      have h1 := (red_Kstar_HR_edge_bounds
        (R := { Adj := fun x y => G.Adj x y ∧
                  ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
                symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
                  (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
                loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ })
        (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star) (fun _ _ h => h.2) ha_v cA).1
      change excessSum a' + a'.length ≤ 2 * w_star + H_R.edgeSet.ncard at h1; rw [ha'_len] at h1; exact h1
    by_cases hB0 : B = ∅
    · have hsum := hdrop_C0 hB0
      change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) ≤
        D * Δ' + (excessSum a' + a'.length) + C.card * (a'.length - 1) + (D - C.card) * (b'.length - 1) at hsum
      rw [ha'_len, hb'_len] at hsum
      have hd_sp : (D - C.card) * (t' - 1) = 2 * (t' - 1) + (D - C.card - 2) * (t' - 1) := by
        have heq : D - C.card = 2 + (D - C.card - 2) := by omega
        conv_lhs => rw [heq, Nat.add_mul]
      have h1 : C.card * (s' - 1) ≤ C.card * w_star := Nat.mul_le_mul_left _ (by omega)
      have h2 : (D - C.card - 2) * (t' - 1) ≤ (D - C.card - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hwD : 2 * w_star + C.card * w_star + (D - C.card - 2) * w_star = D * w_star := by
        have heq : 2 + C.card + (D - C.card - 2) = D := by omega
        calc _ = (2 + C.card + (D - C.card - 2)) * w_star := by ring
          _ = D * w_star := by rw [heq]
      have h0 : 0 ≤ C.card * (W₂ + X_min.card) := Nat.zero_le _
      linarith only [hLF_sum, hsum, h0, hd_sp, h1, h2, hwD, hRed_Sa', heH_HR, hW_le_min, hG_lb]
    · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
      by_cases hfull : B.card = 1 ∧ C.card = D - 2
      · exact minK_case1_full_BC_close ha_v hb_v hD rfl rfl rfl rfl hW1_lt_s hW2r_lt_t hs'_le rfl
          hLF_sum hW1_eq hB_sub hC_sub hBC_disj hfull.1 hfull.2 hWh_B hWh_C hW_le_min hW_cb2_pos (by omega) hG_lb
      · have hsum := hdrop_B1 hBne
        change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
          D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
          C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
          B.card * (cb2 - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have har := minK_case1_highdeg_Bne_arith (Sa' := excessSum a' + s') (Finset.card_pos.mpr hBne)
          hBC_le hfull hs'_le ht'_le ht'_pos hcb2_le_t' hW_cb2 hRed_Sa' heH_HR
        linarith only [hLF_sum, hsum, hif_le, hr_le_Csave, har, hG_lb]
  rcases hUB_end with hUB_eq | hUB_deg1
  · exact hhighdeg hUB_eq
  · set H₂ := deleteVertsEdges H U_B
    have hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
    by_cases htau_lt : U_B.card + H₂.edgeSet.ncard < t'
    · -- Branch 2: `τ_H < t'` via `vertex_isolation_bound_with_U`!
      set τ_H := U_B.card + H₂.edgeSet.ncard
      have htau_le_eH : τ_H ≤ H.edgeSet.ncard := by omega
      have hiso : excessSum a' + 2 * s' + t' ≤ 2 * w_star + 2 + τ_H := by
        have h1 := vertex_isolation_bound_with_U ha_v hb_v hArr_ab hK_mem hKs₁_sub (X := X_min) (U₂ := U_B)
          (by dsimp only [H₂, H, t', W₂, Ks₂, t] at htau_lt ⊢; exact htau_lt)
          (by
            have hle_w : t' - 1 - τ_H ≤ K_star.card := by omega
            exact hle_w)
        change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + τ_H at h1
        rw [ha'_len, hK_card] at h1; exact h1
      by_cases hB0 : B = ∅
      · have hsum := hdrop_C0 hB0
        change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) ≤
          D * Δ' + (excessSum a' + a'.length) + C.card * (a'.length - 1) + (D - C.card) * (b'.length - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have hm1 : C.card * (s' - 1) = (s' - 1) + (C.card - 1) * (s' - 1) := by
          have heq : C.card = 1 + (C.card - 1) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have hd1 : (D - C.card) * (t' - 1) = (t' - 1) + (D - C.card - 1) * (t' - 1) := by
          have heq : D - C.card = 1 + (D - C.card - 1) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have h1 : (C.card - 1) * (s' - 1) + (C.card - 1) ≤ (C.card - 1) * w_star := by
          calc _ = (C.card - 1) * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
            _ = (C.card - 1) * s' := by rw [Nat.sub_add_cancel hs'_pos]
            _ ≤ (C.card - 1) * w_star := Nat.mul_le_mul_left _ hs'_le
        have h2 : (D - C.card - 1) * (t' - 1) + (D - C.card - 1) ≤ (D - C.card - 1) * w_star := by
          calc _ = (D - C.card - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
            _ = (D - C.card - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
            _ ≤ (D - C.card - 1) * w_star := Nat.mul_le_mul_left _ ht'_le
        have hwD : 2 * w_star + (C.card - 1) * w_star + (D - C.card - 1) * w_star = D * w_star := by
          have heq : 2 + (C.card - 1) + (D - C.card - 1) = D := by omega
          calc _ = (2 + (C.card - 1) + (D - C.card - 1)) * w_star := by ring
            _ = D * w_star := by rw [heq]
        have hs_sub : (s' - 1) + 1 = s' := Nat.sub_add_cancel hs'_pos
        have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
        have h0 : 0 ≤ C.card * (W₂ + X_min.card) := Nat.zero_le _
        linarith only [hLF_sum, hsum, h0, hm1, hd1, h1, h2, hwD, hs_sub, ht_sub, hiso, hW_le_min, htau_le_eH, hG_lb]
      · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
        have hsum := hdrop_B1 hBne
        change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
          D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
          C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
          B.card * (cb2 - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have har := minK_case1_tau_lt_Bne_arith (Sa' := excessSum a' + s') hD (Finset.card_pos.mpr hBne)
          hBC_le hs'_le hs'_pos ht'_le ht'_pos hcb2_le_t' hW_cb2_pos hW_le_min htau_le_eH (by omega)
        linarith only [hLF_sum, hsum, hif_le, hr_le_Csave, har, hG_lb]
    · by_cases hUB_eq : U_B.card = t' - 1
      · exact hhighdeg hUB_eq
      · -- Branch 3: `Δ(H₂) ≤ 1`, `k₂ := U_B.card < t' - 1`, `t' ≤ k₂ + e(H₂)`:
        set k₂ := U_B.card
        have hk₂_lt : k₂ < t' - 1 := by omega
        have heH_k2t' : k₂ + t' ≤ H.edgeSet.ncard := by omega
        by_cases hk₂_lt_cb2 : B.Nonempty ∧ k₂ < cb2
        · rcases hk₂_lt_cb2 with ⟨hBne, hlt_cb⟩
          have hiso2 : excessSum a' + 2 * s' + cb2 ≤ 2 * w_star + 2 + k₂ := by
            have h1 := vertex_isolation_bound_with_U_deg2 ha_v hb_v hArr_ab hK_mem hKs₁_sub (X := X_min) (U₂ := U_B)
              hH₂_deg (by dsimp only [k₂, cb2, b', W₂, Ks₂] at hlt_cb ⊢; exact hlt_cb)
              (by dsimp only [k₂, cb2, b', W₂, Ks₂] at hcb2_le_t' ⊢; omega)
            change excessSum a' + 2 * a'.length + cb2 ≤ K_star.card + 1 + k₂ at h1
            rw [ha'_len, hK_card] at h1; exact h1
          have hsum := hdrop_B1 hBne
          change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
            D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
            C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
            B.card * (cb2 - 1) at hsum
          rw [ha'_len, hb'_len] at hsum
          have har := minK_case1_lowdeg_k2_lt_cb2_arith (Sa' := excessSum a' + s') hD (Finset.card_pos.mpr hBne)
            hBC_le hs'_le hs'_pos ht'_le ht'_pos hcb2_le_t' (by omega) hW_le_min (by omega) heH_k2t'
          have h0 : 0 ≤ C.card * (W₂ + X_min.card) := Nat.zero_le _
          have h0' : 0 ≤ countGe a' D := Nat.zero_le _
          linarith only [hLF_sum, hsum, h0, h0', hif_le, har, hG_lb]
        · -- `B = ∅ ∨ cb2 ≤ k₂`: pick `U₁` (`|U₁| = t' - 1 - k₂`) via `smart_u1_matching_bound_allKs`!
          have hH₂_le_G : H₂ ≤ G := fun x y hxy =>
            ((delIntEdgesList_adj_iff G Ks_min x y).mp hxy.1.1).1
          have hnuK_div : ∀ K ∈ Ks_min, matchingNum (inducedOn G K) = K.card / 2 := fun K hK => by
            have h1 := hnuK_min K hK; have h2 := oddDegDComp_card_eq (hcomp_min K hK); omega
          obtain ⟨U₁, hU₁_card, hHR_ec, hmatch_all⟩ :=
            smart_u1_matching_bound_allKs hH₂_le_G hH₂_deg hnd_min hdisj_min hnuK_div
              (k₁ := t' - 1 - k₂) (by omega)
          set H_R := deleteVertsEdges H₂ U₁
          set U_all := U_B ∪ U₁
          have hU_all_le : U_all.card ≤ t' - 1 := by
            have h1 := Finset.card_union_le U_B U₁
            change (U_B ∪ U₁).card ≤ t' - 1
            dsimp only [k₂] at hU₁_card hk₂_lt; omega
          have hHR_adj_Uall : ∀ x y, (deleteVertsEdges H U_all).Adj x y → H_R.Adj x y := fun x y ⟨hHxy, hx, hy⟩ =>
            ⟨⟨hHxy, fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
              fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩
          have heH_HR : (t' - 1) + k₂ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by omega
          let R : SimpleGraph (Fin N) :=
            { Adj := fun x y => G.Adj x y ∧
                ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
              symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
                (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
              loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
          have hcA_ex : starForestL a_top ⊑ R := by
            rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
            · exact hred
            · exfalso; obtain ⟨cB⟩ := hblue
              have hB_cov : ∀ x y, (G \ R).Adj x y →
                  (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X_min ∨ y ∈ X_min ∨ x ∈ U_all ∨ y ∈ U_all ∨
                  (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
                by_cases hexK : ∃ K ∈ Ks_min, x ∈ K ∧ y ∈ K
                · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
                  by_cases hEq : K = K_star
                  · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
                  · by_cases h1 : K ∈ Ks₁
                    · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
                    · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
                · have hGrem : (delIntEdgesList G Ks_min).Adj x y :=
                    (delIntEdgesList_adj_iff G Ks_min x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
                  by_cases hxX : x ∈ X_min; · exact Or.inr (Or.inl hxX)
                  by_cases hyX : y ∈ X_min; · exact Or.inr (Or.inr (Or.inl hyX))
                  by_cases hxU : x ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
                  by_cases hyU : y ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
                  exact absurd ⟨hGxy, Or.inr (Or.inr (hHR_adj_Uall x y ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))⟩ hnotR
              have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X_min) (U₂ := U_all) (H₂ := ⊥) hb_v hB_cov cB
              simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle; omega
          obtain ⟨cA⟩ := hcA_ex
          by_cases hB2 : 2 ≤ B.card
          · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
            have hcb_k2 : cb2 ≤ k₂ := by by_contra hgt; exact hk₂_lt_cb2 ⟨hBne, by omega⟩
            have hRed_Sa' : excessSum a' + s' ≤ 2 * w_star + H_R.edgeSet.ncard := by
              have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star) (fun _ _ h => h.2) ha_v cA).1
              change excessSum a' + a'.length ≤ 2 * w_star + H_R.edgeSet.ncard at h1; rw [ha'_len] at h1; exact h1
            have hsum := hdrop_B1 hBne
            change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
              D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
              C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
              B.card * (cb2 - 1) at hsum
            rw [ha'_len, hb'_len] at hsum
            have har := minK_case1_lowdeg_k_ge2_arith (Sa' := excessSum a' + s') hB2 hBC_le
              hs'_le ht'_le ht'_pos hcb2_le_t' hcb_k2 hW_cb2 hRed_Sa' heH_HR
            linarith only [hLF_sum, hsum, hif_le, hr_le_Csave, har, hG_lb]
          · by_cases hfull : B.card = 1 ∧ C.card = D - 2
            · exact minK_case1_full_BC_close ha_v hb_v hD rfl rfl rfl rfl hW1_lt_s hW2r_lt_t hs'_le rfl
                hLF_sum hW1_eq hB_sub hC_sub hBC_disj hfull.1 hfull.2 hWh_B hWh_C hW_le_min hW_cb2_pos
                (by omega) hG_lb
            · -- `B.card ≤ 1 ∧ 1 ≤ C.card ∧ B.card + C.card ≤ D - 2`: global `V_R + H_R` closure!
              have hB_le1 : B.card ≤ 1 := by omega
              have hkm : B.card + C.card ≤ D - 2 := by omega
              have hglob_sum : ∑ h ∈ Finset.Icc 1 D, layerW F h + D ≤
                  (excessSum a_top + s) + (B.card + C.card) * s + (D - B.card - C.card) * t +
                  B.card * countGe b_top 2 := by
                have hgl := sum_layerW_k0_global (by omega) ha_v hb_v ha_le_D hW1_eq hB_sub hC_sub
                  hBC_disj hWh_A hWh_B hWh_C
                have hs1 : 1 ≤ s := isValidSeq_length_pos ha_v
                have ht1 : 1 ≤ t := isValidSeq_length_pos hb_v
                have hcb2_pos : 1 ≤ countGe b_top 2 :=
                  Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 ht1 2).mp (le_of_eq hb2.symm))
                have hC_s : C.card * (s - 1) + C.card = C.card * s := by
                  calc C.card * (s - 1) + C.card = C.card * ((s - 1) + 1) := by rw [Nat.mul_add, mul_one]
                    _ = C.card * s := by rw [Nat.sub_add_cancel hs1]
                by_cases hB0 : B = ∅
                · have h1 := hgl.1 hB0
                  change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
                    (excessSum a_top + s) + C.card * (s - 1) + (D - C.card) * (t - 1) at h1
                  have hBc0 : B.card = 0 := by rw [hB0]; simp
                  rw [hBc0, zero_add, Nat.sub_zero, zero_mul, add_zero]
                  have hD_t : (D - C.card) * (t - 1) + (D - C.card) = (D - C.card) * t := by
                    calc _ = (D - C.card) * ((t - 1) + 1) := by rw [Nat.mul_add, mul_one]
                      _ = (D - C.card) * t := by rw [Nat.sub_add_cancel ht1]
                  clear *- h1 hC_s hD_t hC_le hD; omega
                · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
                  have hBc1 : B.card = 1 := by
                    have := Finset.card_pos.mpr hBne; omega
                  have h2 := hgl.2 hBne
                  change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a_top D ≤
                    (excessSum a_top + s + if 2 ∈ B then s else countGe a_top 2) +
                    C.card * (s - 1) + (D - B.card - C.card) * (t - 1) +
                    B.card * (countGe b_top 2 - 1) at h2
                  have hca2 : countGe a_top 2 ≤ s := List.length_filter_le ..
                  have hif_a : (if 2 ∈ B then s else countGe a_top 2) ≤ s := by split_ifs <;> omega
                  have hD_t : (D - 1 - C.card) * (t - 1) + (D - 1 - C.card) = (D - 1 - C.card) * t := by
                    calc _ = (D - 1 - C.card) * ((t - 1) + 1) := by rw [Nat.mul_add, mul_one]
                      _ = (D - 1 - C.card) * t := by rw [Nat.sub_add_cancel ht1]
                  have h1C : (1 + C.card) * s = s + C.card * s := by rw [Nat.add_mul, one_mul]
                  rw [hBc1, one_mul] at h2 ⊢
                  clear *- h2 hif_a hC_s hD_t h1C hcb2_pos hkm hBc1 hD; omega
              have hC_st : t + 2 ≤ s := by
                obtain ⟨hC0, hC0m⟩ := hCne
                have h1 : countGe a_top hC0 + t - 1 < s - 1 := (Finset.mem_filter.mp hC0m).2.1
                have h2 : 1 ≤ countGe a_top hC0 := by
                  have hI := Finset.mem_Icc.mp (hC_sub hC0m)
                  exact le_trans hcaD_pos (countGe_antitone_nat a_top hI.2)
                clear *- h1 h2; omega
              set V_R := (Ks₁.biUnion id) ∪ K_star
              set V_2 := Ks₂.biUnion id
              set V_all := Ks_min.toFinset.biUnion id
              have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
                le_trans (deleteVertsEdges_degree_le H₂ U₁ v) (hH₂_deg v)
              have hHR_le_Grem : H_R ≤ delIntEdgesList G Ks_min := fun _ _ h => h.1.1.1
              have hR_cov_VR : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
                  (x ∈ V_R ∧ y ∈ V_R) ∨ H_R.Adj x y := fun x y hxy => by
                rcases hxy.2 with ⟨K, hK, hxK, hyK⟩ | ⟨hxK, hyK⟩ | hHR
                · exact Or.inr (Or.inl ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hxK⟩),
                    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hyK⟩)⟩)
                · exact Or.inr (Or.inl ⟨Finset.mem_union_right _ hxK, Finset.mem_union_right _ hyK⟩)
                · exact Or.inr (Or.inr hHR)
              have hglob_Sa := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := ∅) (K_star := V_R)
                hR_cov_VR ha_v cA).2 hHR_deg
              simp only [Finset.sum_empty, List.drop_zero] at hglob_Sa
              have hVR_card : V_R.card ≤ 2 * W₁ + Ks₁.card + 2 * w_star + 1 := by
                have h1 : V_R.card ≤ (Ks₁.biUnion id).card + K_star.card := Finset.card_union_le ..
                have h2 : (Ks₁.biUnion id).card ≤ ∑ K ∈ Ks₁, K.card := Finset.card_biUnion_le
                have h3 : ∑ K ∈ Ks₁, K.card = 2 * W₁ + Ks₁.card := by
                  calc ∑ K ∈ Ks₁, K.card
                      = ∑ K ∈ Ks₁, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl fun K hK => by
                          have := oddDegDComp_card_eq (hcomp_min K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK)))); omega
                    _ = 2 * W₁ + Ks₁.card := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [W₁]
                omega
              have hSa_bd : (excessSum a_top + s) + s + bdryEdgeCount H_R V_R ≤
                  2 * W₁ + 2 * w_star + Ks₁.card + 1 + 2 * H_R.edgeSet.ncard := by omega
              have hbdry_split : bdryEdgeCount H_R V_all ≤ bdryEdgeCount H_R V_R + bdryEdgeCount H_R V_2 := by
                unfold bdryEdgeCount
                have hsub : H_R.edgeFinset.filter (fun e => ∃ v ∈ V_all, v ∈ e) ⊆
                    H_R.edgeFinset.filter (fun e => ∃ v ∈ V_R, v ∈ e) ∪
                    H_R.edgeFinset.filter (fun e => ∃ v ∈ V_2, v ∈ e) := by
                  intro e he; rcases Finset.mem_filter.mp he with ⟨heH, v, hvA, hve⟩
                  rcases Finset.mem_biUnion.mp hvA with ⟨K, hK, hvK⟩
                  by_cases hEq : K = K_star
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, v, Finset.mem_union_right _ (hEq ▸ hvK), hve⟩)
                  · by_cases h1 : K ∈ Ks₁
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, v, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, h1, hvK⟩), hve⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heH, v, Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, hK⟩, h1⟩, hvK⟩, hve⟩)
                exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              have hlen_F : lenFam F = s + t - 1 := by
                apply le_antisymm
                · refine Finset.sup_le fun p hp => ?_
                  obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
                  have hcz : c = 0 := by omega
                  subst hcz
                  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hxa
                  rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hxb
                  obtain ⟨_, x0, hx0S, c0, hc0, hx0a, hx0b⟩ := mem_shiftFam_iff.mp hmem
                  have hc0z : c0 = 0 := by omega
                  subst hc0z; dsimp only at hx0a hx0b
                  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hx0a
                  rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hx0b
                  have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
                  have hxle := hS x hxS; have hx0le := hS x0 hx0S
                  have hpa : p.1.length = n.length - x := by rw [hxa, List.length_drop]
                  have hpb : p.2.length = m.length - (d - x) := by rw [hxb, List.length_drop]
                  have ha0l : s = n.length - x0 := by dsimp only [s]; rw [hx0a, List.length_drop]
                  have hb0l : t = m.length - (d - x0) := by dsimp only [t]; rw [hx0b, List.length_drop]
                  clear *- h1 h2 hxle hx0le hpa hpb ha0l hb0l; omega
                · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
              have hmatch_HR : H_R.edgeSet.ncard ≤ bdryEdgeCount H_R V_R + k₂ + X_min.card + bdryEdgeCount H_R V_2 := by
                rcases hmatch_all with hle_nu | hall_bdry
                · change (Ks_min.map (fun K => K.card / 2)).sum + (t' - 1 - k₂) + H_R.edgeSet.ncard -
                    bdryEdgeCount H_R V_all ≤ matchingNum G at hle_nu
                  have hwt_eq : (Ks_min.map (fun K => K.card / 2)).sum = W₁ + W₂ + w_star := by
                    clear *- hw_eq hDelta_split; dsimp only [Δ, Δ'] at hDelta_split; omega
                  clear *- hle_nu hwt_eq hbdry_split hlen_F hnu hs'_le ht'_le hk₂_lt hW1_lt_s hW2r_lt_t
                  dsimp only [s', t'] at hs'_le ht'_le hk₂_lt hle_nu; omega
                · change bdryEdgeCount H_R V_all = H_R.edgeSet.ncard at hall_bdry
                  clear *- hall_bdry hbdry_split; omega
              have hbKs2_sum : bdryEdgeCount H_R V_2 ≤ ∑ K ∈ Ks₂, bdryDef G D K :=
                bdryEdgeCount_le_sum_bdryDef hHR_le_Grem hcomp_min (Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _))
              have hK_w_ge : ∀ K ∈ Ks_min, D ≤ 2 * (K.card / 2) := fun K hK => by
                have := (hcomp_min K hK).hge; rcases (hcomp_min K hK).hodd with ⟨w, hw⟩; omega
              have hKs1_W1 : 2 * Ks₁.card ≤ W₁ := by
                calc 2 * Ks₁.card = ∑ _K ∈ Ks₁, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                  _ ≤ ∑ K ∈ Ks₁, K.card / 2 := Finset.sum_le_sum fun K hK => by
                      have := hK_w_ge K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK))); omega
              have hbKs2_2W2 : bdryEdgeCount H_R V_2 ≤ 2 * W₂ :=
                le_trans hbKs2_sum (by
                  calc ∑ K ∈ Ks₂, bdryDef G D K ≤ ∑ K ∈ Ks₂, 2 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
                        have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
                        have := (hcomp_min K hKm).hb_le; have := hK_w_ge K hKm; omega
                    _ = 2 * W₂ := (Finset.mul_sum ..).symm)
              have hbKs2_small : D ≤ 5 → bdryEdgeCount H_R V_2 ≤ W₂ := fun hD5 =>
                le_trans hbKs2_sum (Finset.sum_le_sum fun K hK => by
                  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
                  have := (hcomp_min K hKm).hb_le; have := hK_w_ge K hKm; omega)
              have hcb2_top : countGe b_top 2 ≤ W₂ + X_min.card + cb2 :=
                countGe_le_add_drop hb_v.2.2 (W₂ + X_min.card) 2
              have hDW_min : D * layerW F (D + 1) ≤ 2 * e_min + D * X_min.card := by
                by_cases hrW : X_min.card ≤ layerW F (D + 1)
                · exact (minK_W_add_cb2_le hD hnd hsub_min hWtop_2e hW_le_min hr_ge (W₂ := 0) (cb2 := 0) (by omega)).1
                · exact le_trans (Nat.mul_le_mul_left D (by omega)) (Nat.le_add_left ..)
              have hD4_emin : D = 4 → e_min ≤ W₁ + W₂ + 2 := fun hD4 => by
                have hsum_all : ∑ K ∈ Ks_min.toFinset, (D - bdryDef G D K) / 2 = e_min := List.sum_toFinset _ hnd_min
                have herase : (D - bdryDef G D K_star) / 2 +
                    ∑ K ∈ Ks_min.toFinset.erase K_star, (D - bdryDef G D K) / 2 = e_min := by
                  rw [← hsum_all]
                  exact Finset.add_sum_erase Ks_min.toFinset (fun K => (D - bdryDef G D K) / 2)
                    (List.mem_toFinset.mpr hK_mem)
                have hpart : (∑ K ∈ Ks₂, (D - bdryDef G D K) / 2) + (∑ K ∈ Ks₁, (D - bdryDef G D K) / 2) =
                    ∑ K ∈ Ks_min.toFinset.erase K_star, (D - bdryDef G D K) / 2 := Finset.sum_sdiff hKs₁_sub
                have h1 : ∑ K ∈ Ks₁, (D - bdryDef G D K) / 2 ≤ W₁ := Finset.sum_le_sum fun K hK => by
                  have hKw := hK_w_ge K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK)))
                  clear *- hKw; omega
                have h2 : ∑ K ∈ Ks₂, (D - bdryDef G D K) / 2 ≤ W₂ := Finset.sum_le_sum fun K hK => by
                  have hKw := hK_w_ge K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1))
                  clear *- hKw; omega
                clear *- herase hpart h1 h2 hD4; omega
              have hcb2_W_top : countGe b_top 2 ≤ layerW F (D + 1) := by clear *- hWtop_ge hcaD_pos; omega
              have har := minK_case1_lowdeg_C_global_arith (Sa := excessSum a_top + s)
                (cb2 := cb2) (cb2_top := countGe b_top 2) hD hB_le1 hC_pos hkm
                (by clear *- hW1_lt_s; dsimp only [s']; omega)
                (by clear *- hW2r_lt_t; dsimp only [t']; omega)
                hs'_le ht'_le ht'_pos hW_le_min hDW_min hD4_emin hcb2_top hcb2_W_top
                hW_cb2_pos hC_st hKs1_W1 hbKs2_2W2 hbKs2_small hSa_bd heH_HR hmatch_HR
              have hD_mul : D * (W₁ + W₂ + X_min.card + w_star) = D * Δ' + D * w_star := by
                dsimp only [Δ']; ring
              have hglob' : ∑ h ∈ Finset.Icc 1 D, layerW F h + layerW F (D + 1) ≤
                  (excessSum a_top + s) + (B.card + C.card) * s + (D - B.card - C.card) * t +
                  B.card * countGe b_top 2 + layerW F (D + 1) - D := by
                clear *- hglob_sum; omega
              clear *- hLF_sum hglob' har hD_mul hG_lb; omega

end Erdos561
