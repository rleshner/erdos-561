module

public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Extract
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Both
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0NoNu
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0NF
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Sub1

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Small Arithmetic & Structural Helpers -/

/-- Sum of `countGe L k` over `Icc 1 M` equals `excessSum L + L.length` when every entry is in `[1, M]`. -/
private lemma sum_countGe_Icc_eq_excess_add_len {L : List ℕ} {M : ℕ}
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, countGe L k = excessSum L + L.length := by
  induction L with
  | nil => simp [countGe, excessSum]
  | cons y ys ih =>
    have ⟨hy1, hyM⟩ := hL y (List.mem_cons_self ..)
    have hih := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    have hstep : ∀ k, countGe (y :: ys) k = (if k ≤ y then 1 else 0) + countGe ys k := fun k => by
      unfold countGe; simp only [List.filter_cons]; by_cases hky : k ≤ y <;> simp [hky, add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, hih, Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.Icc 1 M).filter (fun k => k ≤ y) = Finset.Icc 1 y := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hex_cons : excessSum (y :: ys) = (y - 1) + excessSum ys := by
      unfold excessSum; exact Fin.sum_univ_succ (fun i : Fin (ys.length + 1) => (y :: ys)[i] - 1)
    rw [hflt, Nat.card_Icc, hex_cons, List.length_cons]; omega

/-- Dropping elements from a positive list can only decrease `excessSum + 2 * length`. -/
private lemma excessSum_add_two_len_drop_le {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) (k : ℕ) :
    excessSum (L.drop k) + 2 * (L.drop k).length ≤ excessSum L + 2 * L.length := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    cases L with
    | nil => simp
    | cons y ys =>
      simp only [List.drop_succ_cons]
      have h1 := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      have hex_cons : excessSum (y :: ys) = (y - 1) + excessSum ys := by
        unfold excessSum; exact Fin.sum_univ_succ (fun i : Fin (ys.length + 1) => (y :: ys)[i] - 1)
      rw [hex_cons, List.length_cons]; omega

/-- Double set difference on a subset: `A \ (A \ B) = B`. -/
private lemma k0_sdiff_sdiff {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    A \ (A \ B) = B := by
  ext x; simp only [Finset.mem_sdiff]; constructor
  · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
  · intro h1; exact ⟨h h1, fun h' => h'.2 h1⟩

/-- Translates `∑_{h=1}^D (layerW F h - Δ') ≤ D * w + e(H) + (e_const - layerW F (D + 1))`
to `targetLFam F ≤ G.edgeSet.ncard`. -/
private lemma k0_target_of_f_sum {N D w_tot e_const w Δ' : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hell : ellFam F 2 = D + 1)
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)}
    (hW_sum : Δ' + w = w_tot + X.card)
    (he_del : G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD1_le : layerW F (D + 1) ≤ e_const)
    (hf_sum : ∑ h ∈ Finset.Icc 1 D, (layerW F h - Δ') ≤
      D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + (e_const - layerW F (D + 1))) :
    targetLFam F ≤ G.edgeSet.ncard := by
  rw [targetLFam_eq_sum_layerW_D hF hell]
  have hsplit : ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h =
      (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    have hEq : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp), add_comm]
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ' + ∑ h ∈ Finset.Icc 1 D, (layerW F h - Δ') := by
    have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
    calc ∑ h ∈ Finset.Icc 1 D, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 D, (Δ' + (layerW F h - Δ')) := Finset.sum_le_sum (fun _ _ => by omega)
      _ = (∑ _h ∈ Finset.Icc 1 D, Δ') + ∑ h ∈ Finset.Icc 1 D, (layerW F h - Δ') := Finset.sum_add_distrib
      _ = D * Δ' + ∑ h ∈ Finset.Icc 1 D, (layerW F h - Δ') := by
            rw [Finset.sum_const, hcardD, smul_eq_mul]
  have hDmul : D * Δ' + D * w = D * w_tot + D * X.card := by
    rw [← Nat.mul_add, ← Nat.mul_add, hW_sum]
  omega

/-- Pure `ℕ` closure when `∃ h₀ ∈ Icc 1 D, f h₀ = 0` under `Both Fit` (with `f 1 = s + t - 1` giving `-1`). -/
private lemma k0_zero_layer_both_fit_arith {D w s t Sa Sb e bonus Ma' Mb' : ℕ}
    (hD : 5 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hst : w + 2 ≤ s + t) (ht2 : 2 ≤ t) (hs2 : 2 ≤ s)
    (hbonus : 1 ≤ bonus)
    (hSa : Sa + s ≤ 2 * w + 1) (hSb : Sb + t ≤ 2 * w + 1)
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) (hSb_e : Sb + s + t ≤ 2 * w + 2 + e)
    (hMsum : Ma' + Mb' ≤ D - 2) :
    Ma' * s + Mb' * t + Sa + Sb - 1 ≤ D * w + e + bonus := by
  by_cases hMa0 : Ma' = 0
  · subst hMa0; simp only [zero_mul, zero_add] at *
    by_cases hMb1 : Mb' ≤ 1
    · have h1 : Mb' * t ≤ w := by
        calc Mb' * t ≤ 1 * w := Nat.mul_le_mul hMb1 ht
          _ = w := one_mul w
      have h5w : 5 * w ≤ D * w := Nat.mul_le_mul_right w hD
      omega
    · have hMt : Mb' * t = (Mb' - 2) * t + 2 * t := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb' by omega), Nat.add_mul]
      have h1 : (Mb' - 2) * t ≤ (D - 4) * w := Nat.mul_le_mul (by omega) ht
      have hDw : (D - 4) * w + 4 * w = D * w := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
  · by_cases hMb0 : Mb' = 0
    · subst hMb0; simp only [zero_mul, add_zero] at *
      by_cases hMa1 : Ma' ≤ 1
      · have h1 : Ma' * s ≤ w := by
          calc Ma' * s ≤ 1 * w := Nat.mul_le_mul hMa1 hs
            _ = w := one_mul w
        have h5w : 5 * w ≤ D * w := Nat.mul_le_mul_right w hD
        omega
      · have hMs : Ma' * s = (Ma' - 2) * s + 2 * s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma' by omega), Nat.add_mul]
        have h1 : (Ma' - 2) * s ≤ (D - 4) * w := Nat.mul_le_mul (by omega) hs
        have hDw : (D - 4) * w + 4 * w = D * w := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
    · have hMs : Ma' * s = (Ma' - 1) * s + s := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma' by omega), Nat.add_mul, one_mul]
      have hMt : Mb' * t = (Mb' - 1) * t + t := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb' by omega), Nat.add_mul, one_mul]
      have h1 : (Ma' - 1) * s + (Mb' - 1) * t ≤ (D - 4) * w := by
        calc (Ma' - 1) * s + (Mb' - 1) * t ≤ (Ma' - 1) * w + (Mb' - 1) * w :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
          _ = ((Ma' - 1) + (Mb' - 1)) * w := (Nat.add_mul _ _ _).symm
          _ ≤ (D - 4) * w := Nat.mul_le_mul_right w (by omega)
      have hDw : (D - 4) * w + 4 * w = D * w := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega

/-- Abel decomposition on `I' = (Icc 1 D).erase h₀` when `f h₀ = 0` (`1 < h₀ ≤ D`):
gives `Ma' + Mb' ≤ D - 2` and `∑_{h ∈ Icc 1 D} f h ≤ Ma' * s + Mb' * t + Sa + Sb - 1`. -/
private lemma k0_zero_layer_abel {D a₁ b₁ : ℕ} (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁))
    (f x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, a₁ < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, b₁ < j → y j = 0)
    (hf_le : ∀ h ∈ Finset.Icc 1 D, f h ≤ x (u h) + y (v h) - 1)
    (hf1_pos : 1 ≤ f 1)
    {h₀ : ℕ} (hh₀ : h₀ ∈ Finset.Icc 1 D) (hf0 : f h₀ = 0) :
    ∃ Ma' Mb' : ℕ, Ma' + Mb' ≤ D - 2 ∧
      ∑ h ∈ Finset.Icc 1 D, f h ≤ Ma' * x 1 + Mb' * y 1 +
        (∑ k ∈ Finset.Icc 1 a₁, x k) + (∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ) - 1 := by
  have hh₀_ne1 : h₀ ≠ 1 := fun hEq => by rw [hEq] at hf0; omega
  set I' := (Finset.Icc 1 D).erase h₀
  have hI'_card : I'.card = D - 1 := by
    rw [Finset.card_erase_of_mem hh₀, Nat.card_Icc]; omega
  set Pa' : ℕ → ℕ := fun k => (I'.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  set Pb' : ℕ → ℕ := fun ℓ => (I'.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  set Ma' := (Finset.Icc 1 a₁).sup (fun k => Pa' k - k)
  set Mb' := (Finset.Icc 1 b₁).sup (fun ℓ => Pb' ℓ - ℓ)
  have hMsum : Ma' + Mb' ≤ D - 2 := by
    obtain ⟨k0, hk0, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a₁)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun k => Pa' k - k)
    obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b₁)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => Pb' ℓ - ℓ)
    change Ma' = Pa' k0 - k0 at hMa_eq; change Mb' = Pb' ℓ0 - ℓ0 at hMb_eq
    have hpref := gap2_prefix_sum_le (δ := 0) I' (Finset.erase_subset h₀ (Finset.Icc 1 D)) u v
      (fun h hh => by
        rcases huv h (Finset.mem_of_mem_erase hh) with h1 | h2 | h3
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (Or.inl h2.2.2))
        · exact Or.inl (Or.inl h3.1))
      (Finset.mem_Icc.mp hk0).2 (Finset.mem_Icc.mp hℓ0).2
    change Pa' k0 + Pb' ℓ0 ≤ I'.card + (k0 + ℓ0 - 1 - 0) at hpref
    have hPaD : Pa' k0 ≤ D - 1 := hI'_card ▸ Finset.card_filter_le _ _
    have hPbD : Pb' ℓ0 ≤ D - 1 := hI'_card ▸ Finset.card_filter_le _ _
    have hk01 := (Finset.mem_Icc.mp hk0).1; have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
    omega
  have hsum_a : ∑ h ∈ I', x (u h) ≤ Ma' * x 1 + ∑ k ∈ Finset.Icc 1 a₁, x k := by
    rw [gap2_sum_x_at_u_eq I' u hx_ant hx0 hx_gt]
    change ∑ k ∈ Finset.Icc 1 a₁, Pa' k * (x k - x (k + 1)) ≤ Ma' * x 1 + ∑ k ∈ Finset.Icc 1 a₁, x k
    have h1 := gap2_sum_P_le_excess_add_S Pa' hx_ant (hx_gt (a₁ + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := a₁) (M := Ma') (x := x) (P := Pa')
      (fun k hk => Finset.le_sup (f := fun j => Pa' j - j) hk) hx_ant (hx_gt (a₁ + 1) (by omega))
    omega
  have hsum_b : ∑ h ∈ I', y (v h) ≤ Mb' * y 1 + ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ := by
    rw [gap2_sum_x_at_u_eq I' v hy_ant hy0 hy_gt]
    change ∑ ℓ ∈ Finset.Icc 1 b₁, Pb' ℓ * (y ℓ - y (ℓ + 1)) ≤ Mb' * y 1 + ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ
    have h1 := gap2_sum_P_le_excess_add_S Pb' hy_ant (hy_gt (b₁ + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := b₁) (M := Mb') (x := y) (P := Pb')
      (fun ℓ hℓ => Finset.le_sup (f := fun j => Pb' j - j) hℓ) hy_ant (hy_gt (b₁ + 1) (by omega))
    omega
  have h1_mem : 1 ∈ I' := Finset.mem_erase.mpr ⟨hh₀_ne1.symm, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_f : (∑ h ∈ Finset.Icc 1 D, f h) + 1 ≤ ∑ h ∈ I', (x (u h) + y (v h)) := by
    rw [← Finset.add_sum_erase _ _ hh₀, hf0, zero_add]
    rw [← Finset.add_sum_erase _ f h1_mem, ← Finset.add_sum_erase _ (fun h => x (u h) + y (v h)) h1_mem]
    have h1 := hf_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hrest : ∑ h ∈ I'.erase 1, f h ≤ ∑ h ∈ I'.erase 1, (x (u h) + y (v h)) :=
      Finset.sum_le_sum (fun h hh => le_trans (hf_le h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))) (Nat.sub_le _ 1))
    omega
  rw [Finset.sum_add_distrib] at hsum_f
  exact ⟨Ma', Mb', hMsum, by omega⟩

/-! ### 2. `Both Fit` Closure (All `Ma, Mb`, All `w`, Oriented + Symmetric Swap) -/

/-- Oriented `Both Fit` at `Ma = D - 1` (`∀ h ∈ Icc 1 D, u h = 1`):
works for ALL `w` (both `w ≤ D` and `D + 1 ≤ w`) and BOTH `min s' t' ≤ ν(H)` and `ν(H) < min s' t'`! -/
private theorem k0_both_fit_Ma_max_oriented {N D w a₁ b₁ bstar bonus : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (hs : (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs2 : 2 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht2 : 2 ≤ (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hst : w + 2 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hb_fit : excessSum (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hSb_e : excessSum (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length +
      (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤
      2 * w + 2 + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hbonus_cg : countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (D - 1) ≤ bonus)
    (u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
        countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hCb_D : u D = 1 → v D = 0 → ∃ x ∈ S,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ countGe (m.drop (d - x)) D ∧
      layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)
    (hu_all : ∀ h ∈ Finset.Icc 1 D, u h = 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    ∑ h ∈ Finset.Icc 1 D, (layerW (shiftFam n m d S 0) h - Δ') ≤
      D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus := by
  intro W₁ W₂ Δ'
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
  set save_D := a'.length - 1 - f D
  change ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard + bonus
  change a'.length ≤ w at hs
  change b'.length ≤ w at ht
  change 2 ≤ a'.length at hs2
  change 2 ≤ b'.length at ht2
  change w + 2 ≤ a'.length + b'.length at hst
  change excessSum b' + 2 * b'.length ≤ K_star.card at hb_fit
  change excessSum b' + 2 * b'.length + a'.length ≤ 2 * w + 2 + H.edgeSet.ncard at hSb_e
  change countGe b' (D - 1) ≤ bonus at hbonus_cg
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have ha3 : 3 ≤ a_top[0]'(isValidSeq_length_pos ha_val) := by rw [ha_head]; exact ha₁
  have hK_div : K_star.card / 2 = w := by omega
  have hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar := by
    rw [← hK_bstar]; exact hbdry_deg K_star hK
  have hb_le : ∀ y ∈ b', y ≤ b₁ := fun y hy => by
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hy)
    rw [← hEq, ← hb_head]
    exact isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
  obtain ⟨hsum_le, hdom_save, hD_or⟩ := gap2_k0_cb_D_achiever_of_u_all_one hD ha₁ hb₁ hab hn hm hS hG
    hdisj hcomp hbdry_le hbdry7 hbdry_deg hK hK_div hKs₁ hH_deg hmem ha_head hb_head
    (le_trans (by decide) hs2) (le_trans (by decide) ht2) u v h123 h4D hCb_D hu_all
  change ∑ h ∈ Finset.Icc 1 D, f h ≤ D * a'.length + (excessSum b' + b'.length) - D - save_D at hsum_le
  change 7 ≤ D → a'.length ≤ domNumOn G K_star + gap2Q w (bdryDef G D K_star) D + save_D at hdom_save
  -- First handle `w ≤ D` in 5 lines!
  by_cases hwD : w ≤ D
  · by_cases hsw : a'.length = w
    · have hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK1 => by
        have := oddDegDComp_card_eq (hcomp K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1)))); omega
      have hsup := (super_isolation_k0_p2z ha_val hb_val ha3 (hG _ hmem) hdisj hK (by omega) hKs₁ hKs₁_odd (X := X)
        (z := 0) (le_trans (by decide) hs2) (by change a'.length = K_star.card / 2 - 0; omega) (Nat.zero_le _)).1
      change excessSum (b'.drop (2 * 0)) + (b'.drop (2 * 0)).length ≤ H.edgeSet.ncard at hsup
      rw [Nat.mul_zero, List.drop_zero] at hsup
      rw [hsw] at hsum_le; omega
    · have hDs : D * a'.length + D ≤ D * w := by
        calc D * a'.length + D = D * (a'.length + 1) := by ring
          _ ≤ D * w := Nat.mul_le_mul_left D (by omega)
      have hSb_le : excessSum b' + b'.length ≤ w + H.edgeSet.ncard := by omega
      omega
  -- Now `D + 1 ≤ w`!
  push Not at hwD
  by_cases hnu : min a'.length b'.length ≤ matchingNum H
  · exact le_trans hsum_le (gap2_k0_both_fit_Ma_max_close hD (by omega) ha₁ hb₁ hab hb hb7
      ha_val hb_val ha3 (hG _ hmem) hdisj hcomp hK hK_odd hK_bstar hK_bdry hKs₁
      hb_le hs ht (le_trans (by decide) hs2) (le_trans (by decide) ht2) hnu hb_fit hbonus_cg
      (fun h10 => by have := hdom_save (by omega); rwa [hK_bstar] at this))
  · push Not at hnu
    rcases hD_or with hfD0 | ⟨ax, bx, δ, hax_val, hbx_val, hArr_x, hax_drop, hbx_drop, hbxD, hcD_le, hsave_eq⟩
    · -- `f D = 0` ⇒ `save_D = a'.length - 1`, closes directly from `hSb_e`!
      have hsave_eq0 : save_D = a'.length - 1 := by
        change a'.length - 1 - f D = a'.length - 1
        have hf0 : f D = 0 := hfD0
        rw [hf0, Nat.sub_zero]
      have hDm2 : (D - 2) * a'.length + 2 * a'.length = D * a'.length := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hle_w : (D - 2) * a'.length ≤ (D - 2) * w := Nat.mul_le_mul_left _ hs
      have hDw : (D - 2) * w + 2 * w = D * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hSb_a : a'.length + (excessSum b' + b'.length) ≤ 2 * w + H.edgeSet.ncard := by omega
      omega
    · exact le_trans hsum_le (gap2_k0_both_fit_Ma_max_nonu_close hD (by omega) ha₁ hb₁ hab hb hb7
        ha_val hb_val hax_val hbx_val ha3 (hG _ hmem) hArr_x hax_drop hbx_drop hbxD hcD_le
        hdisj hcomp hbdry_le hbdry7 hbdry_deg hK hK_odd hK_bstar hKs₁ hH_deg hb_le hs
        (le_trans (by decide) hs2) (le_trans (by decide) ht2) (by change matchingNum H ≤ b'.length; omega) hbonus_cg hsave_eq)

/-- Symmetric Orientation-2 swap (`Mb = D - 1`, `∀ h ∈ Icc 1 D, v h = 1`) for `Both Fit`,
extracted as a standalone lemma so `k0_both_fit_all` stays tiny and fast under 200k heartbeats! -/
private theorem k0_both_fit_Mb_max_swap {N D w a₁ b₁ bstar bonus sumMax e_const : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hWD1_le : layerW (shiftFam n m d S 0) (D + 1) ≤ sumMax)
    (hm3_2e : min a₁ b₁ = 3 → 2 * sumMax ≤ e_const)
    (hbonus_eq : bonus = e_const - layerW (shiftFam n m d S 0) (D + 1))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (ha_lo : (∑ K ∈ Ks₁, K.card / 2) + X.card + 2 ≤ a_top.length)
    (ha_hi : a_top.length ≤ (∑ K ∈ Ks₁, K.card / 2) + w)
    (hb_lo : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card + 2 ≤ b_top.length)
    (hb_hi : b_top.length ≤ (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + w)
    (hst : w + 2 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (ha_fit : excessSum (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
        countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hCa_D : u D = 0 → v D = 1 → ∃ x ∈ S,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ countGe (n.drop x) D ∧
      layerW (shiftFam n m d S 0) D = countGe (n.drop x) D + (m.drop (d - x)).length - 1)
    (hv_all : ∀ h ∈ Finset.Icc 1 D, v h = 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    ∑ h ∈ Finset.Icc 1 D, (layerW (shiftFam n m d S 0) h - Δ') ≤
      D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus := by
  intro W₁ W₂ Δ'
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change W₁ + X.card + 2 ≤ a_top.length at ha_lo
  change a_top.length ≤ W₁ + w at ha_hi
  change W₂ + X.card + 2 ≤ b_top.length at hb_lo
  change b_top.length ≤ W₂ + w at hb_hi
  change w + 2 ≤ a'.length + b'.length at hst
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have ha'_val := isValidSeq_drop ha_val W₁ (by omega)
  have hb'_val := isValidSeq_drop hb_val (W₂ + X.card) (by omega)
  have hnu_e : matchingNum H ≤ H.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
    rw [← hMcard, ← M.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact Finset.card_le_card (fun e he => by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hMle he)
  set S_sw := S.image (fun y => d - y)
  have hS_sw : ∀ y ∈ S_sw, y ≤ d := fun y hy => by rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩; omega
  have hF_sw : shiftFam m n d S_sw 0 = (shiftFam n m d S 0).image Prod.swap := shiftFam_swap hS
  have hG_sw : ArrowsFam G (shiftFam m n d S_sw 0) := by rw [hF_sw]; exact arrowsFam_image_swap hG
  have hmem_sw : (b_top, a_top) ∈ shiftFam m n d S_sw 0 := by
    rw [hF_sw]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂ : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hKs_back : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := k0_sdiff_sdiff hKs₁
  set a_sw' := b_top.drop W₂
  set b_sw' := a_top.drop (W₁ + X.card)
  have hb_sw_eq : b_sw' = a'.drop X.card := by
    change a_top.drop (W₁ + X.card) = (a_top.drop W₁).drop X.card; rw [List.drop_drop, add_comm]
  have hb_sw_fit : excessSum b_sw' + 2 * b_sw'.length ≤ K_star.card := by
    rw [hb_sw_eq]; exact le_trans (excessSum_add_two_len_drop_le ha'_val.2.1 X.card) ha_fit
  have hs_sw2 : 2 ≤ a_sw'.length := by dsimp only [a_sw']; rw [List.length_drop]; omega
  have ht_sw2 : 2 ≤ b_sw'.length := by dsimp only [b_sw']; rw [List.length_drop]; omega
  have hs_sw : a_sw'.length ≤ w := by dsimp only [a_sw']; rw [List.length_drop]; omega
  have ht_sw : b_sw'.length ≤ w := by dsimp only [b_sw']; rw [List.length_drop]; omega
  have hst_sw : w + 2 ≤ a_sw'.length + b_sw'.length := by
    dsimp only [a_sw', b_sw']; rw [List.length_drop, List.length_drop]
    have h1 : a'.length = a_top.length - W₁ := List.length_drop ..
    have h2 : b'.length = b_top.length - (W₂ + X.card) := List.length_drop ..
    omega
  have hSb_sw_e : excessSum b_sw' + 2 * b_sw'.length + a_sw'.length ≤ 2 * w + 2 + H.edgeSet.ncard := by
    by_cases hlt : matchingNum H < a_sw'.length
    · set G_X := deleteVertsEdges G X
      have hArr_x : Arrows G_X (starForestL (a_top.drop X.card)) (starForestL b_top) :=
        arrows_swap (arrows_deleteVerts_drop ha_val (arrows_swap (hG _ hmem)) X)
      have hH_sw : deleteVertsEdges (delIntEdgesList G_X Ks) ∅ = H := delIntEdgesList_deleteVerts_eq G Ks X
      have ha_X_val := isValidSeq_drop ha_val X.card (by omega)
      have hd1 : (a_top.drop X.card).drop W₁ = b_sw' := by
        change (a_top.drop X.card).drop W₁ = a_top.drop (W₁ + X.card); rw [List.drop_drop, add_comm]
      have hd2 : b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + (∅ : Finset (Fin N)).card) = a_sw' := by
        rw [Finset.card_empty, add_zero]
      have hn := (nu_vertex_isolation ha_X_val hb_val hArr_x hK hKs₁ (X := ∅)
        (by rw [hd1]; omega) (by rw [hH_sw, hd2]; exact hlt)).1
      rw [hd1, hd2, hH_sw] at hn; omega
    · omega
  have hWD1_sw : layerW (shiftFam m n d S_sw 0) (D + 1) ≤ sumMax := by rw [hF_sw, layerW_image_swap]; exact hWD1_le
  have hbonus_sw_eq : bonus = e_const - layerW (shiftFam m n d S_sw 0) (D + 1) := by
    rw [hF_sw, layerW_image_swap]; exact hbonus_eq
  have hbonus_cg_sw : countGe b_sw' (D - 1) ≤ bonus := by
    rw [hbonus_sw_eq]
    exact gap2_k0_countGe_Dm1_le_bonus hD hb₁ ha₁ (by omega) hm hn hmem_sw hb_head ha_head hWD1_sw
      (fun hm3 => hm3_2e (by omega))
  have hcb1 : countGe b' 1 = b_top.length - (W₂ + X.card) := by rw [countGe_one_eq_length hb'_val, List.length_drop]
  have hcb_sw1 : countGe a_sw' 1 = b_top.length - W₂ := by
    rw [countGe_one_eq_length (isValidSeq_drop hb_val W₂ (by omega)), List.length_drop]
  have hW_comm : W₂ + W₁ + X.card = W₁ + W₂ + X.card := by omega
  have h123_sw : ∀ h ∈ Finset.Icc 1 3, 1 ≤ v h ∧ v h ≤ b₁ ∧ 1 ≤ u h ∧ u h ≤ a₁ ∧ v h + u h = h + 1 ∧
      layerW (shiftFam m n d S_sw 0) h - ((∑ K ∈ Ks₂, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) ≤
        countGe (b_top.drop (∑ K ∈ Ks₂, K.card / 2)) (v h) +
        countGe (a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) (u h) - 1 := by
    intro h hh; rw [hF_sw, layerW_image_swap, hKs_back]
    have t := h123 h hh
    have hv1 : v h = 1 := hv_all h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
    refine ⟨t.2.2.1, t.2.2.2.1, t.1, t.2.1, by omega, ?_⟩
    have hca : countGe a' (u h) = countGe a_top (u h) - W₁ := ns_countGe_drop_antitone ha_val.2.2 W₁ (u h)
    have hca_sw : countGe b_sw' (u h) = countGe a_top (u h) - (W₁ + X.card) := ns_countGe_drop_antitone ha_val.2.2 (W₁ + X.card) (u h)
    have t2 : layerW (shiftFam n m d S 0) h - (W₁ + W₂ + X.card) ≤ countGe a' (u h) + countGe b' (v h) - 1 := t.2.2.2.2.2
    rw [hv1] at t2 ⊢
    change layerW (shiftFam n m d S 0) h - (W₂ + W₁ + X.card) ≤ countGe a_sw' 1 + countGe b_sw' (u h) - 1
    rw [hW_comm, hcb_sw1, hca_sw]; rw [hcb1, hca] at t2; omega
  have h4D_sw : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ v h ∧ v h ≤ b₁ ∧ 1 ≤ u h ∧ u h ≤ a₁ ∧ v h + u h = h + 1 ∧
        layerW (shiftFam m n d S_sw 0) h - ((∑ K ∈ Ks₂, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) ≤
          countGe (b_top.drop (∑ K ∈ Ks₂, K.card / 2)) (v h) +
          countGe (a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) (u h) - 1) ∨
      (1 ≤ v h ∧ v h ≤ b₁ ∧ u h = 0 ∧ a₁ < h ∧
        layerW (shiftFam m n d S_sw 0) h - ((∑ K ∈ Ks₂, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) ≤
          countGe (b_top.drop (∑ K ∈ Ks₂, K.card / 2)) (v h) - 1) ∨
      (v h = 0 ∧ 1 ≤ u h ∧ u h ≤ a₁ ∧ b₁ < h ∧
        layerW (shiftFam m n d S_sw 0) h - ((∑ K ∈ Ks₂, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) ≤
          countGe (a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) (u h) - 1) := by
    intro h hh; rw [hF_sw, layerW_image_swap, hKs_back]
    have hv1 : v h = 1 := hv_all h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    rcases h4D h hh with t1 | t2 | t3
    · left; refine ⟨t1.2.2.1, t1.2.2.2.1, t1.1, t1.2.1, by omega, ?_⟩
      have hca : countGe a' (u h) = countGe a_top (u h) - W₁ := ns_countGe_drop_antitone ha_val.2.2 W₁ (u h)
      have hca_sw : countGe b_sw' (u h) = countGe a_top (u h) - (W₁ + X.card) := ns_countGe_drop_antitone ha_val.2.2 (W₁ + X.card) (u h)
      have t2' : layerW (shiftFam n m d S 0) h - (W₁ + W₂ + X.card) ≤ countGe a' (u h) + countGe b' (v h) - 1 := t1.2.2.2.2.2
      rw [hv1] at t2' ⊢
      change layerW (shiftFam n m d S 0) h - (W₂ + W₁ + X.card) ≤ countGe a_sw' 1 + countGe b_sw' (u h) - 1
      rw [hW_comm, hcb_sw1, hca_sw]; rw [hcb1, hca] at t2'; omega
    · omega
    · right; left; refine ⟨t3.2.1, t3.2.2.1, t3.1, t3.2.2.2.1, ?_⟩
      have t3' : layerW (shiftFam n m d S 0) h - (W₁ + W₂ + X.card) ≤ countGe b' (v h) - 1 := t3.2.2.2.2
      rw [hv1] at t3' ⊢
      change layerW (shiftFam n m d S 0) h - (W₂ + W₁ + X.card) ≤ countGe a_sw' 1 - 1
      rw [hW_comm, hcb_sw1]; rw [hcb1] at t3'; omega
  have hCb_D_sw : v D = 1 → u D = 0 → ∃ y ∈ S_sw,
      (m.drop y, n.drop (d - y)) ∈ shiftFam m n d S_sw 0 ∧
      1 ≤ countGe (n.drop (d - y)) D ∧
      layerW (shiftFam m n d S_sw 0) D = (m.drop y).length + countGe (n.drop (d - y)) D - 1 := by
    intro hvD huD
    obtain ⟨x, hxS, hmem_x, haxD, hWeq⟩ := hCa_D huD hvD
    refine ⟨d - x, Finset.mem_image.mpr ⟨x, hxS, rfl⟩, ?_, ?_, ?_⟩
    · rw [Nat.sub_sub_self (hS x hxS), hF_sw]; exact Finset.mem_image.mpr ⟨(n.drop x, m.drop (d - x)), hmem_x, rfl⟩
    · rw [Nat.sub_sub_self (hS x hxS)]; exact haxD
    · rw [Nat.sub_sub_self (hS x hxS), hF_sw, layerW_image_swap, hWeq, add_comm]
  have hres := k0_both_fit_Ma_max_oriented (bonus := bonus) hD hb₁ ha₁ (by omega) hb hb7 hm hn hS_sw hG_sw
    hdisj hcomp hbdry_le hbdry7 hbdry_deg hK hK_odd hK_bstar hKs₂ hH_deg hmem_sw hb_head ha_head
    (by change a_sw'.length ≤ w; exact hs_sw) (by rw [hKs_back]; exact ht_sw)
    (by change 2 ≤ a_sw'.length; exact hs_sw2) (by rw [hKs_back]; exact ht_sw2)
    (by rw [hKs_back]; exact hst_sw) (by rw [hKs_back]; exact hb_sw_fit)
    (by rw [hKs_back]; exact hSb_sw_e) (by rw [hKs_back]; exact hbonus_cg_sw)
    v u h123_sw h4D_sw hCb_D_sw hv_all
  dsimp only at hres
  rw [hF_sw, hKs_back] at hres
  have heq_sum : ∑ h ∈ Finset.Icc 1 D, (layerW ((shiftFam n m d S 0).image Prod.swap) h - (W₂ + W₁ + X.card)) =
      ∑ h ∈ Finset.Icc 1 D, (layerW (shiftFam n m d S 0) h - Δ') :=
    Finset.sum_congr rfl (fun h _ => by rw [layerW_image_swap, hW_comm])
  rw [heq_sum] at hres; exact hres

/-- Pure `Finset` helper: if `sup_{k ∈ Icc 1 M} (|Icc 1 D ∩ {1 ≤ u ≤ k}| - k) = D - 1`, then `∀ h ∈ Icc 1 D, u h = 1`. -/
private lemma k0_sup_eq_Dm1_implies_all_one {D M : ℕ} (hD : 2 ≤ D) (hM : 1 ≤ M) (u : ℕ → ℕ)
    (hsup : (Finset.Icc 1 M).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) = D - 1) :
    ∀ h ∈ Finset.Icc 1 D, u h = 1 := by
  set P : ℕ → ℕ := fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  obtain ⟨k0, hk0, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 M)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩ (fun k => P k - k)
  rw [hsup] at hkeq
  have hk01 := (Finset.mem_Icc.mp hk0).1
  have hPD : P k0 ≤ D := hcardD ▸ Finset.card_filter_le _ _
  have hk0_eq : k0 = 1 := by omega
  have hP1 : P 1 = D := by rw [hk0_eq] at hkeq; omega
  have hflt_eq : (Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1) = Finset.Icc 1 D :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcardD]; change D ≤ P 1; omega)
  intro h hh
  have hmem_f : h ∈ (Finset.Icc 1 D).filter (fun j => 1 ≤ u j ∧ u j ≤ 1) := hflt_eq.symm ▸ hh
  have := (Finset.mem_filter.mp hmem_f).2; omega

/-- Complete `Both Fit` closure for ALL `Ma, Mb` and ALL `w`! -/
private theorem k0_both_fit_all {N D w a₁ b₁ bstar bonus sumMax e_const : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hbonus : 1 ≤ bonus)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hWD1_le : layerW (shiftFam n m d S 0) (D + 1) ≤ sumMax)
    (hm3_2e : min a₁ b₁ = 3 → 2 * sumMax ≤ e_const)
    (hbonus_eq : bonus = e_const - layerW (shiftFam n m d S 0) (D + 1))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (hW1 : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (ha_lo : (∑ K ∈ Ks₁, K.card / 2) + X.card + 2 ≤ a_top.length)
    (ha_hi : a_top.length ≤ (∑ K ∈ Ks₁, K.card / 2) + w)
    (hb_lo : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card + 2 ≤ b_top.length)
    (hb_hi : b_top.length ≤ (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + w)
    (hst : w + 2 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (ha_fit : excessSum (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_fit : excessSum (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
        countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hCb_D : u D = 1 → v D = 0 → ∃ x ∈ S,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ countGe (m.drop (d - x)) D ∧
      layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)
    (hCa_D : u D = 0 → v D = 1 → ∃ x ∈ S,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ countGe (n.drop x) D ∧
      layerW (shiftFam n m d S 0) D = countGe (n.drop x) D + (m.drop (d - x)).length - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    ∑ h ∈ Finset.Icc 1 D, (layerW (shiftFam n m d S 0) h - Δ') ≤
      D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus := by
  intro W₁ W₂ Δ'
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
  change w + 2 ≤ a'.length + b'.length at hst
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change excessSum b' + 2 * b'.length ≤ K_star.card at hb_fit
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hs2 : 2 ≤ a'.length := by dsimp only [a']; rw [List.length_drop]; omega
  have ht2 : 2 ≤ b'.length := by dsimp only [b']; rw [List.length_drop]; omega
  have hs : a'.length ≤ w := by dsimp only [a']; rw [List.length_drop]; omega
  have ht : b'.length ≤ w := by dsimp only [b']; rw [List.length_drop]; omega
  have ha'_val := isValidSeq_drop ha_val W₁ (by omega)
  have hb'_val := isValidSeq_drop hb_val (W₂ + X.card) (by omega)
  have hnu_e : matchingNum H ≤ H.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
    rw [← hMcard, ← M.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact Finset.card_le_card (fun e he => by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hMle he)
  -- Unconditional `Sa + s + t ≤ 2 * w + 2 + e` and `Sb + s + t ≤ 2 * w + 2 + e`!
  have hSa_e : excessSum a' + 2 * a'.length + b'.length ≤ 2 * w + 2 + H.edgeSet.ncard := by
    by_cases hlt : matchingNum H < b'.length
    · have h := (nu_vertex_isolation ha_val hb_val (hG _ hmem) hK hKs₁ (X := X) (by change 1 ≤ a'.length; omega) hlt).1
      change excessSum a' + 2 * a'.length + b'.length ≤ K_star.card + 1 + matchingNum H at h; omega
    · omega
  have hSb_e : excessSum b' + 2 * b'.length + a'.length ≤ 2 * w + 2 + H.edgeSet.ncard := by
    by_cases hlt : matchingNum H < a'.length
    · set G_X := deleteVertsEdges G X
      set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
      have hKs₂ : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
      have hArr_sw : Arrows G_X (starForestL (b_top.drop X.card)) (starForestL a_top) :=
        arrows_swap (arrows_deleteVerts_drop hb_val (hG _ hmem) X)
      have hH_sw : deleteVertsEdges (delIntEdgesList G_X Ks) ∅ = H := delIntEdgesList_deleteVerts_eq G Ks X
      have hb_X_val := isValidSeq_drop hb_val X.card (by omega)
      have ha_drop_eq : (b_top.drop X.card).drop W₂ = b' := by
        change (b_top.drop X.card).drop W₂ = b_top.drop (W₂ + X.card); rw [List.drop_drop, add_comm]
      have hb_drop_eq : a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + (∅ : Finset (Fin N)).card) = a' := by
        rw [k0_sdiff_sdiff hKs₁, Finset.card_empty, add_zero]
      have h := (nu_vertex_isolation hb_X_val ha_val hArr_sw hK hKs₂ (X := ∅)
        (by rw [ha_drop_eq]; omega) (by rw [hH_sw, hb_drop_eq]; exact hlt)).1
      rw [ha_drop_eq, hb_drop_eq, hH_sw] at h; omega
    · omega
  -- Define `x, y` with `x 0 = 0, y 0 = 0` for Abel decomposition!
  set x : ℕ → ℕ := fun k => if k = 0 then 0 else countGe a' k
  set y : ℕ → ℕ := fun ℓ => if ℓ = 0 then 0 else countGe b' ℓ
  have hx1 : x 1 = a'.length := by dsimp only [x]; rw [if_neg (by decide)]; exact countGe_one_eq_length ha'_val
  have hy1 : y 1 = b'.length := by dsimp only [y]; rw [if_neg (by decide)]; exact countGe_one_eq_length hb'_val
  have ha'_le : ∀ z ∈ a', z ≤ a₁ := fun z hz => by
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hz)
    rw [← hEq, ← ha_head]
    exact isValidSeq_antitone ha_val (show (⟨0, isValidSeq_length_pos ha_val⟩ : Fin a_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hb'_le : ∀ z ∈ b', z ≤ b₁ := fun z hz => by
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hz)
    rw [← hEq, ← hb_head]
    exact isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k := fun k hk _ => by
    dsimp only [x]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_nat a' (by omega)
  have hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ := fun ℓ hℓ _ => by
    dsimp only [y]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_nat b' (by omega)
  have hx_gt : ∀ j, a₁ < j → x j = 0 := fun j hj => by
    dsimp only [x]; rw [if_neg (by omega), countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; have := ha'_le a'[i] (List.getElem_mem ..); have := (Finset.mem_filter.mp hi).2; omega
  have hy_gt : ∀ j, b₁ < j → y j = 0 := fun j hj => by
    dsimp only [y]; rw [if_neg (by omega), countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; have := hb'_le b'[i] (List.getElem_mem ..); have := (Finset.mem_filter.mp hi).2; omega
  have hSa_eq : ∑ k ∈ Finset.Icc 1 a₁, x k = excessSum a' + a'.length :=
    Eq.trans (Finset.sum_congr rfl (fun k hk => by dsimp only [x]; rw [if_neg (by have := (Finset.mem_Icc.mp hk).1; omega)]))
      (sum_countGe_Icc_eq_excess_add_len (fun z hz => ⟨ha'_val.2.1 z hz, ha'_le z hz⟩))
  have hSb_eq : ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ = excessSum b' + b'.length :=
    Eq.trans (Finset.sum_congr rfl (fun ℓ hℓ => by dsimp only [y]; rw [if_neg (by have := (Finset.mem_Icc.mp hℓ).1; omega)]))
      (sum_countGe_Icc_eq_excess_add_len (fun z hz => ⟨hb'_val.2.1 z hz, hb'_le z hz⟩))
  have huv_all : ∀ h ∈ Finset.Icc 1 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0) ∨ (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁) := fun h hh => by
    by_cases h3 : h ≤ 3
    · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
      exact Or.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
      · exact Or.inl ⟨t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨t2.1, t2.2.1, t2.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨t3.1, t3.2.1, t3.2.2.1⟩)
  have hf_le : ∀ h ∈ Finset.Icc 1 D, f h ≤ x (u h) + y (v h) - 1 := fun h hh => by
    by_cases h3 : h ≤ 3
    · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
      dsimp only [x, y]; rw [if_neg (by omega), if_neg (by omega)]; exact t.2.2.2.2.2
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
      · dsimp only [x, y]; rw [if_neg (by omega), if_neg (by omega)]; exact t1.2.2.2.2.2
      · dsimp only [x, y]; rw [if_neg (by omega), if_pos t2.2.2.1, add_zero]; exact t2.2.2.2.2
      · dsimp only [x, y]; rw [if_pos t3.1, if_neg (by omega), zero_add]; exact t3.2.2.2.2
  have hf1_pos : 1 ≤ f 1 := by
    dsimp only [f]; rw [hW1]
    have : a'.length = a_top.length - W₁ := List.length_drop ..
    have : b'.length = b_top.length - (W₂ + X.card) := List.length_drop ..
    omega
  -- Check if any layer has `f h₀ = 0`:
  by_cases hzero : ∃ h₀ ∈ Finset.Icc 1 D, f h₀ = 0
  · obtain ⟨h₀, hh₀, hf0⟩ := hzero
    obtain ⟨Ma', Mb', hMsum', hsum'⟩ := k0_zero_layer_abel hD ha₁ hb₁ u v huv_all f x y
      hx_ant rfl hx_gt hy_ant rfl hy_gt hf_le hf1_pos hh₀ hf0
    rw [hx1, hy1, hSa_eq, hSb_eq] at hsum'
    exact le_trans hsum' (k0_zero_layer_both_fit_arith hD hs ht hst ht2 hs2 hbonus
      (by omega) (by omega) (by omega) (by omega) hMsum')
  -- Now `∀ h ∈ Icc 1 D, 1 ≤ f h`!
  push Not at hzero
  have hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h := fun h hh => Nat.pos_of_ne_zero (hzero h hh)
  obtain ⟨hMsum, habel⟩ := k0m_grid_abel_decomp ha₁ hb₁ hab u v huv_all x y hx_ant rfl hx_gt hy_ant rfl hy_gt
  set Pa : ℕ → ℕ := fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  set Pb : ℕ → ℕ := fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  set Ma := (Finset.Icc 1 a₁).sup (fun k => Pa k - k)
  set Mb := (Finset.Icc 1 b₁).sup (fun ℓ => Pb ℓ - ℓ)
  change Ma + Mb ≤ D - 1 at hMsum
  have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  -- Case 1: `Ma ≤ D - 2 ∧ Mb ≤ D - 2` → `gap2_thm33_close`!
  by_cases hboth_le : Ma ≤ D - 2 ∧ Mb ≤ D - 2
  · have hsum_f : (∑ h ∈ Finset.Icc 1 D, f h) + D ≤ ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h)) := by
      calc (∑ h ∈ Finset.Icc 1 D, f h) + D = ∑ h ∈ Finset.Icc 1 D, (f h + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul, mul_one]
        _ ≤ ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h)) := Finset.sum_le_sum (fun h hh => by
            have := hf_le h hh; have := hall h hh; omega)
    have habel' : ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h)) ≤
        Ma * a'.length + Mb * b'.length + (excessSum a' + a'.length) + (excessSum b' + b'.length) := by
      rw [hx1, hy1, hSa_eq, hSb_eq] at habel; omega
    have hSa1 : (excessSum a' + a'.length) + a'.length ≤ 2 * w + 1 := by
      calc (excessSum a' + a'.length) + a'.length = excessSum a' + 2 * a'.length := by ring
        _ ≤ K_star.card := ha_fit
        _ = 2 * w + 1 := hK_odd
    have hSb1 : (excessSum b' + b'.length) + b'.length ≤ 2 * w + 1 := by
      calc (excessSum b' + b'.length) + b'.length = excessSum b' + 2 * b'.length := by ring
        _ ≤ K_star.card := hb_fit
        _ = 2 * w + 1 := hK_odd
    have hSa2 : (excessSum a' + a'.length) + a'.length + b'.length ≤ 2 * w + 2 + H.edgeSet.ncard := by
      calc (excessSum a' + a'.length) + a'.length + b'.length = excessSum a' + 2 * a'.length + b'.length := by ring
        _ ≤ 2 * w + 2 + H.edgeSet.ncard := hSa_e
    have hSb2 : (excessSum b' + b'.length) + a'.length + b'.length ≤ 2 * w + 2 + H.edgeSet.ncard := by
      calc (excessSum b' + b'.length) + a'.length + b'.length = excessSum b' + 2 * b'.length + a'.length := by ring
        _ ≤ 2 * w + 2 + H.edgeSet.ncard := hSb_e
    have hthm := gap2_thm33_close hD hs ht hst hSa1 hSb1 hSa2 hSb2 hboth_le.1 hboth_le.2 hMsum
    exact Nat.le_of_add_le_add_right (le_trans (le_trans hsum_f habel') (le_trans hthm (Nat.add_le_add_right (Nat.le_add_right _ bonus) D)))
  -- Case 2: `Ma = D - 1` → `k0_both_fit_Ma_max_oriented`!
  · by_cases hMa_max : Ma = D - 1
    · have hu_all := k0_sup_eq_Dm1_implies_all_one (le_trans (by decide) hD) (le_trans (by decide) ha₁) u hMa_max
      have hbonus_cg : countGe b' (D - 1) ≤ bonus := by
        rw [hbonus_eq]; exact gap2_k0_countGe_Dm1_le_bonus hD ha₁ hb₁ hab hn hm hmem ha_head hb_head hWD1_le hm3_2e
      exact k0_both_fit_Ma_max_oriented hD ha₁ hb₁ hab hb hb7 hn hm hS hG hdisj hcomp hbdry_le hbdry7 hbdry_deg
        hK hK_odd hK_bstar hKs₁ hH_deg hmem ha_head hb_head hs ht hs2 ht2 hst hb_fit hSb_e hbonus_cg
        u v h123 h4D hCb_D hu_all
    -- Case 3: `Mb = D - 1` → `k0_both_fit_Mb_max_swap`!
    · have hMb_max : Mb = D - 1 := by
        by_contra hne
        have h1 : Ma < D - 1 := Nat.lt_of_le_of_ne (le_trans (Nat.le_add_right Ma Mb) hMsum) hMa_max
        have h2 : Mb < D - 1 := Nat.lt_of_le_of_ne (le_trans (Nat.le_add_left Mb Ma) hMsum) hne
        exact hboth_le ⟨Nat.le_pred_of_lt h1, Nat.le_pred_of_lt h2⟩
      have hv_all := k0_sup_eq_Dm1_implies_all_one (le_trans (by decide) hD) (le_trans (by decide) hb₁) v hMb_max
      exact k0_both_fit_Mb_max_swap hD ha₁ hb₁ hab hb hb7 hn hm hS hG hdisj hcomp hbdry_le hbdry7 hbdry_deg
        hK hK_odd hK_bstar hKs₁ hH_deg hWD1_le hm3_2e hbonus_eq hmem ha_head hb_head ha_lo ha_hi hb_lo hb_hi hst
        ha_fit u v h123 h4D hCa_D hv_all

/-! ### 3. Master `k = 0` Case I Closure (`gap2_caseI_k0_of_extract` & `gap2_caseI_k0_or_caseII`) -/

/-- Helper: simple layer-grid extractor for `w ≤ D` (does not need `D + 1 ≤ w`!). -/
private lemma k0_simple_layer_grid {D a₁ b₁ : ℕ} (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (W₁ W₂ Xc : ℕ) :
    let Δ' := W₁ + W₂ + Xc
    let a' := a_top.drop W₁
    let b' := b_top.drop (W₂ + Xc)
    let f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
    ∃ u v : ℕ → ℕ,
      (∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∧
      (∀ h ∈ Finset.Icc 4 D,
        (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
          f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨
        (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe a' (u h) - 1) ∨
        (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' (v h) - 1)) ∧
      (u D = 1 → v D = 0 → ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) D ∧
        layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1) ∧
      (u D = 0 → v D = 1 → ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (n.drop x) D ∧
        layerW (shiftFam n m d S 0) D = countGe (n.drop x) D + (m.drop (d - x)).length - 1) := by
  intro Δ' a' b' f
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hcg_a' : ∀ k, countGe a' k = countGe a_top k - W₁ := fun k => ns_countGe_drop_antitone ha_val.2.2 W₁ k
  have hcg_b' : ∀ ℓ, countGe b' ℓ = countGe b_top ℓ - (W₂ + Xc) := fun ℓ => ns_countGe_drop_antitone hb_val.2.2 (W₂ + Xc) ℓ
  have hcases := (shiftFam_k0_layer_cases ha₁ hb₁ hab hn hm hS hmem ha_head hb_head).2
  have hex : ∀ h : ℕ, ∃ p : ℕ × ℕ,
      (h ∈ Finset.Icc 1 3 → 1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ p.1 + p.2 = h + 1 ∧
        f h ≤ countGe a' p.1 + countGe b' p.2 - 1) ∧
      (h ∈ Finset.Icc 4 D →
        (1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ p.1 + p.2 = h + 1 ∧
          f h ≤ countGe a' p.1 + countGe b' p.2 - 1) ∨
        (1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ p.2 = 0 ∧ b₁ < h ∧ f h ≤ countGe a' p.1 - 1 ∧
          (h = D → p.1 = 1 → ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
            1 ≤ countGe (m.drop (d - x)) D ∧
            layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)) ∨
        (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' p.2 - 1 ∧
          (h = D → p.2 = 1 → ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
            1 ≤ countGe (n.drop x) D ∧
            layerW (shiftFam n m d S 0) D = countGe (n.drop x) D + (m.drop (d - x)).length - 1))) := by
    intro h
    by_cases hh : h ∈ Finset.Icc 1 D
    · have hhD : h ≤ D := (Finset.mem_Icc.mp hh).2
      rcases hcases h hh with ⟨u0, v0, hu1, hua, hv1, hvb, hsum, hWeq⟩ |
        ⟨x, hxS, u0, v0, hmem_x, hbh, hu1, hv1, hvb, hsum, _, hbxv, hWeq, hWle, _⟩ |
        ⟨x, hxS, u0, v0, hmem_x, hah, hu1, hv1, hua, hsum, haxu, _, hWeq, hWle, _⟩
      · refine ⟨(u0, v0), fun _ => ⟨hu1, hua, hv1, hvb, hsum, by have := hcg_a' u0; have := hcg_b' v0; dsimp only [f]; omega⟩,
          fun _ => Or.inl ⟨hu1, hua, hv1, hvb, hsum, by have := hcg_a' u0; have := hcg_b' v0; dsimp only [f]; omega⟩⟩
      · refine ⟨(u0, 0), fun h13 => absurd (Finset.mem_Icc.mp h13).2 (by omega), fun _ => Or.inr (Or.inl ?_)⟩
        refine ⟨hu1, by omega, rfl, hbh, by have := hcg_a' u0; dsimp only [f]; omega, fun hDeq hu_eq1 => ?_⟩
        dsimp only at hu_eq1; rw [hDeq, hu_eq1] at hsum hWeq
        have hvD : v0 = D := by omega
        rw [hvD] at hWeq hbxv
        rw [countGe_one_eq_length (hF_val _ hmem_x).1] at hWeq
        exact ⟨x, hxS, hmem_x, hbxv, hWeq⟩
      · refine ⟨(0, v0), fun h13 => absurd (Finset.mem_Icc.mp h13).2 (by omega), fun _ => Or.inr (Or.inr ?_)⟩
        refine ⟨rfl, hv1, by omega, hah, by have := hcg_b' v0; dsimp only [f]; omega, fun hDeq hv_eq1 => ?_⟩
        dsimp only at hv_eq1; rw [hDeq, hv_eq1] at hsum hWeq
        have huD : u0 = D := by omega
        rw [huD] at hWeq haxu
        rw [countGe_one_eq_length (hF_val _ hmem_x).2] at hWeq
        exact ⟨x, hxS, hmem_x, haxu, hWeq⟩
    · exact ⟨(0, 0), fun h13 => absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h13).1, by have := (Finset.mem_Icc.mp h13).2; omega⟩) hh,
        fun h4D => absurd (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h4D).1; omega, (Finset.mem_Icc.mp h4D).2⟩) hh⟩
  choose uv huv using hex
  refine ⟨fun h => (uv h).1, fun h => (uv h).2, fun h hh => (huv h).1 hh,
    fun h hh => (huv h).2 hh |>.imp id (fun h2 => h2.imp (fun c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1⟩)
      (fun c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1⟩)),
    fun hu1 hv0 => ?_, fun hu0 hv1 => ?_⟩
  · dsimp only at hu1 hv0
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.2.2.1; omega
    · exact h2.2.2.2.2.2 rfl hu1
    · have := h3.1; omega
  · dsimp only at hu0 hv1
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.1; omega
    · have := h2.1; omega
    · exact h3.2.2.2.2.2 rfl hv1

/-- Helper closing any `(u, v)` grid under `(EB1)` when `w ≤ D`, `∃ h₀, f h₀ = 0`, or `Ma + Mb ≤ D - 2`. -/
private theorem k0_eb1_close_grid {D w a₁ b₁ e bonus : ℕ} (hD : 5 ≤ D)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2) (hbonus : 1 ≤ bonus)
    {a' b' : List ℕ} (ha'_val : IsValidSeq a') (hb'_val : IsValidSeq b')
    (ha'_le : ∀ z ∈ a', z ≤ a₁) (hb'_le : ∀ z ∈ b', z ≤ b₁)
    (hs : a'.length ≤ w) (ht : b'.length ≤ w)
    (f u v : ℕ → ℕ) (hf1_pos : 1 ≤ f 1)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe a' (u h) + countGe b' (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe a' (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' (v h) - 1))
    (heb1 : (excessSum a' + a'.length) + (excessSum b' + b'.length) ≤ 2 * w + 1 + e)
    (hcond : w ≤ D ∨ (∃ h₀ ∈ Finset.Icc 1 D, f h₀ = 0) ∨
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) ≤ D - 2) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + e + bonus := by
  set x : ℕ → ℕ := fun k => if k = 0 then 0 else countGe a' k
  set y : ℕ → ℕ := fun ℓ => if ℓ = 0 then 0 else countGe b' ℓ
  have hx1 : x 1 = a'.length := by dsimp only [x]; rw [if_neg (by decide)]; exact countGe_one_eq_length ha'_val
  have hy1 : y 1 = b'.length := by dsimp only [y]; rw [if_neg (by decide)]; exact countGe_one_eq_length hb'_val
  have hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k := fun k hk _ => by
    dsimp only [x]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_nat a' (by omega)
  have hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ := fun ℓ hℓ _ => by
    dsimp only [y]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_nat b' (by omega)
  have hx_gt : ∀ j, a₁ < j → x j = 0 := fun j hj => by
    dsimp only [x]; rw [if_neg (by omega), countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; have := ha'_le a'[i] (List.getElem_mem ..); have := (Finset.mem_filter.mp hi).2; omega
  have hy_gt : ∀ j, b₁ < j → y j = 0 := fun j hj => by
    dsimp only [y]; rw [if_neg (by omega), countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; have := hb'_le b'[i] (List.getElem_mem ..); have := (Finset.mem_filter.mp hi).2; omega
  have hSx : ∑ k ∈ Finset.Icc 1 a₁, x k = excessSum a' + a'.length :=
    Eq.trans (Finset.sum_congr rfl (fun k hk => by dsimp only [x]; rw [if_neg (by have := (Finset.mem_Icc.mp hk).1; omega)]))
      (sum_countGe_Icc_eq_excess_add_len (fun z hz => ⟨ha'_val.2.1 z hz, ha'_le z hz⟩))
  have hSy : ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ = excessSum b' + b'.length :=
    Eq.trans (Finset.sum_congr rfl (fun ℓ hℓ => by dsimp only [y]; rw [if_neg (by have := (Finset.mem_Icc.mp hℓ).1; omega)]))
      (sum_countGe_Icc_eq_excess_add_len (fun z hz => ⟨hb'_val.2.1 z hz, hb'_le z hz⟩))
  have huv_all : ∀ h ∈ Finset.Icc 1 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0) ∨ (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁) := fun h hh => by
    by_cases h3 : h ≤ 3
    · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
      exact Or.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
      · exact Or.inl ⟨t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨t2.1, t2.2.1, t2.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨t3.1, t3.2.1, t3.2.2.1⟩)
  have hf_le : ∀ h ∈ Finset.Icc 1 D, f h ≤ x (u h) + y (v h) - 1 := fun h hh => by
    by_cases h3 : h ≤ 3
    · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
      dsimp only [x, y]; rw [if_neg (by omega), if_neg (by omega)]; exact t.2.2.2.2.2
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
      · dsimp only [x, y]; rw [if_neg (by omega), if_neg (by omega)]; exact t1.2.2.2.2.2
      · dsimp only [x, y]; rw [if_neg (by omega), if_pos t2.2.2.1, add_zero]; exact t2.2.2.2.2
      · dsimp only [x, y]; rw [if_pos t3.1, if_neg (by omega), zero_add]; exact t3.2.2.2.2
  by_cases hzero : ∃ h₀ ∈ Finset.Icc 1 D, f h₀ = 0
  · obtain ⟨h₀, hh₀, hf0⟩ := hzero
    obtain ⟨Ma', Mb', hMsum', hsum'⟩ := k0_zero_layer_abel hD ha₁ hb₁ u v huv_all f x y
      hx_ant rfl hx_gt hy_ant rfl hy_gt hf_le hf1_pos hh₀ hf0
    rw [hx1, hy1, hSx, hSy] at hsum'
    have hMt : Ma' * a'.length + Mb' * b'.length ≤ (D - 2) * w := by
      calc Ma' * a'.length + Mb' * b'.length ≤ Ma' * w + Mb' * w :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
        _ = (Ma' + Mb') * w := (Nat.add_mul _ _ _).symm
        _ ≤ (D - 2) * w := Nat.mul_le_mul_right w hMsum'
    have hDw : (D - 2) * w + 2 * w = D * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  · push Not at hzero
    have hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h := fun h hh => Nat.pos_of_ne_zero (hzero h hh)
    obtain ⟨hMsum, habel⟩ := k0m_grid_abel_decomp ha₁ hb₁ hab u v huv_all x y hx_ant rfl hx_gt hy_ant rfl hy_gt
    have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
    have hsum_f : (∑ h ∈ Finset.Icc 1 D, f h) + D ≤ ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h)) := by
      calc (∑ h ∈ Finset.Icc 1 D, f h) + D = ∑ h ∈ Finset.Icc 1 D, (f h + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul, mul_one]
        _ ≤ ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h)) := Finset.sum_le_sum (fun h hh => by
            have := hf_le h hh; have := hall h hh; omega)
    set Ma := (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
    set Mb := (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ)
    have habel' : ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h)) ≤
        Ma * a'.length + Mb * b'.length + (excessSum a' + a'.length) + (excessSum b' + b'.length) := by
      rw [hx1, hy1, hSx, hSy] at habel
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) habel)
    have hcase : Ma + Mb ≤ D - 2 ∨ (Ma + Mb ≤ D - 1 ∧ w ≤ D) := by
      rcases hcond with hwD | hz | hle2
      · exact Or.inr ⟨hMsum, hwD⟩
      · obtain ⟨h₀, hh₀, hf0⟩ := hz; exact absurd hf0 (hzero h₀ hh₀)
      · exact Or.inl hle2
    have hcl := gap2_eb1_close (by omega) hs ht hbonus heb1 hcase
    exact Nat.le_of_add_le_add_right (le_trans (le_trans hsum_f habel') hcl)

/-- Vertex-deletion swap wrapper for `b'`-fits / `a'`-not-fit calling `gap2_k0_one_fits_close`. -/
private theorem k0_one_fits_swap_close {N D w a₁ b₁ bstar bonus : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hbonus : 1 ≤ bonus)
    {a_top b_top : List ℕ} (ha_val : IsValidSeq a_top) (hb_val : IsValidSeq b_top)
    (hArr : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hb_lo : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card + 2 ≤ b_top.length)
    (ha'_le : ∀ z ∈ a_top.drop (∑ K ∈ Ks₁, K.card / 2), z ≤ a₁)
    (hb'_le : ∀ z ∈ b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), z ≤ b₁)
    (hs : (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs2 : 2 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht2 : 2 ≤ (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu_lt : min (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_not : K_star.card < excessSum (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb_fit : excessSum (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (heb1 : (∑ k ∈ Finset.Icc 1 a₁, countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) k) +
      (∑ ℓ ∈ Finset.Icc 1 b₁, countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) ℓ) ≤
      2 * w + 1 + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (f u v : ℕ → ℕ)
    (hf2_21 : 1 ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length - 1 ≤ f 2)
    (hf2_12 : 1 ≤ countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 2)
    (hf3_22 : 1 ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h)
    (hD_1D_Cb : u D = 1 → v D = 0 → 1 ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      f D ≤ ((a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length - countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2) + (w - 2) / 3)
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3)
    (hMsum : (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard + bonus := by
  set G_X := deleteVertsEdges G X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hKs₂ : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hKs_back : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := k0_sdiff_sdiff hKs₁
  have hArr_sw : Arrows G_X (starForestL (b_top.drop X.card)) (starForestL a_top) :=
    arrows_swap (arrows_deleteVerts_drop hb_val hArr X)
  have hH_sw : deleteVertsEdges (delIntEdgesList G_X Ks) ∅ = H := delIntEdgesList_deleteVerts_eq G Ks X
  have hb_X_val := isValidSeq_drop hb_val X.card (by omega)
  have hd1 : (b_top.drop X.card).drop W₂ = b' := by
    change (b_top.drop X.card).drop W₂ = b_top.drop (W₂ + X.card); rw [List.drop_drop, add_comm]
  have hd2 : a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + (∅ : Finset (Fin N)).card) = a' := by
    rw [hKs_back, Finset.card_empty, add_zero]
  have hK_bdry_sw : ∑ v ∈ K_star, (delIntEdgesList G_X Ks).degree v ≤ bstar :=
    le_trans (delIntEdgesList_deleteVerts_deg_le G Ks X K_star) hK_bdry
  have hres := gap2_k0_one_fits_close hD hw hb₁ ha₁ (by rw [add_comm]; exact hab) hb hb7
    (fun hm => hb3 (by rw [min_comm]; exact hm)) hbonus
    hb_X_val ha_val hArr_sw hK hK_odd hKs₂ hK_bdry_sw
    (by rw [hd1]; exact hb'_le) (by rw [hd2]; exact ha'_le)
    (by rw [hd1]; exact ht) (by rw [hd2]; exact hs)
    (by rw [hd1]; exact le_trans (by decide) ht2) (by rw [hd2]; exact le_trans (by decide) hs2)
    (by rw [hd1, hd2, hH_sw, min_comm]; exact hnu_lt)
    (by rw [hd1]; exact hb_fit) (by rw [hd2]; exact ha_not)
    (by rw [hd1, hd2, hH_sw, add_comm]; exact heb1)
    f v u
    (by rw [hd1, hd2]; intro hy2; rw [add_comm]; exact hf2_12 hy2)
    (by rw [hd1, hd2]; intro hx2; rw [add_comm]; exact hf2_21 hx2)
    (by rw [hd1, hd2]; intro hy2 hx2; rw [add_comm]; exact hf3_22 hx2 hy2)
    (fun h hh => by rw [hd1, hd2]; have t := h123 h hh; exact ⟨t.2.2.1, t.2.2.2.1, t.1, t.2.1, by omega, by rw [add_comm]; exact t.2.2.2.2.2⟩)
    (fun h hh => by
      rw [hd1, hd2]
      rcases h4D h hh with t1 | t2 | t3
      · exact Or.inl ⟨t1.2.2.1, t1.2.2.2.1, t1.1, t1.2.1, by omega, by rw [add_comm]; exact t1.2.2.2.2.2⟩
      · exact Or.inr (Or.inr ⟨t2.2.2.1, t2.1, t2.2.1, t2.2.2.2.1, t2.2.2.2.2⟩)
      · exact Or.inr (Or.inl ⟨t3.2.1, t3.2.2.1, t3.1, t3.2.2.2.1, t3.2.2.2.2⟩))
    hall
    (by rw [hd1]; intro hv1 hu0 hy2; exact hD_1D_Ca hu0 hv1 hy2)
    (by rw [hd2]; intro hv0 hu1 hx2; exact hD_1D_Cb hu1 hv0 hx2)
    (by rw [add_comm]; exact hMsum)
  rw [hH_sw] at hres; exact hres

/-- **Case I (`k = 0`) Master Closure Given Extracted `(Ks, X)` with `1 ∈ T`**:
Unconditionally proves `targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard`! -/
theorem gap2_caseI_k0_of_extract {N D a₁ b₁ : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)}
    (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_m3 : ∀ K ∈ Ks, min a₁ b₁ = 3 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (hw_eq_sum : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum)
    (hWD1_le : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum)
    (hsum_bd : (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hm3_2e : min a₁ b₁ = 3 → 2 * (Ks.map (fun K => max 1 (bdryDef G D K))).sum ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1T : ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1 < layerW (shiftFam n m d S 0) 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set sumMax := (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  set bonus := e_const - layerW F (D + 1)
  have hKs_pos : 1 ≤ Ks.length := List.length_pos_iff.mpr hKne
  have hbonus_pos : 1 ≤ bonus := by omega
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hW1 : layerW F 1 = a_top.length + b_top.length - 1 :=
    (shiftFam_k0_layer_cases ha₁ hb₁ hab hn hm hS hmem ha_head hb_head).1
  obtain ⟨K_star, hK, Ks₁, hKs₁, hW_sum, _hw_ge, ha_lo, ha_hi, hb_lo, hb_hi, hst⟩ :=
    gap2_k0_gap_split_of_one_in_T hn hm hS hnd X hmem hW1 h1T
  set w := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set Δ' := W₁ + W₂ + X.card
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set f : ℕ → ℕ := fun h => layerW F h - Δ'
  set bstar := bdryDef G D K_star
  have hK_odd : K_star.card = 2 * w + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK); omega
  have hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar := hbdry_deg K_star hK
  have hb3_K : 3 * bstar ≤ D - 1 := hbdry3 K_star hK
  have hb7_K : D ≤ 7 → bstar ≤ 1 := hbdry7 K_star hK
  have hbm3_K : min a₁ b₁ = 3 → bstar ≤ 1 := hbdry_m3 K_star hK
  have hs2 : 2 ≤ a'.length := by dsimp only [a']; rw [List.length_drop]; omega
  have ht2 : 2 ≤ b'.length := by dsimp only [b']; rw [List.length_drop]; omega
  have hs : a'.length ≤ w := by dsimp only [a']; rw [List.length_drop]; omega
  have ht : b'.length ≤ w := by dsimp only [b']; rw [List.length_drop]; omega
  have ha'_val := isValidSeq_drop ha_val W₁ (by omega)
  have hb'_val := isValidSeq_drop hb_val (W₂ + X.card) (by omega)
  have ha'_le : ∀ z ∈ a', z ≤ a₁ := fun z hz => by
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hz)
    rw [← hEq, ← ha_head]
    exact isValidSeq_antitone ha_val (show (⟨0, isValidSeq_length_pos ha_val⟩ : Fin a_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hb'_le : ∀ z ∈ b', z ≤ b₁ := fun z hz => by
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hz)
    rw [← hEq, ← hb_head]
    exact isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hSa_eq : ∑ k ∈ Finset.Icc 1 a₁, countGe a' k = excessSum a' + a'.length :=
    sum_countGe_Icc_eq_excess_add_len (fun z hz => ⟨ha'_val.2.1 z hz, ha'_le z hz⟩)
  have hSb_eq : ∑ ℓ ∈ Finset.Icc 1 b₁, countGe b' ℓ = excessSum b' + b'.length :=
    sum_countGe_Icc_eq_excess_add_len (fun z hz => ⟨hb'_val.2.1 z hz, hb'_le z hz⟩)
  -- Reduce to proving `∑ h ∈ Icc 1 D, f h ≤ D * w + H.edgeSet.ncard + bonus`!
  refine k0_target_of_f_sum (w := w) (Δ' := Δ') hF_val hell (by rw [← hw_eq_sum]; dsimp only [Δ', w]; omega)
    he_del he_X (by omega) ?_
  change ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard + bonus
  -- `(EB1)` or `Both Fit` via both orientations of `eb1_or_both_fit`!
  have heb1_or_bf : (excessSum a' + a'.length) + (excessSum b' + b'.length) ≤ 2 * w + 1 + H.edgeSet.ncard ∨
      (excessSum a' + 2 * a'.length ≤ K_star.card ∧ excessSum b' + 2 * b'.length ≤ K_star.card) := by
    have h1 := eb1_or_both_fit ha_val hb_val (hG _ hmem) hK hKs₁ (X := X) (le_trans (by decide) ht2)
    change (H.edgeSet.ncard < excessSum b' + b'.length - 1 → excessSum a' + 2 * a'.length ≤ K_star.card) ∧
      (excessSum b' + b'.length - 1 ≤ H.edgeSet.ncard →
        (excessSum a' + a'.length) + (excessSum b' + b'.length) ≤ 2 * (K_star.card / 2) + 1 + H.edgeSet.ncard) at h1
    by_cases he_b : excessSum b' + b'.length - 1 ≤ H.edgeSet.ncard
    · left; have := h1.2 he_b; omega
    · set G_X := deleteVertsEdges G X
      set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
      have hKs₂ : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
      have hArr_sw : Arrows G_X (starForestL (b_top.drop X.card)) (starForestL a_top) :=
        arrows_swap (arrows_deleteVerts_drop hb_val (hG _ hmem) X)
      have hH_sw : deleteVertsEdges (delIntEdgesList G_X Ks) ∅ = H := delIntEdgesList_deleteVerts_eq G Ks X
      have hb_X_val := isValidSeq_drop hb_val X.card (by omega)
      have hd1 : (b_top.drop X.card).drop W₂ = b' := by
        change (b_top.drop X.card).drop W₂ = b_top.drop (W₂ + X.card); rw [List.drop_drop, add_comm]
      have hd2 : a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + (∅ : Finset (Fin N)).card) = a' := by
        rw [k0_sdiff_sdiff hKs₁, Finset.card_empty, add_zero]
      have h2 := eb1_or_both_fit hb_X_val ha_val hArr_sw hK hKs₂ (X := ∅) (by rw [hd2]; exact le_trans (by decide) hs2)
      dsimp only at h2; rw [hd1, hd2, hH_sw] at h2
      by_cases he_a : excessSum a' + a'.length - 1 ≤ H.edgeSet.ncard
      · left; have := h2.2 he_a; omega
      · right; exact ⟨h1.1 (by omega), h2.1 (by omega)⟩
  have hf1_pos : 1 ≤ f 1 := by
    dsimp only [f]; rw [hW1]
    have : a'.length = a_top.length - W₁ := List.length_drop ..
    have : b'.length = b_top.length - (W₂ + X.card) := List.length_drop ..
    omega
  -- First discharge `w ≤ D`!
  by_cases hwD : w ≤ D
  · obtain ⟨u, v, h123, h4D, hCb_D, hCa_D⟩ := k0_simple_layer_grid ha₁ hb₁ hab hn hm hS hmem ha_head hb_head W₁ W₂ X.card
    rcases heb1_or_bf with heb1 | ⟨ha_fit, hb_fit⟩
    · exact k0_eb1_close_grid hD ha₁ hb₁ hab hbonus_pos ha'_val hb'_val ha'_le hb'_le hs ht f u v hf1_pos
        h123 h4D heb1 (Or.inl hwD)
    · exact k0_both_fit_all hD ha₁ hb₁ hab hb3_K hb7_K hbonus_pos hn hm hS hG hdisj hcomp hbdry3 hbdry7 hbdry_deg
        hK hK_odd rfl hKs₁ hH_deg hWD1_le hm3_2e rfl hmem ha_head hb_head hW1 ha_lo ha_hi hb_lo hb_hi hst
        ha_fit hb_fit u v h123 h4D hCb_D hCa_D
  -- Now `D + 1 ≤ w`! Build the full `k = 0` layer grid (including `hD_1D_Cb` & `hD_1D_Ca`)!
  push Not at hwD
  have hw : D + 1 ≤ w := by omega
  obtain ⟨u, v, hf2_21, hf2_12, hf3_22, h123, h4D, hD_1D_Cb, hD_1D_Ca, _hCb_D⟩ :=
    gap2_k0_build_layer_grid hD hw ha₁ hb₁ hab hn hm hS hG hnd hdisj hcomp hbdry3 hbdry_deg
      hK rfl hKs₁ hH_deg hWD1_le hmem ha_head hb_head (le_trans (by decide) hs2) (le_trans (by decide) ht2)
  have hboth_close : excessSum a' + 2 * a'.length ≤ K_star.card → excessSum b' + 2 * b'.length ≤ K_star.card →
      ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard + bonus := fun ha_fit hb_fit => by
    obtain ⟨u0, v0, h123_0, h4D_0, hCb_D0, hCa_D0⟩ :=
      k0_simple_layer_grid ha₁ hb₁ hab hn hm hS hmem ha_head hb_head W₁ W₂ X.card
    exact k0_both_fit_all hD ha₁ hb₁ hab hb3_K hb7_K hbonus_pos hn hm hS hG hdisj hcomp hbdry3 hbdry7 hbdry_deg
      hK hK_odd rfl hKs₁ hH_deg hWD1_le hm3_2e rfl hmem ha_head hb_head hW1 ha_lo ha_hi hb_lo hb_hi hst
      ha_fit hb_fit u0 v0 h123_0 h4D_0 hCb_D0 hCa_D0
  -- Dispatch `(EB1)` failure → `Both Fit`:
  rcases heb1_or_bf with heb1 | ⟨ha_fit, hb_fit⟩
  swap
  · exact hboth_close ha_fit hb_fit
  -- Dispatch `∃ h₀, f h₀ = 0`:
  by_cases hzero : ∃ h₀ ∈ Finset.Icc 1 D, f h₀ = 0
  · exact k0_eb1_close_grid hD ha₁ hb₁ hab hbonus_pos ha'_val hb'_val ha'_le hb'_le hs ht f u v hf1_pos
      h123 h4D heb1 (Or.inr (Or.inl hzero))
  push Not at hzero
  have hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h := fun h hh => Nat.pos_of_ne_zero (hzero h hh)
  -- Dispatch `Ma + Mb ≤ D - 2`:
  set Ma := (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
  set Mb := (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ)
  by_cases hMle2 : Ma + Mb ≤ D - 2
  · exact k0_eb1_close_grid hD ha₁ hb₁ hab hbonus_pos ha'_val hb'_val ha'_le hb'_le hs ht f u v hf1_pos
      h123 h4D heb1 (Or.inr (Or.inr hMle2))
  have hMsum_le : Ma + Mb ≤ D - 1 := by
    have huv_all : ∀ h ∈ Finset.Icc 1 D,
        (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1) ∨
        (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0) ∨ (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁) := fun h hh => by
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)
        exact Or.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
        · exact Or.inl ⟨t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.1⟩
        · exact Or.inr (Or.inl ⟨t2.1, t2.2.1, t2.2.2.1⟩)
        · exact Or.inr (Or.inr ⟨t3.1, t3.2.1, t3.2.2.1⟩)
    exact (k0m_grid_abel_decomp ha₁ hb₁ hab u v huv_all (fun _ => 0) (fun _ => 0)
      (fun _ _ _ => le_rfl) rfl (fun _ _ => rfl) (fun _ _ _ => le_rfl) rfl (fun _ _ => rfl)).1
  have hMsum : Ma + Mb = D - 1 := le_antisymm hMsum_le (Nat.le_of_pred_lt (Nat.lt_of_not_ge hMle2))
  -- Dispatch `ν(H) < min s' t'` → `Both Fit` via `nu_vertex_isolation`!
  by_cases hnu_lt : matchingNum H < min a'.length b'.length
  · have ha_fit : excessSum a' + 2 * a'.length ≤ K_star.card :=
      (nu_vertex_isolation ha_val hb_val (hG _ hmem) hK hKs₁ (X := X)
        (le_trans (by decide) hs2) (lt_of_lt_of_le hnu_lt (min_le_right _ _))).2
    have hb_fit : excessSum b' + 2 * b'.length ≤ K_star.card := by
      set G_X := deleteVertsEdges G X
      set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
      have hKs₂ : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
      have hArr_sw : Arrows G_X (starForestL (b_top.drop X.card)) (starForestL a_top) :=
        arrows_swap (arrows_deleteVerts_drop hb_val (hG _ hmem) X)
      have hH_sw : deleteVertsEdges (delIntEdgesList G_X Ks) ∅ = H := delIntEdgesList_deleteVerts_eq G Ks X
      have hb_X_val := isValidSeq_drop hb_val X.card (by omega)
      have hd1 : (b_top.drop X.card).drop W₂ = b' := by
        change (b_top.drop X.card).drop W₂ = b_top.drop (W₂ + X.card); rw [List.drop_drop, add_comm]
      have hd2 : a_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + (∅ : Finset (Fin N)).card) = a' := by
        rw [k0_sdiff_sdiff hKs₁, Finset.card_empty, add_zero]
      have h := (nu_vertex_isolation hb_X_val ha_val hArr_sw hK hKs₂ (X := ∅)
        (by rw [hd1]; exact le_trans (by decide) ht2)
        (by rw [hH_sw, hd2]; exact lt_of_lt_of_le hnu_lt (min_le_left _ _))).2
      rwa [hd1] at h
    exact hboth_close ha_fit hb_fit
  push Not at hnu_lt
  -- Final 4-way fit split (`Both Fit`, `a'`-fits, `b'`-fits via Vertex-Deletion Swap, `Neither Fits`)!
  by_cases ha_fit : excessSum a' + 2 * a'.length ≤ K_star.card
  · by_cases hb_fit : excessSum b' + 2 * b'.length ≤ K_star.card
    · exact hboth_close ha_fit hb_fit
    · push Not at hb_fit
      exact gap2_k0_one_fits_close hD hw ha₁ hb₁ hab hb3_K hb7_K hbm3_K hbonus_pos
        ha_val hb_val (hG _ hmem) hK hK_odd hKs₁ hK_bdry ha'_le hb'_le hs ht
        (le_trans (by decide) hs2) (le_trans (by decide) ht2)
        hnu_lt ha_fit hb_fit (by rw [hSa_eq, hSb_eq]; exact heb1)
        f u v hf2_21 hf2_12 hf3_22 h123 h4D hall hD_1D_Cb hD_1D_Ca hMsum
  · push Not at ha_fit
    by_cases hb_fit : excessSum b' + 2 * b'.length ≤ K_star.card
    · exact k0_one_fits_swap_close hD hw ha₁ hb₁ hab hb3_K hb7_K hbm3_K hbonus_pos
        ha_val hb_val (hG _ hmem) hK hK_odd hKs₁ hK_bdry hb_lo ha'_le hb'_le hs ht hs2 ht2
        hnu_lt ha_fit hb_fit (by rw [hSa_eq, hSb_eq]; exact heb1)
        f u v hf2_21 hf2_12 hf3_22 h123 h4D hall hD_1D_Cb hD_1D_Ca hMsum
    · -- `Neither Fits` → `gap2_k0_neither_fits_close`!
      push Not at hb_fit
      have hx2_pos : 1 ≤ countGe a' 2 := by
        by_contra h0; push Not at h0
        have hex0 : excessSum a' = 0 := by
          unfold excessSum; refine Finset.sum_eq_zero (fun i _ => ?_)
          have hlt : a'[i] < 2 := by
            by_contra hge; push Not at hge
            have : 1 ≤ countGe a' 2 := by
              rw [countGe_eq_card_fin]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
            omega
          omega
        omega
      have hy2_pos : 1 ≤ countGe b' 2 := by
        by_contra h0; push Not at h0
        have hex0 : excessSum b' = 0 := by
          unfold excessSum; refine Finset.sum_eq_zero (fun i _ => ?_)
          have hlt : b'[i] < 2 := by
            by_contra hge; push Not at hge
            have : 1 ≤ countGe b' 2 := by
              rw [countGe_eq_card_fin]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
            omega
          omega
        omega
      have hnf := gap2_k0_neither_fits_close hD hw ha₁ hb₁ hab hb3_K hb7_K hbm3_K
        ha_val hb_val (hG _ hmem) hK hK_odd hKs₁ hK_bdry hs ht
        (le_trans (by decide) hs2) (le_trans (by decide) ht2)
        hnu_lt ha_fit hb_fit f u v (hf3_22 hx2_pos hy2_pos) h123
        (fun h hh => (h4D h hh).imp id (fun h2 => h2.imp (fun c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.2⟩)
          (fun c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.2⟩)))
        hD_1D_Cb hD_1D_Ca
      exact le_trans hnf (Nat.le_add_right _ _)

section
variable {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha3 : 3 ≤ a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1))
    (hb3 : 3 ≤ b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2))
    (hsum : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) +
      b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = D + 2)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤
      tauAB G (a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) - 1)
              (b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) - 1))
include hD hdeg hn hm hS hG hell hmem ha3 hb3 hsum hWtop

/-- Case I closes, or the same extraction passes to Case 0 and Case II with layer one untrapped. -/
theorem gap2_caseI_k0_or_untrapped :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard ∨
    ∃ e : Branch1Extraction G D
        (a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1))
        (b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2)),
      let Δ := (e.Ks.map (fun K => K.card / 2)).sum + e.X.card
      layerW (shiftFam n m d S 0) 1 ≤
        Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet e.Ks e.X)) 0) 1 := by
  have hv := isValidFam_shiftFam hn hm d S 0 _ hmem
  obtain ⟨e⟩ := exists_branch1Extraction hD hdeg ha3 hb3 hsum
    (not_hasABColoring_of_arrows_heads hv.1 hv.2 (hG _ hmem)
      (Nat.sub_add_cancel ((by decide : 1 ≤ 3).trans ha3)).le
      (Nat.sub_add_cancel ((by decide : 1 ≤ 3).trans hb3)).le)
  let Δ := (e.Ks.map (fun K => K.card / 2)).sum + e.X.card
  by_cases h1 : layerW (shiftFam n m d S 0) 1 ≤
      Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet e.Ks e.X)) 0) 1
  · exact Or.inr ⟨e, h1⟩
  · exact Or.inl (gap2_caseI_k0_of_extract hD hn hm hS hG hell hmem ha3 hb3 hsum rfl rfl
      e.hnd e.hdisj e.hne e.oddComponents e.hbdry3 e.hbdry7 e.hbdry_min e.hbdry_deg
      e.hweight (hWtop.trans e.htau) e.hbudget e.hbudget_min e.hedges e.hdeg e.hcover (lt_of_not_ge h1))

/-- **Clean `k = 0` Case I vs Case II Dichotomy**:
For ANY `k = 0` instance of `PureBranchIResidualShift`, EITHER `targetLFam F ≤ G.edgeSet.ncard`
holds unconditionally (all Case I instances closed!), OR there exist extracted `(Ks, X)` from
`branch1_lovasz_extract` in **Case II** (`layerW F 1 ≤ Δ + layerW F' 1`). -/
theorem gap2_caseI_k0_or_caseII :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard ∨
    ∃ (Ks : List (Finset (Fin N))) (X : Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
      (∀ K ∈ Ks, OddDegDComp G D K) ∧
      (∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1) ∧
      (∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
      layerW (shiftFam n m d S 0) 1 ≤
        Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 1 := by
  rcases gap2_caseI_k0_or_untrapped hD hdeg hn hm hS hG hell a_top b_top hmem ha3 hb3 hsum hWtop with
    done | ⟨e, h1⟩
  · exact Or.inl done
  · exact Or.inr ⟨e.Ks, e.X, e.hnd, e.hdisj, e.hne, e.oddComponents, e.hbdry3, e.hbdry_deg, h1⟩

end

end Erdos561
