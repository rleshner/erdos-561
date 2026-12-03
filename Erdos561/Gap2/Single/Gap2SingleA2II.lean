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

/-! ### 2. `grid_abel_decomp` on Active Subset `I' = {h : 1 ≤ x(u h) + y(v h)}` -/

lemma gap2_single_pos_subset_abel {D a₁ b₁ : ℕ} (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1)
    (x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, a₁ < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, b₁ < j → y j = 0)
    (I' : Finset ℕ) (hI'_sub : I' ⊆ Finset.Icc 1 D) (hI'_pos : 1 ≤ I'.card)
    (hI'_zero : ∀ h ∈ Finset.Icc 1 D, h ∉ I' → x (u h) + y (v h) = 0)
    (hI'_ge1 : ∀ h ∈ I', 1 ≤ x (u h) + y (v h)) :
    let Pa' : ℕ → ℕ := fun k => (I'.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
    let Pb' : ℕ → ℕ := fun ℓ => (I'.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
    let Ma' := (Finset.Icc 1 a₁).sup (fun k => Pa' k - k)
    let Mb' := (Finset.Icc 1 b₁).sup (fun ℓ => Pb' ℓ - ℓ)
    Ma' + Mb' ≤ I'.card - 1 ∧
    (∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h) - 1)) + I'.card ≤
      Ma' * x 1 + Mb' * y 1 + (∑ k ∈ Finset.Icc 1 a₁, x k) + (∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ) := by
  intro Pa' Pb' Ma' Mb'
  have hMsum : Ma' + Mb' ≤ I'.card - 1 := by
    obtain ⟨k0, hk0, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a₁)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun k => Pa' k - k)
    obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b₁)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => Pb' ℓ - ℓ)
    change Ma' = Pa' k0 - k0 at hMa_eq
    change Mb' = Pb' ℓ0 - ℓ0 at hMb_eq
    have hpref := gap2_prefix_sum_le (δ := 0) I' hI'_sub u v
      (fun h hh => Or.inr (Or.inr (by have := (huv h (hI'_sub hh)).2.2.2.2; omega)))
      (Finset.mem_Icc.mp hk0).2 (Finset.mem_Icc.mp hℓ0).2
    change Pa' k0 + Pb' ℓ0 ≤ I'.card + (k0 + ℓ0 - 1 - 0) at hpref
    have hPa_le : Pa' k0 ≤ I'.card := Finset.card_filter_le _ _
    have hPb_le : Pb' ℓ0 ≤ I'.card := Finset.card_filter_le _ _
    have hk01 := (Finset.mem_Icc.mp hk0).1; have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
    omega
  have hsum_eq : (∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h) - 1)) + I'.card =
      ∑ h ∈ I', (x (u h) + y (v h)) := by
    have h1 : ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h) - 1) = ∑ h ∈ I', (x (u h) + y (v h) - 1) := by
      symm
      refine Finset.sum_subset hI'_sub (fun h hh hnot => ?_)
      rw [hI'_zero h hh hnot]; rfl
    rw [h1]
    have h2 : ∑ h ∈ I', (x (u h) + y (v h) - 1) + ∑ _h ∈ I', 1 = ∑ h ∈ I', (x (u h) + y (v h)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun h hh => Nat.sub_add_cancel (hI'_ge1 h hh))
    simpa using h2
  have hsum_a : ∑ h ∈ I', x (u h) ≤ Ma' * x 1 + ∑ k ∈ Finset.Icc 1 a₁, x k := by
    rw [gap2_sum_x_at_u_eq I' u hx_ant hx0 hx_gt]
    have h1 := gap2_sum_P_le_excess_add_S Pa' hx_ant (hx_gt (a₁ + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := a₁) (M := Ma') (x := x) (P := Pa')
      (fun k hk => Finset.le_sup (f := fun j => Pa' j - j) hk) hx_ant (hx_gt (a₁ + 1) (by omega))
    dsimp only [Pa'] at h1 h2
    omega
  have hsum_b : ∑ h ∈ I', y (v h) ≤ Mb' * y 1 + ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ := by
    rw [gap2_sum_x_at_u_eq I' v hy_ant hy0 hy_gt]
    have h1 := gap2_sum_P_le_excess_add_S Pb' hy_ant (hy_gt (b₁ + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := b₁) (M := Mb') (x := y) (P := Pb')
      (fun ℓ hℓ => Finset.le_sup (f := fun j => Pb' j - j) hℓ) hy_ant (hy_gt (b₁ + 1) (by omega))
    dsimp only [Pb'] at h1 h2
    omega
  rw [hsum_eq, Finset.sum_add_distrib]
  exact ⟨hMsum, by omega⟩

/-! ### 3. Both Fit (`A2-I`) & `(EB1)` Closure -/

/-- **Both-Fit (`A2-I`) & Step A1 (`ν(H) < min(s', t')`) Closure**:
closes whenever `Sa + s ≤ 2*w + 1`, `Sb + t ≤ 2*w + 1`, `Sa + s + t ≤ 2*w + 2 + e`, `Sb + s + t ≤ 2*w + 2 + e`. -/
theorem gap2_single_both_fit {D w a₁ b₁ e : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1)
    (x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, a₁ < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, b₁ < j → y j = 0)
    (hopt : ∀ h ∈ Finset.Icc 1 D, ∀ p q, 1 ≤ p → p ≤ a₁ → 1 ≤ q → q ≤ b₁ → p + q = h + 1 →
      x p + y q ≤ x (u h) + y (v h))
    (hs1 : 1 ≤ x 1) (ht1 : 1 ≤ y 1)
    (hs : x 1 ≤ w) (ht : y 1 ≤ w) (hst : w + 2 ≤ x 1 + y 1)
    (hSa : (∑ k ∈ Finset.Icc 1 a₁, x k) + x 1 ≤ 2 * w + 1)
    (hSb : (∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ) + y 1 ≤ 2 * w + 1)
    (hSa_e : (∑ k ∈ Finset.Icc 1 a₁, x k) + x 1 + y 1 ≤ 2 * w + 2 + e)
    (hSb_e : (∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ) + x 1 + y 1 ≤ 2 * w + 2 + e) :
    ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h) - 1) ≤ D * w + e := by
  set I := Finset.Icc 1 D
  set Sa := ∑ k ∈ Finset.Icc 1 a₁, x k
  set Sb := ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ
  by_cases hall : ∀ h ∈ I, 1 ≤ x (u h) + y (v h)
  · have hdecomp := grid_abel_decomp ha₁ hb₁ hab u v huv x y hx_ant hx0 hx_gt hy_ant hy0 hy_gt
    dsimp only at hdecomp
    have hsum_eq : (∑ h ∈ I, (x (u h) + y (v h) - 1)) + D = ∑ h ∈ I, (x (u h) + y (v h)) := by
      have hcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
      have h2 : ∑ h ∈ I, (x (u h) + y (v h) - 1) + ∑ _h ∈ I, 1 = ∑ h ∈ I, (x (u h) + y (v h)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun h hh => Nat.sub_add_cancel (hall h hh))
      simpa [hcard] using h2
    have hthm := gap2_thm33_close hD hs ht hst hSa hSb hSa_e hSb_e hdecomp.1 hdecomp.2.1 hdecomp.2.2.1
    dsimp only [I, Sa, Sb] at hsum_eq hthm ⊢
    omega
  · push Not at hall
    obtain ⟨h₀, hh₀I, hh₀z⟩ := hall
    set I' := I.filter (fun h => 1 ≤ x (u h) + y (v h))
    have h1I' : 1 ∈ I' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      have ⟨hu1, _, hv1, _, hsum⟩ := huv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have : u 1 = 1 := by omega
      have : v 1 = 1 := by omega
      rw [‹u 1 = 1›, ‹v 1 = 1›]; omega
    have h2I' : 2 ∈ I' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, ?_⟩
      have ⟨hu2, _, hv2, _, hsum⟩ := huv 2 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
      have hch : u 2 = 1 ∨ v 2 = 1 := by omega
      rcases hch with h | h <;> rw [h] <;> omega
    have hI'_ge2 : 2 ≤ I'.card := by
      have hsub : ({1, 2} : Finset ℕ) ⊆ I' := by
        intro h hh; rcases Finset.mem_insert.mp hh with rfl | hh'
        · exact h1I'
        · rw [Finset.mem_singleton.mp hh']; exact h2I'
      calc 2 = ({1, 2} : Finset ℕ).card := by decide
        _ ≤ I'.card := Finset.card_le_card hsub
    have hI'_lt : I'.card < D := by
      have hnot : h₀ ∉ I' := by simp only [I', Finset.mem_filter, not_and]; intro _; omega
      have hss : I' ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hnot (heq ▸ hh₀I)⟩
      have hcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
      calc I'.card < I.card := Finset.card_lt_card hss
        _ = D := hcard
    have hab' := gap2_single_pos_subset_abel ha₁ hb₁ hab u v huv x y hx_ant hx0 hx_gt hy_ant hy0 hy_gt
      I' (Finset.filter_subset _ _) (by omega)
      (fun h hh hnot => by simp only [I', Finset.mem_filter, not_and] at hnot; have := hnot hh; omega)
      (fun h hh => (Finset.mem_filter.mp hh).2)
    dsimp only at hab'
    set Pa' : ℕ → ℕ := fun k => (I'.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
    set Pb' : ℕ → ℕ := fun ℓ => (I'.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
    set Ma' := (Finset.Icc 1 a₁).sup (fun k => Pa' k - k)
    set Mb' := (Finset.Icc 1 b₁).sup (fun ℓ => Pb' ℓ - ℓ)
    have hMsum : Ma' + Mb' ≤ D - 2 := by omega
    by_cases hboth : 1 ≤ Ma' ∧ 1 ≤ Mb'
    · have h1 : (Ma' - 1) * x 1 + (Mb' - 1) * y 1 ≤ (D - 4) * w := by
        calc (Ma' - 1) * x 1 + (Mb' - 1) * y 1
            ≤ (Ma' - 1) * w + (Mb' - 1) * w := Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
          _ = ((Ma' - 1) + (Mb' - 1)) * w := (Nat.add_mul _ _ _).symm
          _ ≤ (D - 4) * w := Nat.mul_le_mul_right _ (by omega)
      have hMs : Ma' * x 1 = (Ma' - 1) * x 1 + x 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hboth.1, Nat.add_mul, one_mul]
      have hMt : Mb' * y 1 = (Mb' - 1) * y 1 + y 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hboth.2, Nat.add_mul, one_mul]
      have hDw : (D - 4) * w + 4 * w = D * w := by
        calc (D - 4) * w + 4 * w = (D - 4 + 4) * w := (Nat.add_mul _ _ _).symm
          _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
      dsimp only [I, Sa, Sb] at hab' hSa hSb hSa_e hSb_e ⊢
      omega
    · have hSaSb : Sa + Sb ≤ 3 * w := by omega
      by_cases hM3 : Ma' + Mb' ≤ D - 3
      · have h1 : Ma' * x 1 + Mb' * y 1 ≤ (D - 3) * w := by
          calc Ma' * x 1 + Mb' * y 1 ≤ Ma' * w + Mb' * w := Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
            _ = (Ma' + Mb') * w := (Nat.add_mul _ _ _).symm
            _ ≤ (D - 3) * w := Nat.mul_le_mul_right _ hM3
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul _ _ _).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        dsimp only [I, Sa, Sb] at hab' hSaSb ⊢
        omega
      · -- `Ma' + Mb' = D - 2`, `I'.card = D - 1`, and either `Ma' = D - 2, Mb' = 0` or `Mb' = D - 2, Ma' = 0`!
        have hI'D1 : I'.card = D - 1 := by omega
        have hch : (Ma' = D - 2 ∧ Mb' = 0) ∨ (Ma' = 0 ∧ Mb' = D - 2) := by omega
        rcases hch with ⟨hMa, hMb⟩ | ⟨hMa, hMb⟩
        · -- `Pa' 1 = D - 1` ⇒ every `h ∈ I'` has `u h = 1`, `v h = h ≤ b₁`, so `b₁ = D - 1, a₁ = 3`,
          -- `h₀ = D`, `x 2 + y (D - 1) ≤ x (u D) + y (v D) = 0`, so `x 2 = 0` ⇒ `Sa = x 1`!
          have hPa1 : Pa' 1 = D - 1 := by
            obtain ⟨k0, hk0, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a₁)
              ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun k => Pa' k - k)
            change Ma' = Pa' k0 - k0 at hMa_eq
            have hle : Pa' k0 ≤ I'.card := Finset.card_filter_le _ _
            have hk01 := (Finset.mem_Icc.mp hk0).1
            have hk0_eq : k0 = 1 := by omega
            subst hk0_eq; omega
          have hall_u1 : ∀ h ∈ I', u h = 1 := by
            have heq : I'.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) = I' :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change I'.card ≤ Pa' 1; omega)
            intro h hh
            have hmem : h ∈ I'.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) := by rwa [heq]
            have := (Finset.mem_filter.mp hmem).2; omega
          have hD_not : D ∉ I' := by
            intro hDI'
            have huD1 := hall_u1 D hDI'
            have ⟨_, _, _, hvDb, hsum⟩ := huv D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            omega
          have hh₀_eq : h₀ = D := by
            by_contra hne
            have hss : insert h₀ (insert D I') ⊆ I := by
              intro h hh
              rcases Finset.mem_insert.mp hh with rfl | hh'
              · exact hh₀I
              · rcases Finset.mem_insert.mp hh' with rfl | hh''
                · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
                · exact Finset.filter_subset _ _ hh''
            have hnot0 : h₀ ∉ I' := by simp only [I', Finset.mem_filter, not_and]; intro _; omega
            have hc := Finset.card_le_card hss
            rw [Finset.card_insert_of_notMem (by simp [hne, hnot0]), Finset.card_insert_of_notMem hD_not] at hc
            have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
            omega
          have hD1_in : D - 1 ∈ I' := by
            by_contra hnot
            have hss : insert (D - 1) (insert D I') ⊆ I := by
              intro h hh
              rcases Finset.mem_insert.mp hh with rfl | hh'
              · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · rcases Finset.mem_insert.mp hh' with rfl | hh''
                · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
                · exact Finset.filter_subset _ _ hh''
            have hc := Finset.card_le_card hss
            rw [Finset.card_insert_of_notMem (by simp [hnot]; omega), Finset.card_insert_of_notMem hD_not] at hc
            have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
            omega
          have hb₁_eq : b₁ = D - 1 := by
            have hu1 := hall_u1 (D - 1) hD1_in
            have ⟨_, _, _, hvb, hsum⟩ := huv (D - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            omega
          have hx2_zero : x 2 = 0 := by
            have hop := hopt D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) 2 (D - 1)
              (by decide) (by omega) (by omega) (by omega) (by omega)
            rw [← hh₀_eq] at hop; omega
          have hSa_eq : Sa = x 1 := by
            have hU : Finset.Icc 1 a₁ = insert 1 (Finset.Icc 2 a₁) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hz : ∑ k ∈ Finset.Icc 2 a₁, x k = 0 := Finset.sum_eq_zero (fun k hk => by
              have hk2 := (Finset.mem_Icc.mp hk).1; have hka := (Finset.mem_Icc.mp hk).2
              have hle : x k ≤ x 2 :=
                Nat.le_induction (fun _ => le_rfl)
                  (fun m hm ih hma => le_trans (hx_ant m (by omega) (by omega)) (ih (by omega))) k hk2 hka
              omega)
            dsimp only [Sa]; rw [hU, Finset.sum_insert (by simp), hz, add_zero]
          have h1 : (D - 2) * x 1 ≤ (D - 2) * w := Nat.mul_le_mul_left _ hs
          have hDw : (D - 2) * w + 2 * w = D * w := by
            calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
              _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
          rw [hMa, hMb, zero_mul, add_zero] at hab'
          dsimp only [I, Sa, Sb] at hab' hSa_eq hSb ⊢
          omega
        · -- Symmetric: `Mb' = D - 2, Ma' = 0` ⇒ `y 2 = 0` ⇒ `Sb = y 1`!
          have hPb1 : Pb' 1 = D - 1 := by
            obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b₁)
              ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => Pb' ℓ - ℓ)
            change Mb' = Pb' ℓ0 - ℓ0 at hMb_eq
            have hle : Pb' ℓ0 ≤ I'.card := Finset.card_filter_le _ _
            have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
            have hℓ0_eq : ℓ0 = 1 := by omega
            subst hℓ0_eq; omega
          have hall_v1 : ∀ h ∈ I', v h = 1 := by
            have heq : I'.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) = I' :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change I'.card ≤ Pb' 1; omega)
            intro h hh
            have hmem : h ∈ I'.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) := by rwa [heq]
            have := (Finset.mem_filter.mp hmem).2; omega
          have hD_not : D ∉ I' := by
            intro hDI'
            have hvD1 := hall_v1 D hDI'
            have ⟨_, huDa, _, _, hsum⟩ := huv D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            omega
          have hh₀_eq : h₀ = D := by
            by_contra hne
            have hss : insert h₀ (insert D I') ⊆ I := by
              intro h hh
              rcases Finset.mem_insert.mp hh with rfl | hh'
              · exact hh₀I
              · rcases Finset.mem_insert.mp hh' with rfl | hh''
                · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
                · exact Finset.filter_subset _ _ hh''
            have hnot0 : h₀ ∉ I' := by simp only [I', Finset.mem_filter, not_and]; intro _; omega
            have hc := Finset.card_le_card hss
            rw [Finset.card_insert_of_notMem (by simp [hne, hnot0]), Finset.card_insert_of_notMem hD_not] at hc
            have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
            omega
          have hD1_in : D - 1 ∈ I' := by
            by_contra hnot
            have hss : insert (D - 1) (insert D I') ⊆ I := by
              intro h hh
              rcases Finset.mem_insert.mp hh with rfl | hh'
              · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · rcases Finset.mem_insert.mp hh' with rfl | hh''
                · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
                · exact Finset.filter_subset _ _ hh''
            have hc := Finset.card_le_card hss
            rw [Finset.card_insert_of_notMem (by simp [hnot]; omega), Finset.card_insert_of_notMem hD_not] at hc
            have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
            omega
          have ha₁_eq : a₁ = D - 1 := by
            have hv1 := hall_v1 (D - 1) hD1_in
            have ⟨_, hua, _, _, hsum⟩ := huv (D - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            omega
          have hy2_zero : y 2 = 0 := by
            have hop := hopt D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (D - 1) 2
              (by omega) (by omega) (by decide) (by omega) (by omega)
            rw [← hh₀_eq] at hop; omega
          have hSb_eq : Sb = y 1 := by
            have hU : Finset.Icc 1 b₁ = insert 1 (Finset.Icc 2 b₁) := by
              ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hz : ∑ ℓ ∈ Finset.Icc 2 b₁, y ℓ = 0 := Finset.sum_eq_zero (fun ℓ hℓ => by
              have hℓ2 := (Finset.mem_Icc.mp hℓ).1; have hℓb := (Finset.mem_Icc.mp hℓ).2
              have hle : y ℓ ≤ y 2 :=
                Nat.le_induction (fun _ => le_rfl)
                  (fun m hm ih hmb => le_trans (hy_ant m (by omega) (by omega)) (ih (by omega))) ℓ hℓ2 hℓb
              omega)
            dsimp only [Sb]; rw [hU, Finset.sum_insert (by simp), hz, add_zero]
          have h1 : (D - 2) * y 1 ≤ (D - 2) * w := Nat.mul_le_mul_left _ ht
          have hDw : (D - 2) * w + 2 * w = D * w := by
            calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
              _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
          rw [hMa, hMb, zero_mul, zero_add] at hab'
          dsimp only [I, Sa, Sb] at hab' hSb_eq hSa ⊢
          omega

/-- **`(EB1)` Instant Closure** when `∃ h₀, x(u h₀) + y(v h₀) = 0` OR `Ma + Mb ≤ D - 2` OR `w ≤ D`. -/
theorem gap2_single_eb1_close {D w a₁ b₁ e bonus : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2) (hbonus : 1 ≤ bonus)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1)
    (x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, a₁ < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, b₁ < j → y j = 0)
    (hs1 : 1 ≤ x 1) (ht1 : 1 ≤ y 1) (hs : x 1 ≤ w) (ht : y 1 ≤ w)
    (heb1 : (∑ k ∈ Finset.Icc 1 a₁, x k) + (∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ) ≤ 2 * w + 1 + e)
    (hcase : (∃ h₀ ∈ Finset.Icc 1 D, x (u h₀) + y (v h₀) = 0) ∨
      ((Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
       (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) ≤ D - 2) ∨
      w ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, (x (u h) + y (v h) - 1) ≤ D * w + e + bonus := by
  set I := Finset.Icc 1 D
  by_cases hall : ∀ h ∈ I, 1 ≤ x (u h) + y (v h)
  · have hdecomp := grid_abel_decomp ha₁ hb₁ hab u v huv x y hx_ant hx0 hx_gt hy_ant hy0 hy_gt
    dsimp only at hdecomp
    have hsum_eq : (∑ h ∈ I, (x (u h) + y (v h) - 1)) + D = ∑ h ∈ I, (x (u h) + y (v h)) := by
      have hcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
      have h2 : ∑ h ∈ I, (x (u h) + y (v h) - 1) + ∑ _h ∈ I, 1 = ∑ h ∈ I, (x (u h) + y (v h)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun h hh => Nat.sub_add_cancel (hall h hh))
      simpa [hcard] using h2
    have hc' : ((Finset.Icc 1 a₁).sup (fun k => (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
        (Finset.Icc 1 b₁).sup (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) ≤ D - 2) ∨
        ((Finset.Icc 1 a₁).sup (fun k => (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
         (Finset.Icc 1 b₁).sup (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) ≤ D - 1 ∧ w ≤ D) := by
      rcases hcase with ⟨h₀, hh₀, hz⟩ | hle2 | hwD
      · have := hall h₀ hh₀; omega
      · exact Or.inl hle2
      · exact Or.inr ⟨hdecomp.2.2.1, hwD⟩
    have heb := gap2_eb1_close (by omega) hs ht hbonus heb1 hc'
    dsimp only [I] at hsum_eq heb ⊢
    omega
  · push Not at hall
    obtain ⟨h₀, hh₀I, hh₀z⟩ := hall
    set I' := I.filter (fun h => 1 ≤ x (u h) + y (v h))
    have h1I' : 1 ∈ I' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      have ⟨hu1, _, hv1, _, hsum⟩ := huv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [show u 1 = 1 by omega, show v 1 = 1 by omega]; omega
    have hI'_pos : 1 ≤ I'.card := Finset.card_pos.mpr ⟨1, h1I'⟩
    have hI'_lt : I'.card < D := by
      have hnot : h₀ ∉ I' := by simp only [I', Finset.mem_filter, not_and]; intro _; omega
      have hss : I' ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hnot (heq ▸ hh₀I)⟩
      have hcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
      calc I'.card < I.card := Finset.card_lt_card hss
        _ = D := hcard
    have hab' := gap2_single_pos_subset_abel ha₁ hb₁ hab u v huv x y hx_ant hx0 hx_gt hy_ant hy0 hy_gt
      I' (Finset.filter_subset _ _) hI'_pos
      (fun h hh hnot => by simp only [I', Finset.mem_filter, not_and] at hnot; have := hnot hh; omega)
      (fun h hh => (Finset.mem_filter.mp hh).2)
    dsimp only at hab'
    set Ma' := (Finset.Icc 1 a₁).sup (fun k => (I'.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
    set Mb' := (Finset.Icc 1 b₁).sup (fun ℓ => (I'.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ)
    have h1 : Ma' * x 1 + Mb' * y 1 ≤ (D - 2) * w := by
      calc Ma' * x 1 + Mb' * y 1 ≤ Ma' * w + Mb' * w := Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
        _ = (Ma' + Mb') * w := (Nat.add_mul _ _ _).symm
        _ ≤ (D - 2) * w := Nat.mul_le_mul_right _ (by omega)
    have hDw : (D - 2) * w + 2 * w = D * w := by
      calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
        _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
    dsimp only [I, Ma', Mb'] at hab' h1 ⊢
    omega

/-! ### 4. Case A2-II: Neither Fits (`Sa + s > K*.card ∧ Sb + t > K*.card`, `D + 1 ≤ w`) -/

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

/-- Reusable `h ∈ Icc 4 D` bound for Case 1 (`gap2Q w bstar 2 < max x2 y2`) when `2 ≤ u_h ∧ 2 ≤ v_h`. -/
private lemma gap2_layer_c1_uv2_bound {N D w bstar h u_h v_h : ℕ} {G : SimpleGraph (Fin N)}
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
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hgt : gap2Q w bstar 2 < max (countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
      (countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let m2 := min (min (countGe a' 2) (countGe b' 2)) (gap2Q w bstar 2)
    ((countGe a' u_h + countGe b' v_h - 1 : ℕ) : ℤ) - (tauAB H (u_h - 1) (v_h - 1) : ℤ) - (w : ℤ) ≤
      max (if m2 = 1 then (0 : ℤ) else -1)
        (max (((m2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
             (((min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else -1)) := by
  intro W₁ W₂ a' b' H m2
  set x2 := countGe a' 2; set y2 := countGe b' 2
  have hq2 := gap2Q_mul_le w bstar 2; have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4; have hq5 := gap2Q_mul_le w bstar 5
  have hq2_lt_w : gap2Q w bstar 2 < w := by omega
  have hm1_le : (-1 : ℤ) ≤ if m2 = 1 then (0 : ℤ) else -1 := by split_ifs <;> decide
  have hx2w : x2 ≤ w := calc
    x2 ≤ a'.length := by dsimp only [x2]; rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a'.length => 2 ≤ a'[i]))
    _ ≤ w := hs
  have hy2w : y2 ≤ w := calc
    y2 ≤ b'.length := by dsimp only [y2]; rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => 2 ≤ b'[i]))
    _ ≤ w := ht
  by_cases hu2 : u_h = 2
  · have hv_eq : v_h = h - 1 := by omega
    rcases lt_max_iff.mp hgt with hxgt | hygt
    · by_cases hyv0 : countGe b' v_h = 0
      · rw [hu2, hyv0, add_zero]
        clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
        exact le_trans (by change (((x2 - 1 : ℕ) : ℤ) - _ - w) ≤ -1; omega) (le_trans hm1_le (le_max_left _ _))
      · have hq := lemma43_q_obstruction ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := v_h)
          hbstar (by decide) (by omega) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ countGe b' v_h; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change x2 + countGe b' v_h ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (v_h - 1) at hq
        rw [hu2]; clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
        exact le_trans (by change (((x2 + countGe b' v_h - 1 : ℕ) : ℤ) - (tauAB H (2 - 1) (v_h - 1) : ℤ) - w) ≤ -1; omega)
          (le_trans hm1_le (le_max_left _ _))
    · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar huv_ge2.1 huv_ge2.2 hs ht
      dsimp only at hq
      have hq_le : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
      rw [hu2, hv_eq] at hq ⊢; clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
      refine le_trans hq (max_le (le_trans hm1_le (le_max_left _ _))
        (max_le ?_ (max_le (le_trans (by omega) (le_trans hm1_le (le_max_left _ _)))
          (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))))
      have h1 : min (countGe a' 2) (gap2Q w bstar 2) ≤ m2 := by change min x2 (gap2Q w bstar 2) ≤ m2; omega
      have hle : min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) ≤
          m2 + gap2Q w bstar (h - 1) := Nat.add_le_add h1 (min_le_right _ _)
      exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
        (le_trans (le_max_left _ _) (le_max_right _ _))
  · by_cases hv2 : v_h = 2
    · have hu_eq : u_h = h - 1 := by omega
      rcases lt_max_iff.mp hgt with hxgt | hygt
      · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar huv_ge2.1 huv_ge2.2 hs ht
        dsimp only at hq
        have hq_le : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
        rw [hv2, hu_eq] at hq ⊢; clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
        refine le_trans hq (max_le (le_trans hm1_le (le_max_left _ _))
          (max_le ?_ (max_le (le_trans (by omega) (le_trans hm1_le (le_max_left _ _)))
            (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))))
        have h1 : min (countGe b' 2) (gap2Q w bstar 2) ≤ m2 := by change min y2 (gap2Q w bstar 2) ≤ m2; omega
        have hle : min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) + min (countGe b' 2) (gap2Q w bstar 2) ≤
            m2 + gap2Q w bstar (h - 1) := by rw [Nat.add_comm]; exact Nat.add_le_add h1 (min_le_right _ _)
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · by_cases hxu0 : countGe a' u_h = 0
        · rw [hv2, hxu0, zero_add]
          clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
          exact le_trans (by change (((y2 - 1 : ℕ) : ℤ) - _ - w) ≤ -1; omega) (le_trans hm1_le (le_max_left _ _))
        · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := u_h) (v := 2)
            hbstar (by omega) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u_h; omega)
          dsimp only at hq; rw [hw_eq] at hq
          change y2 + countGe a' u_h ≤ gap2Q w bstar 2 + 1 + tauAB H (u_h - 1) (2 - 1) at hq
          rw [hv2]; clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
          exact le_trans (by change (((countGe a' u_h + y2 - 1 : ℕ) : ℤ) - (tauAB H (u_h - 1) (2 - 1) : ℤ) - w) ≤ -1; omega)
            (le_trans hm1_le (le_max_left _ _))
    · have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar huv_ge2.1 huv_ge2.2 hs ht
      dsimp only at hq
      have hxu2 : countGe a' u_h ≤ x2 := countGe_antitone_nat a' (by omega)
      have hyv2 : countGe b' v_h ≤ y2 := countGe_antitone_nat b' (by omega)
      have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      have hq3_lt : gap2Q w bstar 3 ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by decide)
      clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
      refine le_trans hq (max_le (le_trans hm1_le (le_max_left _ _))
        (max_le ?_ (max_le (le_trans (by omega) (le_trans hm1_le (le_max_left _ _)))
          (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))))
      clear hq
      by_cases h5 : h = 5
      · subst h5; simp only [↓reduceIte]
        have hle : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤
            min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 := by
          rcases lt_max_iff.mp hgt with hxgt | hygt <;> omega
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · by_cases h6 : h = 6
        · subst h6; simp only [show ¬(6 = 5) by decide, ↓reduceIte]
          have hq43 : gap2Q w bstar 4 ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by decide)
          have hch : (u_h = 3 ∧ v_h = 4) ∨ (u_h = 4 ∧ v_h = 3) := by omega
          rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases lt_max_iff.mp hgt with hxgt | hygt
            · have hle : min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 4) (gap2Q w bstar 4) ≤
                  min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 := by omega
              exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            · have hle : min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 4) (gap2Q w bstar 4) ≤
                  min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 := by omega
              exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · rcases lt_max_iff.mp hgt with hxgt | hygt
            · have hle : min (countGe a' 4) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) ≤
                  min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 := by omega
              exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            · have hle : min (countGe a' 4) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) ≤
                  min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 := by omega
              exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have h45 : (4 ≤ u_h ∧ 4 ≤ v_h) ∨ (u_h = 3 ∧ 5 ≤ v_h) ∨ (5 ≤ u_h ∧ v_h = 3) := by omega
          have hq_sum : gap2Q w bstar u_h + gap2Q w bstar v_h ≤ w := by
            rcases h45 with ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, rfl⟩
            · have := gap2Q_anti w bstar h1; have := gap2Q_anti w bstar h2; omega
            · have := gap2Q_anti w bstar h2; omega
            · have := gap2Q_anti w bstar h1; omega
          have hsum_le : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤ w :=
            le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hq_sum
          exact le_trans (by omega) (le_trans hm1_le (le_max_left _ _))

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

private lemma nat_sub_one_sub_le_neg_one {a w : ℕ} (ha : a ≤ w) (hw : 1 ≤ w) :
    ((a - 1 : ℕ) : ℤ) - (w : ℤ) ≤ -1 := by omega

private lemma a2ii_case2a_mid_aux {x2 y2 x3 y3 q2 q3 q4 qh : ℕ}
    (hx2q : x2 ≤ q2) (hy2q : y2 ≤ q2) (hx32 : x3 ≤ x2) (hy32 : y3 ≤ y2)
    (hq_le : qh ≤ q2) (hq43 : q4 ≤ q3) :
    x2 + min qh (min y3 q3) ≤ min (min x2 y2) qh + q2 ∧
    y2 + min qh (min x3 q3) ≤ min (min x2 y2) qh + q2 ∧
    min x3 q3 + min y3 q3 ≤ min (min x2 y2) q3 + q3 ∧
    min (min x3 q3) q4 + min y3 q3 ≤ min (min x2 y2) q4 + q3 ∧
    min x3 q3 + min (min y3 q3) q4 ≤ min (min x2 y2) q4 + q3 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma gap2_nf_case2b_bstar1 {D w bstar ma mb : ℕ} {a' b' : List ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hx2s : countGe a' 2 ≤ a'.length) (hs : a'.length ≤ w)
    (hy2t : countGe b' 2 ≤ b'.length) (ht : b'.length ≤ w)
    (hx2q : countGe a' 2 ≤ gap2Q w bstar 2) (hy2q : countGe b' 2 ≤ gap2Q w bstar 2)
    (hsmall : w + 1 < countGe a' 2 + countGe b' 2)
    (hma3 : 3 * ma ≤ 2 * w + 1 + (a'.length - countGe a' 2))
    (hmb3 : 3 * mb ≤ 2 * w + 1 + (b'.length - countGe b' 2))
    (u v : ℕ → ℕ) (hD_uv2 : 2 ≤ u D ∧ 2 ≤ v D) (hsumD : u D + v D = D + 1)
    (δ : ℕ → ℤ)
    (hf1 : δ 1 - w ≤ (max a'.length b'.length : ℤ) - 1 - w)
    (h2 : δ 2 - w ≤ (max ma mb : ℤ) - w)
    (h3_0 : δ 3 - w ≤ ((countGe a' 2 + countGe b' 2 - 1 : ℕ) : ℤ) - w)
    (h3_a : 1 ≤ min (countGe b' 3) (gap2Q w bstar 3) →
      δ 3 - w ≤ ((countGe a' 2 + countGe b' 2 - 1 : ℕ) : ℤ) -
        ((min (countGe b' 3) (gap2Q w bstar 3) + a'.length - ma - 1 : ℕ) : ℤ) - w)
    (h3_b : 1 ≤ min (countGe a' 3) (gap2Q w bstar 3) →
      δ 3 - w ≤ ((countGe a' 2 + countGe b' 2 - 1 : ℕ) : ℤ) -
        ((min (countGe a' 3) (gap2Q w bstar 3) + b'.length - mb - 1 : ℕ) : ℤ) - w)
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ)
        (max (((countGe a' 2 + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
          (max (((countGe b' 2 + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
               (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))))
    (hD_q2 : δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (((min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) - 1 : ℕ) : ℤ) - w)) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  set x3p := min (countGe a' 3) (gap2Q w bstar 3)
  set y3p := min (countGe b' 3) (gap2Q w bstar 3)
  have hx3p : x3p ≤ min (countGe a' 2) (gap2Q w bstar 3) := min_le_min (countGe_antitone_nat a' (by decide)) le_rfl
  have hy3p : y3p ≤ min (countGe b' 2) (gap2Q w bstar 3) := min_le_min (countGe_antitone_nat b' (by decide)) le_rfl
  have hq34_w : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ w := by
    have hq3 := gap2Q_mul_le w bstar 3; have hq4 := gap2Q_mul_le w bstar 4; omega
  refine gap2_a2ii_case2b_bstar1 hD hw hb1 hx2s hs hy2t ht hx2q hy2q hsmall hx3p hy3p hma3 hmb3
    δ hf1 h2 h3_0 h3_a h3_b ?_ ?_
  · intro h hh
    refine le_trans (hmid h hh) (max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ?_)))
    split_ifs with h5 h6
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · have h1le : min x3p (gap2Q w bstar 4) + y3p ≤ w :=
        le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) (by rw [Nat.add_comm]; exact hq34_w)
      have h2le : x3p + min y3p (gap2Q w bstar 4) ≤ w :=
        le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hq34_w
      exact le_trans (max_le (nat_sub_one_sub_le_neg_one h1le (by omega))
        (nat_sub_one_sub_le_neg_one h2le (by omega))) (le_max_left _ _)
    · exact le_max_left _ _
  · refine le_trans hD_q2 (max_le (le_max_left _ _) ?_)
    by_cases hu2 : u D = 2
    · have hvD : v D = D - 1 := by omega
      have hyv3 : countGe b' (v D) ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
      have hqv3 : gap2Q w bstar (v D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      rw [hvD] at hyv3 hqv3; rw [hu2, hvD]
      have hle : min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (D - 1)) (gap2Q w bstar (D - 1)) ≤
          countGe a' 2 + min (gap2Q w bstar (D - 1)) y3p :=
        Nat.add_le_add (min_le_left _ _) (le_min (min_le_right _ _) (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3)))
      exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases hv2 : v D = 2
      · have huD : u D = D - 1 := by omega
        have hxu3 : countGe a' (u D) ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
        have hqu3 : gap2Q w bstar (u D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
        rw [huD] at hxu3 hqu3; rw [hv2, huD]
        have hle : min (countGe a' (D - 1)) (gap2Q w bstar (D - 1)) + min (countGe b' 2) (gap2Q w bstar 2) ≤
            countGe b' 2 + min (gap2Q w bstar (D - 1)) x3p := by
          rw [Nat.add_comm (countGe b' 2)]
          exact Nat.add_le_add (le_min (min_le_right _ _) (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3))) (min_le_left _ _)
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · have hxu3 : countGe a' (u D) ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
        have hyv3 : countGe b' (v D) ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
        have hqu3 : gap2Q w bstar (u D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
        have hqv3 : gap2Q w bstar (v D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
        have hle : min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) ≤ x3p + y3p :=
          Nat.add_le_add (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3))
            (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3))
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma gap2_nf_case2b_large {D w bstar ma mb : ℕ} {a' b' : List ℕ}
    (hD8 : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hx2s : countGe a' 2 ≤ a'.length) (hs : a'.length ≤ w)
    (hy2t : countGe b' 2 ≤ b'.length) (ht : b'.length ≤ w)
    (hx2q : countGe a' 2 ≤ gap2Q w bstar 2) (hy2q : countGe b' 2 ≤ gap2Q w bstar 2)
    (hsmall : w + 1 < countGe a' 2 + countGe b' 2)
    (hma3 : 3 * ma ≤ 2 * w + 1 + (a'.length - countGe a' 2))
    (hmb3 : 3 * mb ≤ 2 * w + 1 + (b'.length - countGe b' 2))
    (u v : ℕ → ℕ) (huD3 : 3 ≤ u D ∧ 3 ≤ v D) (hsumD : u D + v D = D + 1)
    (δ : ℕ → ℤ)
    (hf1 : δ 1 - w ≤ (max a'.length b'.length : ℤ) - 1 - w)
    (h2 : δ 2 - w ≤ (max ma mb : ℤ) - w)
    (h3_0 : δ 3 - w ≤ ((countGe a' 2 + countGe b' 2 - 1 : ℕ) : ℤ) - w)
    (h3_a : 1 ≤ min (countGe b' 3) (gap2Q w bstar 3) →
      δ 3 - w ≤ ((countGe a' 2 + countGe b' 2 - 1 : ℕ) : ℤ) -
        ((min (countGe b' 3) (gap2Q w bstar 3) + a'.length - ma - 1 : ℕ) : ℤ) - w)
    (h3_b : 1 ≤ min (countGe a' 3) (gap2Q w bstar 3) →
      δ 3 - w ≤ ((countGe a' 2 + countGe b' 2 - 1 : ℕ) : ℤ) -
        ((min (countGe a' 3) (gap2Q w bstar 3) + b'.length - mb - 1 : ℕ) : ℤ) - w)
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ)
        (max (((countGe a' 2 + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
          (max (((countGe b' 2 + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
               (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))))
    (hD_q2 : δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (((min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) - 1 : ℕ) : ℤ) - w)) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  set x3p := min (countGe a' 3) (gap2Q w bstar 3)
  set y3p := min (countGe b' 3) (gap2Q w bstar 3)
  have hx3p : x3p ≤ min (countGe a' 2) (gap2Q w bstar 3) := min_le_min (countGe_antitone_nat a' (by decide)) le_rfl
  have hy3p : y3p ≤ min (countGe b' 2) (gap2Q w bstar 3) := min_le_min (countGe_antitone_nat b' (by decide)) le_rfl
  refine gap2_a2ii_case2b_large hD8 hw hb hx2s hs hy2t ht hx2q hy2q hsmall hx3p hy3p hma3 hmb3
    δ hf1 h2 h3_0 h3_a h3_b hmid ?_
  refine le_trans hD_q2 (max_le (le_max_left _ _) ?_)
  have hxu3 : countGe a' (u D) ≤ countGe a' 3 := countGe_antitone_nat a' huD3.1
  have hyv3 : countGe b' (v D) ≤ countGe b' 3 := countGe_antitone_nat b' huD3.2
  have hqu3 : gap2Q w bstar (u D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar huD3.1
  have hqv3 : gap2Q w bstar (v D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar huD3.2
  have hle_xy : min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) ≤ x3p + y3p :=
    Nat.add_le_add (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3))
      (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3))
  have hle_q36 : gap2Q w bstar (u D) + gap2Q w bstar (v D) ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by
    by_cases h45 : 4 ≤ u D ∧ 4 ≤ v D
    · have h45le : gap2Q w bstar 4 + gap2Q w bstar 5 ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by unfold gap2Q; omega
      have h45' : (4 ≤ u D ∧ 5 ≤ v D) ∨ (5 ≤ u D ∧ 4 ≤ v D) := by omega
      rcases h45' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h1) (gap2Q_anti w bstar h2)) h45le
      · rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h2) (gap2Q_anti w bstar h1)) h45le
    · have h3c : (u D = 3 ∧ 6 ≤ v D) ∨ (6 ≤ u D ∧ v D = 3) := by omega
      rcases h3c with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; exact Nat.add_le_add_left (gap2Q_anti w bstar h2) _
      · rw [h2, Nat.add_comm]; exact Nat.add_le_add_left (gap2Q_anti w bstar h1) _
  have hle_q36' : min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) ≤
      gap2Q w bstar 3 + gap2Q w bstar 6 :=
    le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hle_q36
  exact le_trans (le_min (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle_q36' 1)) w)
    (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle_xy 1)) w)) (le_max_right _ _)

private lemma gap2_nf_case2a_hD {D w a₁ b₁ bstar : ℕ} {a' b' : List ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hx2q : countGe a' 2 ≤ gap2Q w bstar 2) (hy2q : countGe b' 2 ≤ gap2Q w bstar 2)
    (u v : ℕ → ℕ) (hD_uv2 : 2 ≤ u D ∧ 2 ≤ v D) (hua : u D ≤ a₁) (hvb : v D ≤ b₁) (hsumD : u D + v D = D + 1)
    {dD : ℤ}
    (hD_q2 : dD ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (((min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) - 1 : ℕ) : ℤ) - w)) :
    let m2 := min (countGe a' 2) (countGe b' 2)
    (bstar ≤ 1 ∧ dD ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (max (((min m2 (gap2Q w bstar (D - 1)) + gap2Q w bstar 2 - 1 : ℕ) : ℤ) - w)
        (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w))) ∨
    (8 ≤ D ∧ dD ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w)) := by
  intro m2
  have hx32 : countGe a' 3 ≤ countGe a' 2 := countGe_antitone_nat a' (by decide)
  have hy32 : countGe b' 3 ≤ countGe b' 2 := countGe_antitone_nat b' (by decide)
  by_cases hD7 : D ≤ 7 ∨ min a₁ b₁ = 3
  · have hb1 : bstar ≤ 1 := hD7.elim hb7 hb3
    left; refine ⟨hb1, le_trans hD_q2 (max_le (le_max_left _ _) ?_)⟩
    by_cases hu2 : u D = 2
    · have hvD : v D = D - 1 := by omega
      have hyv2 : countGe b' (v D) ≤ countGe b' 2 := countGe_antitone_nat b' (by omega)
      have hq_le : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
      rw [hvD] at hyv2; rw [hu2, hvD]
      have hle : min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (D - 1)) (gap2Q w bstar (D - 1)) ≤
          min m2 (gap2Q w bstar (D - 1)) + gap2Q w bstar 2 := by omega
      exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases hv2 : v D = 2
      · have huD : u D = D - 1 := by omega
        have hxu2 : countGe a' (u D) ≤ countGe a' 2 := countGe_antitone_nat a' (by omega)
        have hq_le : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
        rw [huD] at hxu2; rw [hv2, huD]
        have hle : min (countGe a' (D - 1)) (gap2Q w bstar (D - 1)) + min (countGe b' 2) (gap2Q w bstar 2) ≤
            min m2 (gap2Q w bstar (D - 1)) + gap2Q w bstar 2 := by omega
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · have hxu3 : countGe a' (u D) ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
        have hyv3 : countGe b' (v D) ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
        have hqu3 : gap2Q w bstar (u D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
        have hqv3 : gap2Q w bstar (v D) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
        have hle : min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) ≤
            min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 := by omega
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w)
          (le_trans (le_max_right _ _) (le_max_right _ _))
  · push Not at hD7
    have hD8 : 8 ≤ D := by omega
    have huD3 : 3 ≤ u D ∧ 3 ≤ v D := by omega
    right; refine ⟨hD8, le_trans hD_q2 (max_le (le_max_left _ _) ?_)⟩
    by_cases h45 : 4 ≤ u D ∧ 4 ≤ v D
    · by_cases hD10 : 10 ≤ D
      · have hle_q2 : gap2Q w bstar (u D) + gap2Q w bstar (v D) ≤ gap2Q w bstar 2 := by
          by_cases h55 : 5 ≤ u D ∧ 5 ≤ v D
          · have h56le : gap2Q w bstar 5 + gap2Q w bstar 6 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
            have h56 : (5 ≤ u D ∧ 6 ≤ v D) ∨ (6 ≤ u D ∧ 5 ≤ v D) := by omega
            rcases h56 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h1) (gap2Q_anti w bstar h2)) h56le
            · rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h2) (gap2Q_anti w bstar h1)) h56le
          · have h47le : gap2Q w bstar 4 + gap2Q w bstar 7 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
            have h47 : (4 ≤ u D ∧ 7 ≤ v D) ∨ (7 ≤ u D ∧ 4 ≤ v D) := by omega
            rcases h47 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h1) (gap2Q_anti w bstar h2)) h47le
            · rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (gap2Q_anti w bstar h2) (gap2Q_anti w bstar h1)) h47le
        have hsum_le : min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) ≤ gap2Q w bstar 2 :=
          le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hle_q2
        have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
        exact le_trans (by omega) (le_max_left _ _)
      · have hD89 : D = 8 ∨ D = 9 := by omega
        rcases hD89 with rfl | rfl
        · have h45le : gap2Q w bstar 4 + gap2Q w bstar 5 ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by unfold gap2Q; omega
          have hch : (u 8 = 4 ∧ v 8 = 5) ∨ (u 8 = 5 ∧ v 8 = 4) := by omega
          have hsum_le : min (countGe a' (u 8)) (gap2Q w bstar (u 8)) + min (countGe b' (v 8)) (gap2Q w bstar (v 8)) ≤
              gap2Q w bstar 3 + gap2Q w bstar 6 := by
            rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h45le
            · rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h45le
          exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hsum_le 1)) w) (le_max_right _ _)
        · have hch : (u 9 = 5 ∧ v 9 = 5) ∨ (u 9 = 4 ∧ v 9 = 6) ∨ (u 9 = 6 ∧ v 9 = 4) := by omega
          rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h55le : gap2Q w bstar 5 + gap2Q w bstar 5 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
            rw [h1, h2]
            have hsum_le : min (countGe a' 5) (gap2Q w bstar 5) + min (countGe b' 5) (gap2Q w bstar 5) ≤ gap2Q w bstar 2 :=
              le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h55le
            have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
            exact le_trans (by omega) (le_max_left _ _)
          · have h46le : gap2Q w bstar 4 + gap2Q w bstar 6 ≤ gap2Q w bstar 3 + gap2Q w bstar 7 := by unfold gap2Q; omega
            rw [h1, h2]
            have hsum_le : min (countGe a' 4) (gap2Q w bstar 4) + min (countGe b' 6) (gap2Q w bstar 6) ≤
                gap2Q w bstar 3 + gap2Q w bstar 7 :=
              le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h46le
            exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hsum_le 1)) w) (le_max_right _ _)
          · have h46le : gap2Q w bstar 4 + gap2Q w bstar 6 ≤ gap2Q w bstar 3 + gap2Q w bstar 7 := by unfold gap2Q; omega
            rw [h1, h2]
            have hsum_le : min (countGe a' 6) (gap2Q w bstar 6) + min (countGe b' 4) (gap2Q w bstar 4) ≤
                gap2Q w bstar 3 + gap2Q w bstar 7 := by
              rw [Nat.add_comm]; exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) h46le
            exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hsum_le 1)) w) (le_max_right _ _)
    · have h3c : (u D = 3 ∧ v D = D - 2) ∨ (u D = D - 2 ∧ v D = 3) := by omega
      have hle : min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) ≤
          gap2Q w bstar 3 + gap2Q w bstar (D - 2) := by
        rcases h3c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
        · rw [Nat.add_comm (gap2Q w bstar 3)]; exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
      exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w) (le_max_right _ _)

private lemma gap2_nf_case2a {D w a₁ b₁ bstar : ℕ} {a' b' : List ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    (hx2q : countGe a' 2 ≤ gap2Q w bstar 2) (hy2q : countGe b' 2 ≤ gap2Q w bstar 2)
    (hsmall : w + 1 < countGe a' 2 + countGe b' 2)
    (u v : ℕ → ℕ) (hD_uv2 : 2 ≤ u D ∧ 2 ≤ v D) (hua : u D ≤ a₁) (hvb : v D ≤ b₁) (hsumD : u D + v D = D + 1)
    (δ : ℕ → ℤ)
    (hf1 : δ 1 - w ≤ -1)
    (h2 : δ 2 - w ≤ -(((min (countGe a' 2) (countGe b' 2) - 1) / 3 : ℕ) : ℤ))
    (h3 : δ 3 - w ≤ -(((min (countGe a' 2) (countGe b' 2) - 1) / 3 : ℕ) : ℤ))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ)
        (max (((countGe a' 2 + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
          (max (((countGe b' 2 + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
               (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))))
    (hD_q2 : δ D - w ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (((min (countGe a' (u D)) (gap2Q w bstar (u D)) + min (countGe b' (v D)) (gap2Q w bstar (v D)) - 1 : ℕ) : ℤ) - w)) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  set m2 := min (countGe a' 2) (countGe b' 2)
  have hm2_le : m2 ≤ gap2Q w bstar 2 := le_trans (min_le_left _ _) hx2q
  have hm2_big : w + 1 < m2 + gap2Q w bstar 2 := by omega
  have hx32 : countGe a' 3 ≤ countGe a' 2 := countGe_antitone_nat a' (by decide)
  have hy32 : countGe b' 3 ≤ countGe b' 2 := countGe_antitone_nat b' (by decide)
  refine gap2_a2ii_case2a hD hw hb hb7 hm2_le hm2_big δ hf1 h2 h3 ?_
    (gap2_nf_case2a_hD hD hw ha₁ hb₁ hab hb hb7 hb3 hx2q hy2q u v hD_uv2 hua hvb hsumD hD_q2)
  intro h hh
  have hq_le : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by have := (Finset.mem_Icc.mp hh).1; omega)
  have hq43 : gap2Q w bstar 4 ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by decide)
  have ⟨hb1, hb2, hb5, _, _⟩ := a2ii_case2a_mid_aux hx2q hy2q hx32 hy32 hq_le hq43
  refine le_trans (hmid h hh) (max_le (le_max_left _ _) (max_le (le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hb1 1)) w) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (max_le (le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hb2 1)) w) (le_trans (le_max_left _ _) (le_max_right _ _))) ?_)))
  split_ifs with h5 h6
  · subst h5
    exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hb5 1)) w) (le_trans (le_max_right _ _) (le_max_right _ _))
  · subst h6
    have h6a : min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) ≤
        gap2Q w bstar 3 + gap2Q w bstar 4 := by
      rw [Nat.add_comm]; exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
    have h6b : min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) ≤
        gap2Q w bstar 3 + gap2Q w bstar 4 :=
      Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
    exact max_le (le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right h6a 1)) w) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right h6b 1)) w) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_max_left _ _

private lemma gap2_nf_case1 {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1)
    (hopt : ∀ h ∈ Finset.Icc 1 D, ∀ p q, 1 ≤ p → p ≤ a₁ → 1 ≤ q → q ≤ b₁ → p + q = h + 1 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) p +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) q ≤
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h))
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
    (hma_lt : starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card < (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hmb_lt : starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hsmall : w + 1 < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (hgt : gap2Q w bstar 2 < max (countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
      (countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2))
    (hf1_m1 : ((countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u 1) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v 1) - 1 : ℕ) : ℤ) -
      (matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) : ℤ) - (w : ℤ) ≤ -1)
    (h_u1_bd : ∀ h, 2 ≤ h → u h = 1 → v h = h →
      ((countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1 : ℕ) : ℤ) -
        (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (u h - 1) (v h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card : ℤ) - w))
    (h_v1_bd : ∀ h, 2 ≤ h → v h = 1 → u h = h →
      ((countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1 : ℕ) : ℤ) -
        (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (u h - 1) (v h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card : ℤ) - w))
    (h2_bd_pos : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      ((countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u 2) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v 2) - 1 : ℕ) : ℤ) -
        (tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (u 2 - 1) (v 2 - 1) : ℤ) - (w : ℤ) ≤
        (max (starPackCap (a.drop (∑ K ∈ Ks₁, K.card / 2)) K_star.card)
          (starPackCap (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) K_star.card) : ℤ) - w) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∑ h ∈ Finset.Icc 1 D, (countGe a' (u h) + countGe b' (v h) - 1) ≤ D * w + H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  have hw_eq : K_star.card / 2 = w := by omega
  set s := a'.length; set t := b'.length
  set x2 := countGe a' 2; set y2 := countGe b' 2
  set x3 := countGe a' 3; set y3 := countGe b' 3
  set ma := starPackCap a' K_star.card; set mb := starPackCap b' K_star.card
  have hx2s : x2 ≤ s := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hy2t : y2 ≤ t := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have hx2_pos : 1 ≤ x2 := by omega
  have hy2_pos : 1 ≤ y2 := by omega
  refine gap2_peel_to_sum_le (by omega) H (fun h => countGe a' (u h) + countGe b' (v h) - 1)
    (fun h => u h - 1) (fun h => v h - 1)
    (fun h hh => by have := huv h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩); omega) ?_
  set m2 := min (min x2 y2) (gap2Q w bstar 2)
  have hm2_pos : 1 ≤ m2 := by
    have : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
    omega
  have hm2_le : m2 ≤ gap2Q w bstar 2 := min_le_right _ _
  have h2_c1 : ((countGe a' (u 2) + countGe b' (v 2) - 1 : ℕ) : ℤ) -
      (tauAB H (u 2 - 1) (v 2 - 1) : ℤ) - (w : ℤ) ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) := by
    have h := h2_bd_pos hx2_pos hy2_pos
    change ((countGe a' (u 2) + countGe b' (v 2) - 1 : ℕ) : ℤ) -
      (tauAB H (u 2 - 1) (v 2 - 1) : ℤ) - (w : ℤ) ≤ (max ma mb : ℤ) - w at h
    omega
  have h3_bd : ((countGe a' (u 3) + countGe b' (v 3) - 1 : ℕ) : ℤ) -
      (tauAB H (u 3 - 1) (v 3 - 1) : ℤ) - (w : ℤ) ≤
      max (-(((m2 - 1) / 3 : ℕ) : ℤ)) ((gap2Q w bstar 2 : ℤ) - w) := by
    have ⟨hu3, _, hv3, _, hsum⟩ := huv 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
    have hch : (u 3 = 1 ∧ v 3 = 3) ∨ (u 3 = 3 ∧ v 3 = 1) ∨ (u 3 = 2 ∧ v 3 = 2) := by omega
    rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hy3_pos : 1 ≤ y3 := by
        have hop := hopt 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 2 2 (by decide) (by omega) (by decide) (by omega) rfl
        change x2 + y2 ≤ countGe a' (u 3) + countGe b' (v 3) at hop; rw [h1, h2, hx1] at hop; omega
      have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ y3; exact hy3_pos) ha_not
      change y3 + s ≤ ma + 1 + tauAB H 0 (3 - 1) at hu43
      rw [h1, h2, hx1]; simp only [Nat.sub_self]; exact le_trans (by omega) (le_max_left _ _)
    · have hx3_pos : 1 ≤ x3 := by
        have hop := hopt 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 2 2 (by decide) (by omega) (by decide) (by omega) rfl
        change x2 + y2 ≤ countGe a' (u 3) + countGe b' (v 3) at hop; rw [h1, h2, hy1] at hop; omega
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ x3; exact hx3_pos) hb_not
      change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
      rw [h1, h2, hy1]; simp only [Nat.sub_self]; exact le_trans (by omega) (le_max_left _ _)
    · rw [h1, h2]
      rcases lt_max_iff.mp hgt with hxgt | hygt
      · have hq := lemma43_q_obstruction ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := 2)
          hbstar (by decide) (by decide) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ y2; exact hy2_pos)
        dsimp only at hq; rw [hw_eq] at hq
        change x2 + y2 ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (2 - 1) at hq
        exact le_trans (by change (((x2 + y2 - 1 : ℕ) : ℤ) - (tauAB H (2 - 1) (2 - 1) : ℤ) - (w : ℤ)) ≤ _; omega) (le_max_right _ _)
      · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 2) (v := 2)
          hbstar (by decide) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ x2; exact hx2_pos)
        dsimp only at hq; rw [hw_eq] at hq
        change y2 + x2 ≤ gap2Q w bstar 2 + 1 + tauAB H (2 - 1) (2 - 1) at hq
        exact le_trans (by change (((x2 + y2 - 1 : ℕ) : ℤ) - (tauAB H (2 - 1) (2 - 1) : ℤ) - (w : ℤ)) ≤ _; omega) (le_max_right _ _)
  refine gap2_a2ii_case1 hD hw hb hb7 hm2_pos hm2_le
    (fun h => if h = 1 then ((countGe a' (u 1) + countGe b' (v 1) - 1 : ℕ) : ℤ) - (matchingNum H : ℤ)
      else ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) - (tauAB H (u h - 1) (v h - 1) : ℤ))
    (by simp only [↓reduceIte]; exact hf1_m1)
    (by simp only [show ¬(2 = 1) by decide, ↓reduceIte]; exact h2_c1)
    (by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_bd)
    (fun h hh => by
      have hh4 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
      simp only [show h ≠ 1 by omega, ↓reduceIte]
      have ⟨hu1, _, hv1, _, hsum⟩ := huv h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
      have hm1_le : (-1 : ℤ) ≤ if m2 = 1 then (0 : ℤ) else -1 := by split_ifs <;> decide
      by_cases hu_eq1 : u h = 1
      · have h1 := h_u1_bd h (by omega) hu_eq1 (by omega)
        exact le_trans h1 (max_le (le_trans hm1_le (le_max_left _ _)) (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))
      · by_cases hv_eq1 : v h = 1
        · have h1 := h_v1_bd h (by omega) hv_eq1 (by omega)
          exact le_trans h1 (max_le (le_trans hm1_le (le_max_left _ _)) (le_trans (by omega) (le_trans hm1_le (le_max_left _ _))))
        · exact gap2_layer_c1_uv2_bound hD hw hb hh4 ⟨by omega, by omega⟩ hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht hgt)

/-- **Case A2-II (`Neither Fits`)**: closes when `K*.card < Sa + s`, `K*.card < Sb + t`, `D + 1 ≤ w`,
`min s t ≤ matchingNum H`, `3 * b* ≤ D - 1`, `D ≤ 7 ∨ min a₁ b₁ = 3 → b* ≤ 1`. -/
theorem gap2_single_neither_fits {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1)
    (hopt : ∀ h ∈ Finset.Icc 1 D, ∀ p q, 1 ≤ p → p ≤ a₁ → 1 ≤ q → q ≤ b₁ → p + q = h + 1 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) p +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) q ≤
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h))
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
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∑ h ∈ Finset.Icc 1 D, (countGe a' (u h) + countGe b' (v h) - 1) ≤ D * w + H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  have hw_eq : K_star.card / 2 = w := by omega
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha W₁ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val (W₂ + X.card) (by rw [List.length_drop] at ht_pos; omega)
  set s := a'.length; set t := b'.length
  set x2 := countGe a' 2; set y2 := countGe b' 2
  set x3 := countGe a' 3; set y3 := countGe b' 3
  set ma := starPackCap a' K_star.card; set mb := starPackCap b' K_star.card
  have hma3 : 3 * ma ≤ 2 * w + 1 + (s - x2) := by have := starPackCap_3_bound ha'_val K_star.card; omega
  have hmb3 : 3 * mb ≤ 2 * w + 1 + (t - y2) := by have := starPackCap_3_bound hb'_val K_star.card; omega
  have hx1 : countGe a' 1 = s := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = t := countGe_one_eq_length hb'_val
  have hx2s : x2 ≤ s := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hy2t : y2 ≤ t := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have hq2 := gap2Q_mul_le w bstar 2; have hq3 := gap2Q_mul_le w bstar 3
  have hq2_lt_w : gap2Q w bstar 2 < w := by omega
  have hnu' : min s t ≤ matchingNum H := hnu
  have hma_lt : ma < s := starPackCap_lt_of_not_fit ha'_val ha_not
  have hmb_lt : mb < t := starPackCap_lt_of_not_fit hb'_val hb_not
  have hf1_bd : ((countGe a' (u 1) + countGe b' (v 1) - 1 : ℕ) : ℤ) - (matchingNum H : ℤ) - (w : ℤ) ≤
      (max s t : ℤ) - 1 - w := by
    have ⟨hu1, _, hv1, _, hsum⟩ := huv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1]; omega
  have h_u1_bd : ∀ h, 2 ≤ h → u h = 1 → v h = h →
      ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) - (tauAB H (u h - 1) (v h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((ma : ℤ) - w) := fun h hh hu1 hvh => by
    rw [hu1, hvh, hx1]
    by_cases hy0 : countGe b' h = 0
    · refine le_trans ?_ (le_max_left _ _); rw [hy0]; omega
    · have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := h) hh
        (by change 1 ≤ countGe b' h; omega) ha_not
      change countGe b' h + s ≤ ma + 1 + tauAB H 0 (h - 1) at hu43
      simp only [Nat.sub_self]; refine le_trans ?_ (le_max_right _ _); omega
  have h_v1_bd : ∀ h, 2 ≤ h → v h = 1 → u h = h →
      ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) - (tauAB H (u h - 1) (v h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ) ((mb : ℤ) - w) := fun h hh hv1 huh => by
    rw [hv1, huh, hy1]
    by_cases hx0 : countGe a' h = 0
    · refine le_trans ?_ (le_max_left _ _); rw [hx0]; omega
    · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh
        (by change 1 ≤ countGe a' h; omega) hb_not
      change countGe a' h + t ≤ mb + 1 + tauAB H (h - 1) 0 at hu43
      simp only [Nat.sub_self]; refine le_trans ?_ (le_max_right _ _); omega
  have h2_bd_pos : 1 ≤ x2 → 1 ≤ y2 →
      ((countGe a' (u 2) + countGe b' (v 2) - 1 : ℕ) : ℤ) -
        (tauAB H (u 2 - 1) (v 2 - 1) : ℤ) - (w : ℤ) ≤ (max ma mb : ℤ) - w := fun hx2p hy2p => by
    have ⟨hu2, _, hv2, _, hsum⟩ := huv 2 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
    have hch : (u 2 = 1 ∧ v 2 = 2) ∨ (u 2 = 2 ∧ v 2 = 1) := by omega
    rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hx1]; simp only [Nat.sub_self]
      have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl (by change 1 ≤ y2; exact hy2p) ha_not
      change y2 + s ≤ ma + 1 + tauAB H 0 (2 - 1) at hu43; omega
    · rw [h1, h2, hy1]; simp only [Nat.sub_self]
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl (by change 1 ≤ x2; exact hx2p) hb_not
      change x2 + t ≤ mb + 1 + tauAB H (2 - 1) 0 at hu43; omega
  have hD_info := huv D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hD_uv2 : 2 ≤ u D ∧ 2 ≤ v D := ⟨by omega, by omega⟩
  by_cases hsmall : x2 + y2 ≤ w + 1
  · refine gap2_peel_to_sum_le (by omega) H (fun h => countGe a' (u h) + countGe b' (v h) - 1)
      (fun h => u h - 1) (fun h => v h - 1)
      (fun h hh => by have := huv h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩); omega) ?_
    refine Finset.sum_nonpos (fun h hh => ?_)
    by_cases h1 : h = 1
    · subst h1; simp only [↓reduceIte]; exact le_trans hf1_bd (by omega)
    · simp only [h1, ↓reduceIte]
      have ⟨hu1, _, hv1, _, hsum⟩ := huv h hh
      by_cases hu_eq1 : u h = 1
      · have := h_u1_bd h (by have := (Finset.mem_Icc.mp hh).1; omega) hu_eq1 (by omega); omega
      · by_cases hv_eq1 : v h = 1
        · have := h_v1_bd h (by have := (Finset.mem_Icc.mp hh).1; omega) hv_eq1 (by omega); omega
        · have := countGe_antitone_nat a' (show 2 ≤ u h by omega)
          have := countGe_antitone_nat b' (show 2 ≤ v h by omega); omega
  push Not at hsmall
  have hx2_pos : 1 ≤ x2 := by omega
  have hy2_pos : 1 ≤ y2 := by omega
  have hf1_m1 : ((countGe a' (u 1) + countGe b' (v 1) - 1 : ℕ) : ℤ) - (matchingNum H : ℤ) - (w : ℤ) ≤ -1 :=
    le_trans hf1_bd (by omega)
  by_cases hgt : gap2Q w bstar 2 < max x2 y2
  · exact gap2_nf_case1 hD hw ha₁ hb₁ hb hb7 ha hb_val hArr hK hK_odd hKs₁ hbstar u v huv hopt
      hs ht ha_not hb_not hx1 hy1 hma3 hmb3 hma_lt hmb_lt hsmall hgt hf1_m1 h_u1_bd h_v1_bd h2_bd_pos
  · push Not at hgt
    have hx2q : x2 ≤ gap2Q w bstar 2 := le_trans (le_max_left _ _) hgt
    have hy2q : y2 ≤ gap2Q w bstar 2 := le_trans (le_max_right _ _) hgt
    have hD_q2 := gap2_layer_uv_le_q2_bound (by omega : 6 ≤ w)
      (by omega : bstar < w) ha hb_val hArr hK hw_eq hKs₁ hbstar hD_uv2.1 hD_uv2.2 hx2q hy2q
    dsimp only at hD_q2
    have hmid_gen : ∀ h ∈ Finset.Icc 4 (D - 1),
        ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) -
          (tauAB H (u h - 1) (v h - 1) : ℤ) - (w : ℤ) ≤
        max (-1 : ℤ)
          (max (((x2 + min (gap2Q w bstar (h - 1)) (min y3 (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
            (max (((y2 + min (gap2Q w bstar (h - 1)) (min x3 (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
              (if h = 5 then (((min x3 (gap2Q w bstar 3) + min y3 (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
               else if h = 6 then max (((min (min x3 (gap2Q w bstar 3)) (gap2Q w bstar 4) + min y3 (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
                 (((min x3 (gap2Q w bstar 3) + min (min y3 (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
               else -1))) := fun h hh => by
      have hh4 := (Finset.mem_Icc.mp hh).1
      have hhD : h ≤ D := le_trans (Finset.mem_Icc.mp hh).2 (Nat.sub_le D 1)
      have ⟨hu1, _, hv1, _, hsum⟩ := huv h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 4) hh4, hhD⟩)
      clear hD_q2 hf1_bd hf1_m1 h2_bd_pos hD_info
      by_cases hu_eq1 : u h = 1
      · exact le_trans (h_u1_bd h (by omega) hu_eq1 (by omega)) (max_le (le_max_left _ _) (le_trans (by omega) (le_max_left _ _)))
      · by_cases hv_eq1 : v h = 1
        · exact le_trans (h_v1_bd h (by omega) hv_eq1 (by omega)) (max_le (le_max_left _ _) (le_trans (by omega) (le_max_left _ _)))
        · have hm := gap2_layer_mid_uv2_bound hD hw hb hh4 ⟨by omega, by omega⟩ hsum ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
          dsimp only at hm
          rw [show min (countGe a' 2) (gap2Q w bstar 2) = x2 from min_eq_left hx2q,
            show min (countGe b' 2) (gap2Q w bstar 2) = y2 from min_eq_left hy2q] at hm
          exact hm
    by_cases h3_22 : u 3 = 2 ∧ v 3 = 2
    · let α : ℕ → ℕ := fun h => if h = 3 then (bestTau3 H).1 else u h - 1
      let β : ℕ → ℕ := fun h => if h = 3 then (bestTau3 H).2 else v h - 1
      refine gap2_peel_to_sum_le (by omega) H (fun h => countGe a' (u h) + countGe b' (v h) - 1) α β
        (fun h hh => by
          dsimp only [α, β]; split_ifs with h3e
          · subst h3e; exact bestTau3_sum H
          · have := huv h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩); omega) ?_
      have hαβ_eq : ∀ h, h ≠ 3 → α h = u h - 1 ∧ β h = v h - 1 := fun h hne => by dsimp only [α, β]; simp [hne]
      have h3_0 : ((countGe a' (u 3) + countGe b' (v 3) - 1 : ℕ) : ℤ) - (tauAB H (α 3) (β 3) : ℤ) - (w : ℤ) ≤
          ((x2 + y2 - 1 : ℕ) : ℤ) - w := by rw [h3_22.1, h3_22.2]; omega
      have h3_a : 1 ≤ min y3 (gap2Q w bstar 3) → ((countGe a' (u 3) + countGe b' (v 3) - 1 : ℕ) : ℤ) - (tauAB H (α 3) (β 3) : ℤ) - (w : ℤ) ≤
          ((x2 + y2 - 1 : ℕ) : ℤ) - ((min y3 (gap2Q w bstar 3) + s - ma - 1 : ℕ) : ℤ) - w := fun hy => by
        have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ y3; exact le_trans hy (min_le_left _ _)) ha_not
        change y3 + s ≤ ma + 1 + tauAB H 0 (3 - 1) at hu43; simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43
        have hbest : tauAB H 0 2 ≤ tauAB H (α 3) (β 3) := by dsimp only [α, β]; simp only [↓reduceIte]; exact le_bestTau3_02 H
        rw [h3_22.1, h3_22.2]; omega
      have h3_b : 1 ≤ min x3 (gap2Q w bstar 3) → ((countGe a' (u 3) + countGe b' (v 3) - 1 : ℕ) : ℤ) - (tauAB H (α 3) (β 3) : ℤ) - (w : ℤ) ≤
          ((x2 + y2 - 1 : ℕ) : ℤ) - ((min x3 (gap2Q w bstar 3) + t - mb - 1 : ℕ) : ℤ) - w := fun hx => by
        have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ x3; exact le_trans hx (min_le_left _ _)) hb_not
        change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43; simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43
        have hbest : tauAB H 2 0 ≤ tauAB H (α 3) (β 3) := by dsimp only [α, β]; simp only [↓reduceIte]; exact le_bestTau3_20 H
        rw [h3_22.1, h3_22.2]; omega
      by_cases hD7 : D ≤ 7 ∨ min a₁ b₁ = 3
      · exact gap2_nf_case2b_bstar1 hD hw (hD7.elim hb7 hb3) hx2s hs hy2t ht hx2q hy2q hsmall hma3 hmb3
          u v hD_uv2 hD_info.2.2.2.2
          (fun h => if h = 1 then ((countGe a' (u 1) + countGe b' (v 1) - 1 : ℕ) : ℤ) - (matchingNum H : ℤ)
            else ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) - (tauAB H (α h) (β h) : ℤ))
          (by simp only [↓reduceIte]; exact hf1_bd)
          (by simp only [show ¬(2 = 1) by decide, ↓reduceIte, (hαβ_eq 2 (by decide)).1, (hαβ_eq 2 (by decide)).2]; exact h2_bd_pos hx2_pos hy2_pos)
          (by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_0)
          (fun hy => by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_a hy)
          (fun hx => by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_b hx)
          (fun h hh => by
            have hne1 : h ≠ 1 := by have := (Finset.mem_Icc.mp hh).1; omega
            have hne3 : h ≠ 3 := by have := (Finset.mem_Icc.mp hh).1; omega
            simp only [hne1, ↓reduceIte, (hαβ_eq h hne3).1, (hαβ_eq h hne3).2]; exact hmid_gen h hh)
          (by simp only [show D ≠ 1 by omega, ↓reduceIte, (hαβ_eq D (by omega)).1, (hαβ_eq D (by omega)).2]; exact hD_q2)
      · push Not at hD7
        exact gap2_nf_case2b_large (by omega) hw hb hx2s hs hy2t ht hx2q hy2q hsmall hma3 hmb3
          u v ⟨by omega, by omega⟩ hD_info.2.2.2.2
          (fun h => if h = 1 then ((countGe a' (u 1) + countGe b' (v 1) - 1 : ℕ) : ℤ) - (matchingNum H : ℤ)
            else ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) - (tauAB H (α h) (β h) : ℤ))
          (by simp only [↓reduceIte]; exact hf1_bd)
          (by simp only [show ¬(2 = 1) by decide, ↓reduceIte, (hαβ_eq 2 (by decide)).1, (hαβ_eq 2 (by decide)).2]; exact h2_bd_pos hx2_pos hy2_pos)
          (by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_0)
          (fun hy => by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_a hy)
          (fun hx => by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_b hx)
          (fun h hh => by
            have hne1 : h ≠ 1 := by have := (Finset.mem_Icc.mp hh).1; omega
            have hne3 : h ≠ 3 := by have := (Finset.mem_Icc.mp hh).1; omega
            simp only [hne1, ↓reduceIte, (hαβ_eq h hne3).1, (hαβ_eq h hne3).2]; exact hmid_gen h hh)
          (by simp only [show D ≠ 1 by omega, ↓reduceIte, (hαβ_eq D (by omega)).1, (hαβ_eq D (by omega)).2]; exact hD_q2)
    · refine gap2_peel_to_sum_le (by omega) H (fun h => countGe a' (u h) + countGe b' (v h) - 1)
        (fun h => u h - 1) (fun h => v h - 1)
        (fun h hh => by have := huv h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩); omega) ?_
      have h2_2a : ((countGe a' (u 2) + countGe b' (v 2) - 1 : ℕ) : ℤ) -
          (tauAB H (u 2 - 1) (v 2 - 1) : ℤ) - (w : ℤ) ≤ -(((min x2 y2 - 1) / 3 : ℕ) : ℤ) := by
        have := h2_bd_pos hx2_pos hy2_pos
        clear hmid_gen hD_q2 h_u1_bd h_v1_bd hf1_bd hf1_m1 hD_info ha hb_val hArr hK hKs₁ hbstar hopt huv ha'_val hb'_val hnu hnu' ha_not hb_not h2_bd_pos
        omega
      have h3_bd : ((countGe a' (u 3) + countGe b' (v 3) - 1 : ℕ) : ℤ) -
          (tauAB H (u 3 - 1) (v 3 - 1) : ℤ) - (w : ℤ) ≤ -(((min x2 y2 - 1) / 3 : ℕ) : ℤ) := by
        clear hmid_gen hD_q2 h_u1_bd h_v1_bd hf1_bd hf1_m1 hD_info h2_bd_pos h2_2a
        have ⟨hu3, _, hv3, _, hsum⟩ := huv 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
        have hch : (u 3 = 1 ∧ v 3 = 3) ∨ (u 3 = 3 ∧ v 3 = 1) := by omega
        rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hy3_pos : 1 ≤ y3 := by
            have hop := hopt 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 2 2 (by decide) (by omega) (by decide) (by omega) rfl
            change x2 + y2 ≤ countGe a' (u 3) + countGe b' (v 3) at hop; rw [h1, h2, hx1] at hop
            clear ha hb_val hArr hK hKs₁ hbstar hopt huv ha'_val hb'_val hnu hnu' ha_not hb_not; omega
          have hu43 := u43_m_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ y3; exact hy3_pos) ha_not
          change y3 + s ≤ ma + 1 + tauAB H 0 (3 - 1) at hu43
          rw [h1, h2, hx1]; simp only [Nat.sub_self]
          clear ha hb_val hArr hK hKs₁ hbstar hopt huv ha'_val hb'_val hnu hnu' ha_not hb_not; omega
        · have hx3_pos : 1 ≤ x3 := by
            have hop := hopt 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 2 2 (by decide) (by omega) (by decide) (by omega) rfl
            change x2 + y2 ≤ countGe a' (u 3) + countGe b' (v 3) at hop; rw [h1, h2, hy1] at hop
            clear ha hb_val hArr hK hKs₁ hbstar hopt huv ha'_val hb'_val hnu hnu' ha_not hb_not; omega
          have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ x3; exact hx3_pos) hb_not
          change x3 + t ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
          rw [h1, h2, hy1]; simp only [Nat.sub_self]
          clear ha hb_val hArr hK hKs₁ hbstar hopt huv ha'_val hb'_val hnu hnu' ha_not hb_not; omega
      exact gap2_nf_case2a hD hw ha₁ hb₁ hab hb hb7 hb3 hx2q hy2q hsmall u v hD_uv2 hD_info.2.1 hD_info.2.2.2.1 hD_info.2.2.2.2
        (fun h => if h = 1 then ((countGe a' (u 1) + countGe b' (v 1) - 1 : ℕ) : ℤ) - (matchingNum H : ℤ)
          else ((countGe a' (u h) + countGe b' (v h) - 1 : ℕ) : ℤ) - (tauAB H (u h - 1) (v h - 1) : ℤ))
        (by simp only [↓reduceIte]; exact hf1_m1)
        (by simp only [show ¬(2 = 1) by decide, ↓reduceIte]; exact h2_2a)
        (by simp only [show ¬(3 = 1) by decide, ↓reduceIte]; exact h3_bd)
        (fun h hh => by simp only [show h ≠ 1 by have := (Finset.mem_Icc.mp hh).1; omega, ↓reduceIte]; exact hmid_gen h hh)
        (by simp only [show D ≠ 1 by omega, ↓reduceIte]; exact hD_q2)

end Erdos561
