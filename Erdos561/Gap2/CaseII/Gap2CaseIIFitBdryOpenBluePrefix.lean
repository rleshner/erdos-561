module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBlueSurplus

public section

open Finset

namespace Erdos561

private lemma slice_compare {W w d x y B s z q : ℕ}
    (hdom : W + w ≤ d + (x + y - 1)) (hx : x = 0)
    (hy : y + q ≤ w + s + z) (hz : q < z)
    (hblue : s + (z - q) - 1 ≤ B) (hs : 1 ≤ s) : W ≤ d + B := by
  subst x
  simp only [Nat.zero_add] at hdom
  by_cases h1 : 1 ≤ y
  · have hs1 : 1 ≤ s + (z - q) := le_trans hs (Nat.le_add_right _ _)
    linarith only [hdom, hy, hblue, Nat.sub_add_cancel h1, Nat.sub_add_cancel hs1,
      Nat.sub_add_cancel (Nat.le_of_lt hz)]
  · have hy0 : y = 0 := Nat.eq_zero_of_not_pos h1
    rw [hy0, Nat.zero_sub] at hdom
    linarith only [hdom, Nat.zero_le B, Nat.zero_le w]

private lemma endpoint_compare {W w d x t B : ℕ} (hx : 1 ≤ x) (ht : w + 1 ≤ t)
    (hdom : W + w ≤ d + (x + t - 1)) (hblue : x + (t - w) - 1 ≤ B) : W ≤ d + B := by
  have h1 : 1 ≤ x + t := le_trans hx (Nat.le_add_right _ _)
  have h2 : 1 ≤ x + (t - w) := le_trans hx (Nat.le_add_right _ _)
  linarith only [hdom, hblue, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2,
    Nat.sub_add_cancel (Nat.le_of_lt ht)]

/-- A trigger at `j` dominates the low layers through `M`, allowing either a red star of
height `M` or enough blue surplus to pay for slices whose red count vanishes. -/
theorem fitBdry_blue_prefix_le {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) (ht : w.w_star + 1 ≤ w.b'.length) {M j : ℕ}
    (hMj : M ≤ j) (hj : 2 ≤ j) (hy : gap2Q w.w_star w.b_star j < countGe w.b' j)
    (hcounts : countGe w.b' 2 + gap2Q w.w_star w.b_star j ≤ w.w_star + countGe w.b' j)
    (hend : 1 ≤ countGe w.a' M ∨
      w.b'.length + gap2Q w.w_star w.b_star j ≤ w.w_star + w.a'.length + countGe w.b' j) :
    ∀ h ∈ Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_blue w.K_star) h := by
  obtain ⟨x₀, hx₀, ha, hb⟩ := fitBdry_k0_witness_shift w htop.hk0
  obtain ⟨_, _, _, _, hmt, _⟩ := fitBdry_z_w_and_Fblue_active htop.hk0 w ht
  rw [htop.hk0] at hmt
  have hs := isValidSeq_length_pos w.ha'
  have hs1 : 1 ≤ countGe w.a' 1 := (countGe_one_eq_length w.ha') ▸ hs
  have hj1 : j ≠ 1 := Nat.ne_of_gt hj
  have hmin := min_le_right w.w_star (gap2Q w.w_star w.b_star j)
  intro h hh
  obtain ⟨h1, hM⟩ := mem_Icc.mp hh
  have hhj := le_trans hM hMj
  by_cases hp : 1 ≤ layerW ctx.F h
  · obtain ⟨U, V, hU, hV, hUV, hdom⟩ := fitBdry_k0_UV_le w htop.hk0 h1 hp
    have hVh : V ≤ h := by linarith only [hUV, hU]
    have base := fitBdry_F_blue_ge_uv w htop.hk0 hx₀ ha hb hmt (h := h) (U := 1) (V := h)
      (j := j) h1 le_rfl h1 (Nat.add_comm 1 h) hhj hs1
      (by simpa only [if_neg hj1] using Nat.succ_le_of_lt (lt_of_le_of_lt hmin hy))
    simp only [countGe_one_eq_length w.ha', if_neg hj1] at base
    have base' : w.a'.length + (countGe w.b' j - gap2Q w.w_star w.b_star j) - 1 ≤
        layerW (ctx.F_blue w.K_star) h :=
      le_trans (Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.sub_le_sub_left hmin _) _) _) base
    by_cases hV1 : V = 1
    · subst V
      have hUh : U = h := Nat.add_right_cancel hUV
      subst U
      rw [countGe_one_eq_length w.hb'] at hdom
      by_cases hx : 1 ≤ countGe w.a' h
      · have hred := fitBdry_F_blue_ge_uv w htop.hk0 hx₀ ha hb hmt (h := h) (U := h) (V := 1)
          (j := 1) h1 h1 le_rfl rfl le_rfl hx (by simpa only [if_true, countGe_one_eq_length w.hb'] using ht)
        simp only [if_true, countGe_one_eq_length w.hb'] at hred
        exact endpoint_compare hx ht hdom hred
      · rcases hend with hMpos | hpay
        · exact False.elim (hx (le_trans hMpos (countGe_antitone_nat _ hM)))
        · exact slice_compare hdom (Nat.eq_zero_of_not_pos hx) hpay hy base' hs
    · have hv2 : 2 ≤ V := lt_of_le_of_ne hV (Ne.symm hV1)
      have hpay := le_trans (Nat.add_le_add_right (countGe_antitone_nat w.b' hv2) _) hcounts
      by_cases hx : 1 ≤ countGe w.a' U
      · exact fitBdry_blue_lower_slice_surplus htop w ht h1 hU hV hUV
          (le_trans hVh hhj) hj hx hy hdom (credit := 0) (by simpa only [Nat.zero_add] using hpay)
      · exact slice_compare hdom (Nat.eq_zero_of_not_pos hx)
          (by linarith only [hpay, Nat.zero_le w.a'.length]) hy base' hs
  · rw [Nat.eq_zero_of_not_pos hp]
    exact Nat.zero_le _

end Erdos561
