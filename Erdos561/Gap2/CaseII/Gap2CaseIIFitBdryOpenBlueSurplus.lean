module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2Gt

public section

open SimpleGraph Finset

namespace Erdos561

/-- Apply the surplus at a triggering blue index to a dominating slice at a lower blue index. -/
theorem fitBdry_blue_lower_slice_surplus {c : CaseIICtx} (top : CaseIITopData c)
    {h₀ : ℕ} (w : TrappedWitness c h₀) (ht : w.w_star + 1 ≤ w.b'.length)
    {h U V j credit : ℕ} (hh : 1 ≤ h) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (huv : U + V = h + 1) (hvj : V ≤ j) (hj : 2 ≤ j)
    (hx : 1 ≤ countGe w.a' U)
    (hy : gap2Q w.w_star w.b_star j < countGe w.b' j)
    (hdom : layerW c.F h + w.w_star ≤ c.Δ + (countGe w.a' U + countGe w.b' V - 1))
    (hpay : credit + countGe w.b' V + gap2Q w.w_star w.b_star j ≤ w.w_star + countGe w.b' j) :
    layerW c.F h + credit ≤ c.Δ + layerW (c.F_blue w.K_star) h := by
  have hb := fitBdry_bstar_lt_wstar top w
  have hmul := gap2Q_mul_le w.w_star w.b_star j
  have h3j : 3 ≤ j + 1 := Nat.succ_le_succ hj
  have h3 := Nat.mul_le_mul_right (gap2Q w.w_star w.b_star j) h3j
  have hqw : gap2Q w.w_star w.b_star j ≤ w.w_star := by linarith only [h3, hmul, hb]
  obtain ⟨x₀, hx₀, ha, hb'⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨_, _, _, _, hactive, _⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w ht
  rw [top.hk0] at hactive
  have hj1 : j ≠ 1 := Nat.ne_of_gt hj
  have hl := fitBdry_F_blue_ge_uv w top.hk0 hx₀ ha hb' hactive hh hu hv huv hvj hx
    (by simpa only [if_neg hj1, min_eq_right hqw] using (Nat.succ_le_of_lt hy))
  simp only [if_neg hj1, min_eq_right hqw] at hl
  have hqadd := Nat.sub_add_cancel (Nat.le_of_lt hy)
  have ha1 : 1 ≤ countGe w.a' U + (countGe w.b' j - gap2Q w.w_star w.b_star j) :=
    le_trans hx (Nat.le_add_right _ _)
  have ha2 : 1 ≤ countGe w.a' U + countGe w.b' V := le_trans hx (Nat.le_add_right _ _)
  linarith only [hl, hqadd, Nat.sub_add_cancel ha1, Nat.sub_add_cancel ha2, hdom, hpay]

end Erdos561
