module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudget

public section

open Finset

namespace Erdos561

private lemma budget_two_slices {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hsum : u + v = 2 + 1) :
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by omega

private lemma budget_pack_surplus {W Δ w x t p τ : ℕ} (hx : 1 ≤ x) (hp : p ≤ w)
    (hf : W+w ≤ Δ + (x+t-1)) (hτ : x+t ≤ p+1+τ) : W + (w-p) ≤ Δ+τ := by
  have hpos : 1 ≤ x+t := le_trans hx (Nat.le_add_right ..)
  linarith only [hf, hτ, Nat.sub_add_cancel hpos, Nat.sub_add_cancel hp]

/-- If the left-boundary slice at layer 2 fails to dominate, the right-boundary slice
dominates and pays the unused capacity of the exact blue star packing. -/
theorem fitBdry_open_budget_right_surplus {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hx : 1 ≤ countGe w.a' 2)
    (hbad : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hns : ¬ layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1)) :
    layerW ctx.F 2 + (w.w_star - starPackCap w.b' w.K_star.card) ≤ ctx.Δ + tauAB ctx.H 0 1 := by
  have hsum := w.hsumΔ
  have hΔ : w.w_star ≤ ctx.Δ := by
    change w.W₁ + w.w_star + w.W₂ + ctx.X.card = ctx.Δ at hsum
    linarith only [hsum, Nat.zero_le w.W₁, Nat.zero_le w.W₂, Nat.zero_le ctx.X.card]
  have hwpos : 1 ≤ layerW ctx.F 2 := by
    by_contra! hz
    have hzero : layerW ctx.F 2 = 0 := Nat.lt_one_iff.mp hz
    apply hns
    rw [hzero, Nat.zero_add]
    exact le_trans hΔ (Nat.le_add_right ..)
  obtain ⟨u,v,hu,hv,hsumuv,hW⟩ := fitBdry_k0_UV_le w htop.hk0 (by decide : 1 ≤ 2) hwpos
  rcases budget_two_slices hu hv hsumuv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [countGe_one_eq_length w.ha'] at hW
    exact (hns hW).elim
  · rw [countGe_one_eq_length w.hb'] at hW
    have hbad' : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by
      rwa [Nat.add_comm]
    have hτ := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ (by decide : 2 ≤ 2) hx hbad'
    change countGe w.a' 2 + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H 1 0 at hτ
    rw [tauAB_swap] at hτ
    have hp : starPackCap w.b' w.K_star.card ≤ w.w_star := by
      rw [w.hK_card]
      exact starPackCap_le_half w.hb' w.w_star
    exact budget_pack_surplus hx hp hW hτ

end Erdos561
