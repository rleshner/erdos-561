module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryBounds
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelTight

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. `k = 0` Shift-Cancellation Upper Bounds via `w.a', w.b'` -/

lemma fitBdry_k0_UV_le_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    {h : ℕ} (hh : 1 ≤ h) (hpos : 1 ≤ layerW ctx.F h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤
        ctx.Δ + (countGe (a.drop w.W₁) U + countGe (b.drop (w.W₂ + ctx.X.card)) V - 1) := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh hpos
  have hx₀d := ctx.hS x₀ hx₀S
  have hx₁d := ctx.hS x₁ hx₁S
  have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
  have ha'U : countGe (a.drop w.W₁) U = countGe ctx.n U - x₀ - w.W₁ := by
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : countGe (b.drop (w.W₂ + ctx.X.card)) V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]; omega
  have hsumΔ := w.hsumΔ
  have hKcard := w.hK_card
  change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V ⊢
  exact ⟨U, V, hU1, hV1, by omega, by omega⟩

/-- A row above the baseline has a positive source, so its width pays the full unit offset. -/
lemma fitBdry_k0_active_source {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {a b : List ℕ} (mem : (a, b) ∈ ctx.F) {h : ℕ} (hh : 1 ≤ h)
    (active : ctx.Δ < layerW ctx.F h + w.w_star) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (a.drop w.W₁) u + countGe (b.drop (w.W₂ + ctx.X.card)) v ∧
      layerW ctx.F h + w.w_star + 1 ≤
        ctx.Δ + countGe (a.drop w.W₁) u + countGe (b.drop (w.W₂ + ctx.X.card)) v := by
  have hw : w.w_star ≤ ctx.Δ := by have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  obtain ⟨u, v, hu, hv, eq, bound⟩ := fitBdry_k0_UV_le_ab w hk0 mem hh (by omega)
  exact ⟨u, v, hu, hv, eq, by omega, by omega⟩

lemma fitBdry_k0_UV_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0)
    {h : ℕ} (hh : 1 ≤ h) (hpos : 1 ≤ layerW ctx.F h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  exact fitBdry_k0_UV_le_ab w hk0 w.hmem hh hpos

lemma fitBdry_k0_W1_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0) :
    layerW ctx.F 1 + w.w_star ≤ ctx.Δ + w.a'.length + w.b'.length - 1 := by
  by_cases hpos : 1 ≤ layerW ctx.F 1
  · obtain ⟨U, V, hU1, hV1, hUV, hle⟩ := fitBdry_k0_UV_le w hk0 le_rfl hpos
    have hU : U = 1 := by omega
    have hV : V = 1 := by omega
    subst hU; subst hV
    rw [ns_countGe_one_eq_length w.ha', ns_countGe_one_eq_length w.hb'] at hle
    have ha1 := isValidSeq_length_pos w.ha'
    have hb1 := isValidSeq_length_pos w.hb'
    omega
  · have hsumΔ := w.hsumΔ
    have ha1 := isValidSeq_length_pos w.ha'
    have hb1 := isValidSeq_length_pos w.hb'
    dsimp only [TrappedWitness.w_star] at *
    omega

/-! ### 2. Universal Degree-`M` Peeling `E_Z` Bound & `dpZ` Closure -/

lemma layerW_shiftFam_drop_card_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hh : 1 ≤ h) :
    ∀ t : ℕ, layerW (shiftFam n m d S k) h ≤
      t + layerW (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) h := by
  intro t
  rw [layerW_shiftFam_full_shift hn hm hS t hh]
  omega

end Erdos561
