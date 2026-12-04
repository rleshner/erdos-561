module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1Core

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Swap-invariant summary of an `IsNoTrigBounded` trapped witness at layer `s` on either `c` or `c.swap`. -/
structure NoTrigSummary (c : CaseIICtx) (K_max : Finset (Fin c.N)) (s : ℕ) where
  u : ℕ
  v : ℕ
  hu2 : 2 ≤ u
  hv2 : 2 ≤ v
  huv : u + v = s + 1
  x : ℕ
  y : ℕ
  hx_lo : 2 ≤ x
  hy_lo : 2 ≤ y
  hx_hi : x ≤ (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / (u + 1)
  hy_hi : y ≤ (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / (v + 1)
  hE_eq : layerW c.F s - c.Δ = x + y - 1 - K_max.card / 2
  hE_pos : 1 ≤ layerW c.F s - c.Δ
  hbase : layerW c.F s ≤ c.Δ + tauAB c.H (u - 1) (v - 1)
  hself : 5 ≤ s → layerW c.F s + (layerW c.F s - c.Δ) ≤ c.Δ + tauAB c.H (u - 1) (v - 1)
  hE_halfb : 6 ≤ s →
    layerW c.F s - c.Δ ≤ (bdryDef c.G c.D K_max - 1) / 2 ∧
    (bdryDef c.G c.D K_max = 0 → layerW c.F s - c.Δ = 0)
  hbRB : ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ bdryDef c.G c.D K_max ∧
    (bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G_R + G_B) + 1) ∧
    (∀ t, t ≤ 2 * (K_max.card / 2) + 1 → t < y + G_B →
      (2 * (K_max.card / 2) + 1 - t + (b_R - t)) / (u + 1) < x + G_R →
      layerW c.F s + (K_max.card / 2 + G_R + G_B - (2 * (K_max.card / 2) + 1 - t + (b_R - t)) / (u + 1) - t) ≤
        c.Δ + tauAB c.H (u - 1) (v - 1)) ∧
    (∀ t, t ≤ 2 * (K_max.card / 2) + 1 → t < x + G_R →
      (2 * (K_max.card / 2) + 1 - t + (b_B - t)) / (v + 1) < y + G_B →
      layerW c.F s + (K_max.card / 2 + G_R + G_B - (2 * (K_max.card / 2) + 1 - t + (b_B - t)) / (v + 1) - t) ≤
        c.Δ + tauAB c.H (u - 1) (v - 1))

def NoTrigSummary.of_witness {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} {s : ℕ} (w : TrappedWitness c s)
    (hK : w.K_star = K_max) (hNT : IsNoTrigBounded w) : NoTrigSummary c K_max s :=
  have hw_eq : w.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK]
  have hb_eq : w.b_star = bdryDef c.G c.D K_max := by simp [TrappedWitness.b_star, hK]
  have ⟨hsub, hpos⟩ := w.hWh_sub_Δ
  have hx_lo : 2 ≤ w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  { u := w.u, v := w.v, hu2 := hNT.1, hv2 := hNT.2.1, huv := w.huv
    x := w.x_u, y := w.y_v, hx_lo := hx_lo, hy_lo := w.hyv_lo
    hx_hi := by have := hNT.2.2.1; rw [hw_eq, hb_eq] at this; exact this
    hy_hi := by have := hNT.2.2.2; rw [hw_eq, hb_eq] at this; exact this
    hE_eq := by rw [hw_eq] at hsub; exact hsub
    hE_pos := by omega
    hbase := noTrig_layerW_le_add_tauAB c w.hhT w hNT.1 hNT.2.1
    hself := fun hs5 => noTrig_ge5_surp_ge_E htop hs5 w hNT
    hE_halfb := fun hs6 => by
      have h := stage1_noTrig_ge6_E_le_halfb hs6 w hK hNT
      exact ⟨h.1, fun h0 => by have := h.2 h0; omega⟩
    hbRB := by
      obtain ⟨G_R, G_B, b_R, b_B, hbRB, hbG, _, hR, hB⟩ := witness_multi_smart_bRB_full htop w hNT.1 hNT.2.1
      rw [hb_eq] at hbRB hbG; rw [hw_eq] at hR hB
      exact ⟨G_R, G_B, b_R, b_B, hbRB, hbG, hR, hB⟩ }

def NoTrigSummary.swap {c : CaseIICtx} {K_max : Finset (Fin c.N)} {s : ℕ}
    (h : NoTrigSummary c K_max s) : NoTrigSummary c.swap K_max s :=
  have hW : layerW c.swap.F s = layerW c.F s := swap_layerW_F c s
  have hτ : tauAB c.swap.H (h.u - 1) (h.v - 1) = tauAB c.H (h.u - 1) (h.v - 1) := rfl
  { u := h.u, v := h.v, hu2 := h.hu2, hv2 := h.hv2, huv := h.huv
    x := h.x, y := h.y, hx_lo := h.hx_lo, hy_lo := h.hy_lo
    hx_hi := h.hx_hi, hy_hi := h.hy_hi
    hE_eq := by rw [hW]; exact h.hE_eq
    hE_pos := by rw [hW]; exact h.hE_pos
    hbase := by rw [hW, hτ]; exact h.hbase
    hself := fun hs5 => by rw [hW, hτ]; exact h.hself hs5
    hE_halfb := fun hs6 => by rw [hW]; exact h.hE_halfb hs6
    hbRB := by
      obtain ⟨G_R, G_B, b_R, b_B, hbRB, hbG, hR, hB⟩ := h.hbRB
      refine ⟨G_R, G_B, b_R, b_B, hbRB, hbG, ?_, ?_⟩
      · intro t ht1 ht2 ht3; rw [hW, hτ]; exact hR t ht1 ht2 ht3
      · intro t ht1 ht2 ht3; rw [hW, hτ]; exact hB t ht1 ht2 ht3 }

/-- Close a red remainder whose first trapped layer precedes the trigger. -/
abbrev EarlyRedRemainderClose (c : CaseIICtx) (K : Finset (Fin c.N)) (t : ℕ) : Prop :=
  ∀ (w : TrappedWitness c t) {r : ℕ}, w.K_star = K → 2 ≤ w.u → 2 ≤ w.v →
    gap2Q w.w_star w.b_star w.u < w.x_u →
    min w.u w.v + 1 ≤ r → r < t →
    c.Δ + layerW (c.F_red K) r < layerW c.F r →
    (∀ h ∈ Finset.Icc 1 (r - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K) h) →
    c.Δ + (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) +
      c.Bonus < layerW c.F r → c.Goal

/-- The early red continuation restricted to a fixed orientation. -/
abbrev EarlyRedCaseAt (c : CaseIICtx) : Prop :=
  ∀ (K : Finset (Fin c.N)) (t : ℕ),
      CaseIITopData c → ¬ HasFitBdry c → K ∈ c.Ks →
      (∀ L ∈ c.Ks, L.card ≤ K.card) → ¬ IsZOCovered c t →
      (∀ h ∈ c.T, t < h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c K h)) →
      EarlyRedRemainderClose c K t

end

end Erdos561
