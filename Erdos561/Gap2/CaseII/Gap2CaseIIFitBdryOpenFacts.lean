module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Witness slice lower bound (`k = 0`): every slice `(U, V)` of the witness pair with both
counts positive is realised in `ctx.F`, so `x_U + y_V - 1 - w* ≤ layerW ctx.F h - Δ`. -/
lemma fitBdry_open_slice_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {h U V : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hUV : U + V = h + 1) (hx : 1 ≤ countGe w.a' U) (hy : 1 ≤ countGe w.b' V) :
    ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ≤ layerW ctx.F h + w.w_star := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have ha'U : countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
    omega
  have hx₀d := ctx.hS x₀ hx₀S
  have hge := layerW_shiftFam_ge_of_UV ctx.hn ctx.hm ctx.hS hx₀S (k := ctx.k) hh hU1 hV1
    (by rw [hk0]; omega) (by omega) (by omega)
  have hsumΔ := w.hsumΔ
  change countGe ctx.n U + countGe ctx.m V - ctx.d - 1 ≤ layerW ctx.F h at hge
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hx hy ⊢
  omega

/-- `U-4.3` non-ZO restriction: if `b'` does not fit and layer `h` is not ZO-covered, then every
`h`-star of `a'` forces `x_h + t' - 1 - w* < layerW ctx.F h - Δ`. -/
lemma fitBdry_open_nonZO_x_lt {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') {h : ℕ} (hh2 : 2 ≤ h)
    (hnotZO : ¬ IsZOCovered ctx h) (hx : 1 ≤ countGe w.a' h) :
    ctx.Δ + (countGe w.a' h + w.b'.length - 1) < layerW ctx.F h + w.w_star := by
  have hKcard := w.hK_card
  have hnotfitB : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by omega
  have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx hnotfitB
  change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
  by_contra hle
  exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩

/-- `U_R` non-ZO restriction: a non-ZO layer `h` has
`y_h + Δ + 1 ≤ ⌊(|K*| + 1 - s' + b*)/(h + 1)⌋ + layerW ctx.F h`. -/
lemma fitBdry_open_nonZO_UR {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star) {h : ℕ} (hh2 : 2 ≤ h) (hnotZO : ¬ IsZOCovered ctx h) :
    countGe w.b' h + ctx.Δ + 1 ≤
      (w.K_star.card + 1 - w.a'.length + w.b_star) / (h + 1) + layerW ctx.F h := by
  have hUR := fitBdry_UR_bound w hh2 hs_le
  by_contra hle
  exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩

/-- `F'` realises the witness slice `(h, 1)` through the split `x₀ + W₁`:
`x_h + (t' - w*) - 1 ≤ layerW ctx.F' h` whenever `x_h ≥ 1` and `w* < t'`. -/
lemma fitBdry_open_F'_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {h : ℕ} (hh : 1 ≤ h) (hx : 1 ≤ countGe w.a' h)
    (ht : w.w_star + 1 ≤ w.b'.length) :
    countGe w.a' h + (w.b'.length - w.w_star) - 1 ≤ layerW ctx.F' h := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have ha'U : countGe w.a' h = countGe ctx.n h - x₀ - w.W₁ := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) h]; omega
  have hb'1 : countGe w.b' 1 = countGe ctx.m 1 - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) 1]
    omega
  rw [ns_countGe_one_eq_length w.hb'] at hb'1
  have hx₀d := ctx.hS x₀ hx₀S
  have hz := fitBdry_shift_mem_S' w hx₀S
  have hsumΔ := w.hsumΔ
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'1 hx ht ⊢
  have hge := layerW_shiftFam_ge_of_UV ctx.hn ctx.hm ctx.hS' hz (k := ctx.k) (U := h) (V := 1) hh
    hh le_rfl (by rw [hk0]) (by dsimp only [TrappedWitness.W₁]; omega)
    (by dsimp only [TrappedWitness.W₁, CaseIICtx.Δ] at *; omega)
  change countGe ctx.n h + countGe ctx.m 1 - (ctx.d + ctx.Δ) - 1 ≤ layerW ctx.F' h at hge
  dsimp only [CaseIICtx.Δ] at hge hsumΔ
  omega

end Erdos561
