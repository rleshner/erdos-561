module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCore
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigB2
public import Erdos561.Gap2.CaseII.Gap2CaseIISwapRem

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- From `ctx.hK_bounds`: for every `K ∈ ctx.Ks`, `3 * b + 2 ≤ 2 * w`, and if `b` is odd then `3 * b + 3 ≤ 2 * w`. -/
lemma hK_bounds_3b_add2_le (ctx : CaseIICtx) {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    3 * bdryDef ctx.G ctx.D K + 2 ≤ 2 * (K.card / 2) ∧
    (bdryDef ctx.G ctx.D K % 2 = 1 → 3 * bdryDef ctx.G ctx.D K + 3 ≤ 2 * (K.card / 2)) := by
  have ⟨h3b, hpar, _, hD2w⟩ := ctx.hK_bounds hK
  exact ⟨by omega, fun hodd => by omega⟩

/-- Under `¬ HasFitBdry ctx`, layer `2` is always `IsZOCovered ctx 2`. -/
lemma isZOCovered_two_of_noFB (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) :
    IsZOCovered ctx 2 :=
  isZOCovered_at_two_of_hasTauBound ctx
    (trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨le_rfl, by have := ctx.hD5; omega⟩))

/-- `M = 1` + `tau_{1,1}` 1-skip wrapper carrying surpluses on layer `2`, `Icc 4 (s - 1)`, and `Icc (s + 1) D`. -/
theorem trig_close_M1_tau11_skip_all (ctx : CaseIICtx) {s α₂ β₂ S₂ : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hsum2 : α₂ + β₂ = 1) (hW2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H α₂ β₂)
    (surpMid surpHi : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc 4 (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + S₂ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hmid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hmid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hmid h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hmid_sum : (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc 4 (s - 1), (layerW ctx.F h + surpMid h)
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hmid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - 4 = s - 4 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := s) (by omega) hs4 hsD
    have h2 : Finset.Icc 1 3 = insert 1 (insert 2 {3}) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    change _ = layerW ctx.F 1 + (layerW ctx.F 2 + layerW ctx.F 3) +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s + _ at h1
    omega
  have hΔ_sum : 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : 4 + (s - 4) + (ctx.D - s) = ctx.D := by omega
    calc 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = (4 + (s - 4) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hW1, hW2, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- `M = 1` + `tau_{1,1}` 1-skip closure wrapper on `ctx.F'` (`s ∈ Icc 4 D`, `slack = 1`),
carrying both `surpMid` surpluses on `Icc 4 (s - 1)` (ZO) and `surpHi` surpluses on `Icc (s + 1) D`. -/
theorem trig_close_M1_tau11_skip_mid (ctx : CaseIICtx) {s : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hzo2 : IsZOCovered ctx 2)
    (surpMid surpHi : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc 4 (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
  exact trig_close_M1_tau11_skip_all ctx (S₂ := 0) hs4 hsD hsum2
    (by simpa using hW2) surpMid surpHi hmid hhi (by simpa using hpay)

end

end Erdos561
