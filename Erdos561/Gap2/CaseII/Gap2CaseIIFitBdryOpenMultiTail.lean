module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiShift
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetTail

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- A non-ZO layer strictly exceeding the pure blue slice has a degree-split
bound at the actual witness. It applies even if the short red list consists of ones. -/
theorem fitBdry_open_multi_mixed_tau {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hk : c.k = 0)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
    (hbad : ¬ layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) :
    HasTauBound c h := by
  by_cases ht : h ∈ c.T
  · let v := c.witness_of_mem_T ht
    have hv : 2 ≤ v.v := by
      have hv' := hno h ht hn v
      have hp := v.hv1
      omega
    have hu : 2 ≤ v.u := by
      by_contra! hlt
      have hueq : v.u = 1 := le_antisymm (Nat.le_of_lt_succ hlt) v.hu1
      have hveq : v.v = h := by linarith only [v.huv, hueq]
      have width := fitBdry_open_multi_compare_witness w v hk
      rw [hueq, hveq, countGe_one_eq_length w.ha'] at width
      exact hbad width
    exact ⟨v.u - 1, v.v - 1, by have := v.huv; omega, noTrig_layerW_le_add_tauAB c ht v hu hv⟩
  · exact untrapped_hasTauBound c hh ht

/-- Only trapped, non-ZO layers dominated by the pure blue slice incur a charge. -/
@[expose] noncomputable def fitBdryMultiTailCost {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (h : ℕ) : ℕ :=
  if h ∈ c.T ∧ ¬ IsZOCovered c h ∧
      layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1) then
    min (w.w_star + 1 - w.a'.length - excessSum w.a') (layerW c.F h - c.Δ)
  else 0

private lemma pure_cost {W d s y w E τ : ℕ} (hs : s ≤ w) (hs1 : 1 ≤ s) (hE : s + E ≤ w)
    (hss : W + w ≤ d + (s + y - 1)) (hτ : y ≤ 2 * (w + 1 - s) - E + τ) (hd : d ≤ W) :
    W ≤ d + τ + min (w + 1 - s - E) (W - d) := by
  let a := w + 1 - s
  have ha : a + s = w + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hEa : E ≤ a := by linarith only [hE, ha]
  have hE2 : E ≤ 2 * a := by linarith only [hEa, Nat.zero_le a]
  change y ≤ 2 * a - E + τ at hτ
  change W ≤ d + τ + min (a - E) (W - d)
  rw [← Nat.add_min_add_left]
  apply le_min
  · linarith only [hss, hτ, ha, Nat.sub_add_cancel hEa, Nat.sub_add_cancel hE2,
      Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right s y))]
  · linarith only [Nat.sub_add_cancel hd, Nat.zero_le τ]

theorem fitBdry_open_multi_tail_at {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hk : c.k = 0)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) :
    ∃ α β, α + β = h - 1 ∧ layerW c.F h + (c.Δ - layerW c.F h) ≤
      c.Δ + tauAB c.H α β + fitBdryMultiTailCost w h := by
  by_cases hd : layerW c.F h ≤ c.Δ
  · refine ⟨0, h - 1, Nat.zero_add _, ?_⟩
    linarith only [Nat.sub_add_cancel hd, Nat.zero_le (tauAB c.H 0 (h - 1)), Nat.zero_le (fitBdryMultiTailCost w h)]
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hd), Nat.add_zero]
  by_cases hpaid : h ∈ c.T ∧ ¬ IsZOCovered c h ∧
      layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)
  · have hss := hpaid.2.2
    have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
    have hE : w.a'.length + excessSum w.a' ≤ w.w_star := by
      linarith only [fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO, Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
    refine ⟨0, h - 1, Nat.zero_add _, ?_⟩
    rw [fitBdryMultiTailCost, if_pos hpaid]
    exact pure_cost hs (isValidSeq_length_pos w.ha') hE hss (fitBdry_U_bound w o.hfitA (mem_Icc.mp hh).1)
      (Nat.le_of_not_ge hd)
  have htau : HasTauBound c h := by
    by_cases ht : h ∈ c.T
    · by_cases hn : IsZOCovered c h
      · exact hn.toHasTauBound
      exact fitBdry_open_multi_mixed_tau w hk hno hh hn (fun hss => hpaid ⟨ht, hn, hss⟩)
    · exact untrapped_hasTauBound c hh ht
  obtain ⟨α, β, hab, hle⟩ := htau
  exact ⟨α, β, hab, le_trans hle (Nat.le_add_right ..)⟩

end Erdos561
