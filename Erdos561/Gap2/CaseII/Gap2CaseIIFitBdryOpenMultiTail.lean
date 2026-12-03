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

/-- Peel an untrapped prefix, skip its successor, and credit every high layer below
the component budget. Mixed layers are covered by the degree split at their own shift. -/
theorem fitBdry_open_multi_tail_close {c : CaseIICtx} {j M : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hk : c.k = 0)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hM : 1 ≤ M) (hMD : M + 1 ≤ c.D)
    (hlow : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ + layerW c.F' h)
    (hpay : layerW c.F (M + 1) + (∑ h ∈ Icc (M + 2) c.D, fitBdryMultiTailCost w h) ≤
      c.Δ + c.Bonus + ∑ h ∈ Icc (M + 2) c.D, (c.Δ - layerW c.F h)) : c.Goal := by
  classical
  have hp (h : ℕ) (hh : h ∈ Icc (M + 2) c.D) :=
    fitBdry_open_multi_tail_at w o hk hno (mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ M + 2) (mem_Icc.mp hh).1, (mem_Icc.mp hh).2⟩)
  let α := fun h => if hh : h ∈ Icc (M + 2) c.D then (hp h hh).choose else 0
  let β := fun h => if hh : h ∈ Icc (M + 2) c.D then (hp h hh).choose_spec.choose else 0
  have spec (h : ℕ) (hh : h ∈ Icc (M + 2) c.D) : α h + β h = h - 1 ∧
      layerW c.F h + (c.Δ - layerW c.F h) ≤ c.Δ + tauAB c.H (α h) (β h) + fitBdryMultiTailCost w h := by
    simpa only [α, β, dif_pos hh] using (hp h hh).choose_spec.choose_spec
  apply trig_close_C4_dpAB c hM hMD α β (fun h hh => (spec h hh).1) hlow
  have hsum := Finset.sum_le_sum (fun h hh => (spec h hh).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hsum
  have hcard : c.D + 1 - (M+2) + 1 = c.D - M := by omega
  have hmul := congrArg (fun n => n * c.Δ) hcard
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have he : c.need + c.Bonus = c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  linarith only [hsum, hpay, hmul, he]

private lemma charge_le {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (h : ℕ) :
    fitBdryMultiTailCost w h ≤ w.w_star + 1 - w.a'.length := by
  unfold fitBdryMultiTailCost
  split_ifs
  · exact (min_le_left ..).trans (Nat.sub_le ..)
  · exact Nat.zero_le _

/-- The total debit beyond layer two is at most half the distinguished
component. The largest charged layer bounds the number of lower charges. -/
theorem fitBdry_open_multi_tail_sum {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w) (I : Finset ℕ) (hI : I ⊆ Icc 3 c.D) :
    (∑ h ∈ I, fitBdryMultiTailCost w h) ≤ w.w_star := by
  classical
  let a := w.w_star + 1 - w.a'.length
  let P := I.filter (fun h => 0 < fitBdryMultiTailCost w h)
  have hsub : P ⊆ I := filter_subset ..
  have hsum : (∑ h ∈ I, fitBdryMultiTailCost w h) ≤ P.card * a := by
    calc
      _ = ∑ h ∈ P, fitBdryMultiTailCost w h := (sum_subset hsub (fun h hi hn => by
        by_contra hx
        exact hn (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hx⟩))).symm
      _ ≤ ∑ _ ∈ P, a := sum_le_sum (fun h _ => charge_le w h)
      _ = _ := by simp only [sum_const, smul_eq_mul]
  by_cases hp : P.Nonempty
  · let k := P.max' hp
    have hkm : k ∈ P := P.max'_mem hp
    obtain ⟨hkI, hkpos⟩ := mem_filter.mp hkm
    have hk3 := (mem_Icc.mp (hI hkI)).1
    have hupper : P ⊆ Icc 3 k := fun h hh =>
      mem_Icc.mpr ⟨(mem_Icc.mp (hI (hsub hh))).1, P.le_max' h hh⟩
    have hc := card_le_card hupper
    rw [Nat.card_Icc] at hc
    have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
    have ha : a + w.a'.length = w.w_star + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
    by_cases hk4 : 4 ≤ k
    · have htrip : k ∈ c.T ∧ ¬ IsZOCovered c k ∧
          layerW c.F k + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' k - 1) := by
        by_contra ht
        simp only [fitBdryMultiTailCost, if_neg ht, Nat.lt_irrefl] at hkpos
      have hsmart := fitBdry_open_budget_smart_high top w hs hk4 htrip.2.1 htrip.2.2
      change countGe w.b' k ≤ (w.w_star + 1 + a) / (k + 1) + tauAB c.H 0 (k - 1) at hsmart
      have hbad : c.Δ + tauAB c.H 0 (k - 1) < layerW c.F k :=
        Nat.lt_of_not_ge (fun hle => htrip.2.1 ⟨0, k - 1, Nat.zero_add _, Or.inl rfl, hle⟩)
      have hcnt : 1 ≤ w.a'.length + countGe w.b' k :=
        le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right ..)
      have hq : a + 1 ≤ (w.w_star + 1 + a) / (k + 1) := by
        linarith only [hsmart, hbad, htrip.2.2, ha, Nat.sub_add_cancel hcnt]
      have hprod := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hq
      have hrc : (P.card + 1) * a ≤ (k + 1) * a := Nat.mul_le_mul_right a (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hrc
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a (k+1)] at hprod
      linarith only [hsum, hprod, hrc, hk3]
    · have hr : P.card ≤ 1 := by omega
      have hrc := Nat.mul_le_mul_right a hr
      rw [Nat.one_mul] at hrc
      linarith only [hsum, hrc, ha, isValidSeq_length_pos w.ha']
  · have hnil := not_nonempty_iff_eq_empty.mp hp
    rw [hnil, card_empty, Nat.zero_mul] at hsum
    exact hsum.trans (Nat.zero_le _)

/-- If the component bonus covers twice the largest half-size minus one, every
blue overflow with no competing red fit-boundary closes independently of its trigger. -/
theorem fitBdry_open_multi_bonus_close {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hbonus : 2 * w.w_star ≤ c.Bonus + 1) : c.Goal := by
  let m := c.T.min' c.hT_ne
  have hm : m ∈ c.T := c.T.min'_mem c.hT_ne
  obtain ⟨hm2, hmD⟩ := mem_Icc.mp (mem_trappedLayers_iff.mp hm).1
  let v := c.witness_of_mem_T hm
  have hmax : v.w_star ≤ w.w_star := Nat.div_le_div_right (o.hK_max v.K_star v.hK)
  have hwidth : layerW c.F m ≤ c.Δ + v.w_star - 1 := v.hWh_hi
  have hpos : 1 ≤ c.Δ + v.w_star := le_trans (le_trans (by decide : 1 ≤ 3) (c.hK_bounds v.hK).2.2.1)
    (Nat.le_add_left ..)
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (le_trans (by decide) hm2)
  apply fitBdry_open_multi_tail_close w o top.hk0 hno (M := m - 1) (by omega) (hm1 ▸ hmD)
  · intro h hh
    obtain ⟨h1, hlt⟩ := mem_Icc.mp hh
    exact untrapped_below_min_T c h1 (by change h < m; omega)
  · rw [hm1]
    have hcost := fitBdry_open_multi_tail_sum w top o (Icc (m-1+2) c.D)
      (fun h hh => mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega, (mem_Icc.mp hh).2⟩)
    linarith only [hcost, hwidth, hmax, Nat.sub_add_cancel hpos, hbonus,
      Nat.zero_le (∑ h ∈ Icc (m-1+2) c.D, (c.Δ - layerW c.F h))]

end Erdos561
