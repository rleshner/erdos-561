module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetTail

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma budget_single_slice {W Δ w s y c : ℕ}
    (hs : 1 ≤ s) (hc : c + s = w + 1)
    (hss : W + w ≤ Δ + (s + y - 1)) : W + c ≤ Δ + y := by
  have hp : 1 ≤ s + y := le_trans hs (Nat.le_add_right _ _)
  linarith only [hss, hc, Nat.sub_add_cancel hp]

/-- Maximum per-layer loss from the two independent blue pack obstructions. -/
@[expose] noncomputable def fitBdry_open_budget_cost {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (h : ℕ) : ℕ :=
  let c := w.w_star + 1 - w.a'.length
  min (c - excessSum w.a') (min ((w.w_star + 1 + c) / (h + 1) - c) (countGe w.b' h - c))

theorem fitBdry_open_budget_cost_eq {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (h : ℕ) :
    fitBdry_open_budget_cost w h =
      min (w.w_star+1-w.a'.length-excessSum w.a')
        (min ((w.w_star+1+(w.w_star+1-w.a'.length))/(h+1) - (w.w_star+1-w.a'.length))
          (countGe w.b' h-(w.w_star+1-w.a'.length))) := rfl

private lemma budget_per_layer {W Δ c y q τ E : ℕ}
    (hs : W + c ≤ Δ + y) (hA : y ≤ (2*c-E) + τ) (hB : y ≤ q + τ) :
    W ≤ Δ + τ + min (c-E) (min (q-c) (y-c)) := by
  rw [← Nat.add_min_add_left]
  apply le_min
  · by_cases he : E ≤ c
    · have he2 : E ≤ 2*c := le_trans he (by omega)
      linarith only [hs, hA, Nat.sub_add_cancel he, Nat.sub_add_cancel he2]
    · have hc : 2*c-E ≤ c := Nat.sub_le_iff_le_add.mpr (by omega)
      linarith only [hs, hA, hc, Nat.zero_le (c-E)]
  · rw [← Nat.add_min_add_left]
    apply le_min
    · have hd : q ≤ (q-c) + c := by omega
      linarith only [hs, hB, hd]
    · have hd : y ≤ (y-c) + c := by omega
      linarith only [hs, hd, Nat.zero_le τ]

/-- Credits from layers below the baseline add to the surpluses at layers two and three. -/
theorem fitBdry_open_budget_peel (ctx : CaseIICtx)
    {n m : List ℕ} {d k : ℕ} {A : Finset ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hA : ∀ x ∈ A, x ≤ d) (harr : ArrowsFam ctx.H (shiftFam n m d A k))
    {S₁ : ℕ} (h1 : layerW ctx.F 1 + S₁ ≤ ctx.Δ + layerW (shiftFam n m d A k) 1)
    {S₃ : ℕ} (h3 : layerW ctx.F 3 + S₃ ≤ ctx.Δ + tauAB ctx.H 1 1)
    {S₂ : ℕ} (hf2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H 0 1)
    (debit : ℕ → ℕ)
    (hd : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H 0 (h-1) + debit h)
    (hpay : (∑ h ∈ (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h),
        debit h) + 1 ≤
      S₂ + S₃ + ctx.Bonus + S₁ + ∑ h ∈ Icc 4 ctx.D, (ctx.Δ - layerW ctx.F h)) : ctx.Goal := by
  have hD5 := ctx.hD5
  let α := fun h => if hz : IsZOCovered ctx h then hz.choose else 0
  let β := fun h => if hz : IsZOCovered ctx h then hz.choose_spec.choose else h-1
  have hspec : ∀ h ∈ Finset.Icc 4 ctx.D, α h + β h = h-1 ∧
      (α h = 0 ∨ β h = 0 ∨ (Even (α h) ∧ Even (β h))) := by
    intro h _
    by_cases hz : IsZOCovered ctx h
    · simp only [α, β, dif_pos hz]
      exact ⟨hz.choose_spec.choose_spec.1, hz.choose_spec.choose_spec.2.1⟩
    · simp only [α, β, dif_neg hz, Nat.zero_add, true_or, true_and]
  have hdp := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (α₂ := 0) (β₂ := 1)
    (le_trans (by decide : 3 ≤ 5) hD5) rfl hn hm hA harr α β hspec
  change layerW (shiftFam n m d A k) 1 + tauAB ctx.H 0 1 + tauAB ctx.H 1 1 +
    ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (α h) (β h) ≤ ctx.H.edgeSet.ncard + 1 at hdp
  have hper (h : ℕ) (hh : h ∈ Finset.Icc 4 ctx.D) : layerW ctx.F h + (ctx.Δ - layerW ctx.F h) ≤
      ctx.Δ + tauAB ctx.H (α h) (β h) + (if ¬ IsZOCovered ctx h then debit h else 0) := by
    by_cases below : layerW ctx.F h ≤ ctx.Δ
    · rw [Nat.add_sub_of_le below]
      exact le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge below), Nat.add_zero]
    by_cases hz : IsZOCovered ctx h
    · simp only [α, β, dif_pos hz, hz, not_true_eq_false, if_false, Nat.add_zero]
      exact hz.choose_spec.choose_spec.2.2
    · simp only [α, β, dif_neg hz, hz, not_false_eq_true, if_true]
      exact hd h hh hz
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc,
    ← Finset.sum_filter] at hsum
  have hI : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot3 : 3 ∉ Finset.Icc 4 ctx.D := fun h => (by decide : ¬ (4 ≤ 3)) (Finset.mem_Icc.mp h).1
  have hnot2 : 2 ∉ insert 3 (Finset.Icc 4 ctx.D) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    rintro (h | h)
    · exact (by decide : (2 : ℕ) ≠ 3) h
    · exact (by decide : ¬ (4 ≤ 2)) h.1
  have hnot1 : 1 ∉ insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    rintro (h | h | h)
    · exact (by decide : (1 : ℕ) ≠ 2) h
    · exact (by decide : (1 : ℕ) ≠ 3) h
    · exact (by decide : ¬ (4 ≤ 1)) h.1
  have hD : 3 + (ctx.D + 1 - 4) = ctx.D := by omega
  have hcnt := congrArg (fun n => n * ctx.Δ) hD
  simp only [Nat.add_mul] at hcnt
  have hbonus : ctx.need + ctx.Bonus = ctx.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) ctx.hneed)
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  rw [hI, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  linarith only [hpay, hsum, hdp, h3, hf2, h1, hcnt, hbonus, he]

/-- Peel with a separately proved charge for every high non-covered layer. -/
theorem fitBdry_open_budget_dp_cost {ctx : CaseIICtx} (_htop : CaseIITopData ctx)
    {h₀ : ℕ} (_w : TrappedWitness ctx h₀)
    {S₃ : ℕ} (h3 : layerW ctx.F 3 + S₃ ≤ ctx.Δ + tauAB ctx.H 1 1)
    {S₂ : ℕ} (hf2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H 0 1)
    (debit : ℕ → ℕ) (hd : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H 0 (h-1) + debit h)
    (hpay : (∑ h ∈ (Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h), debit h)+1 ≤
      S₂+S₃+ctx.Bonus) : ctx.Goal :=
  fitBdry_open_budget_peel ctx ctx.hn ctx.hm ctx.hS' ctx.hH_arr (S₁ := 0) ctx.h1_untrapped h3 hf2
    debit hd (hpay.trans (Nat.le_add_right ..))

theorem fitBdry_open_budget_layer_cost {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (hfit : excessSum w.a' + 2*w.a'.length ≤ w.K_star.card)
    {h : ℕ} (hh : h ∈ Icc 4 ctx.D) (hz : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1)) :
    layerW ctx.F h ≤ ctx.Δ+tauAB ctx.H 0 (h-1)+fitBdry_open_budget_cost w h := by
  have hh2 := le_trans (by decide : 2 ≤ 4) (Finset.mem_Icc.mp hh).1
  exact budget_per_layer (budget_single_slice (isValidSeq_length_pos w.ha')
    (Nat.sub_add_cancel (Nat.le_succ_of_le hs)) hss) (fitBdry_U_bound w hfit hh2)
    (fitBdry_open_budget_smart_high htop w hs (Finset.mem_Icc.mp hh).1 hz hss)

theorem fitBdry_open_budget_dp {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star)
    (hfit : excessSum w.a' + 2*w.a'.length ≤ w.K_star.card)
    {S₃ : ℕ} (h3 : layerW ctx.F 3 + S₃ ≤ ctx.Δ + tauAB ctx.H 1 1)
    (hf4 : ∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))
    {S₂ : ℕ} (hf2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H 0 1)
    (hpay : (∑ h ∈ (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h),
        fitBdry_open_budget_cost w h) + 1 ≤
      S₂ + S₃ + ctx.Bonus) : ctx.Goal :=
  fitBdry_open_budget_dp_cost htop w h3 hf2 (fitBdry_open_budget_cost w)
    (fun h hh hz => fitBdry_open_budget_layer_cost htop w hs hfit hh hz (hf4 h hh hz)) hpay

end Erdos561
