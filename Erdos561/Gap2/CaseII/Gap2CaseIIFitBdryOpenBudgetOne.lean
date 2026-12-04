module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudget

public section

open Finset

namespace Erdos561

theorem fitBdry_open_budget_total_cost {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (hE : excessSum w.a' ≤ w.w_star+1-w.a'.length)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hne : T.Nonempty)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (T.min' hne-1)*countGe w.b' (T.min' hne) + T.card*excessSum w.a' +
      2*(∑ h ∈ T, fitBdry_open_budget_cost w h) ≤ w.w_star := by
  let c := w.w_star+1-w.a'.length
  have hc : c+w.a'.length = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hper (h : ℕ) (hh : h ∈ T) : excessSum w.a'+2*fitBdry_open_budget_cost w h ≤ countGe w.b' h := by
    have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn _ hh ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hs1 := isValidSeq_length_pos w.ha'
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hy : c ≤ countGe w.b' h := by linarith only [hss h hh,hpos,hsy,hc]
    set u := fitBdry_open_budget_cost w h
    have h1 : u ≤ c-excessSum w.a' := min_le_left ..
    have h2 : u ≤ countGe w.b' h-c := le_trans (min_le_right ..) (min_le_right ..)
    change excessSum w.a' ≤ c at hE
    linarith only [h1,h2,Nat.sub_add_cancel hE,Nat.sub_add_cancel hy]
  have hcost := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hcost
  have hsum := fitBdry_open_budget_sum htop w hs T hsub hne hn hss
  linarith only [hcost,hsum]

end Erdos561
