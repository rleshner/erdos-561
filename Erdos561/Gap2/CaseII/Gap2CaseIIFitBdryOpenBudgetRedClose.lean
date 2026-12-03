module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetRed

public section

open Finset

namespace Erdos561

open scoped Classical

theorem fitBdry_budget_red_gain {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) :
    w.b_star ≤ 6*(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)+1 := by
  have hm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
  have hb := ctx.hK_bounds hm
  nth_rw 2 [ctx.hodd K hm]
  exact (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds w.hK).1 hb.2.2.2 hb.1).2

/-- The exact red remnant pays all high-layer deficits whenever its degree-two
gain, counted across the occupied tiers, covers the distinguished matching capacity. -/
theorem fitBdry_budget_red_close {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) (hx : 1 ≤ countGe w.a' 2)
    (hsize : w.w_star ≤ 12*(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)+20)
    (h₃ : layerW ctx.F 3+fitBdry_budget_component_credit w ≤ ctx.Δ+tauAB ctx.H 1 1)
    {S₂ : ℕ} (h₂ : layerW ctx.F 2+S₂ ≤ ctx.Δ+tauAB ctx.H 0 1)
    (hf : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1)) : ctx.Goal := by
  classical
  let g := K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3
  let e := countGe w.a' 2+g
  let c := w.w_star+1-w.a'.length
  let B := fun h => ctx.Δ+tauAB ctx.H 0 (h-1)
  let d := fun h => layerW ctx.F h-B h
  let T := (Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hsub : T ⊆ Icc 4 ctx.D := Finset.filter_subset ..
  have hn : ∀ h ∈ T, ¬ IsZOCovered ctx h := fun _ hm => (Finset.mem_filter.mp hm).2
  have hss := fun h (hm : h ∈ T) => hf h (hsub hm) (hn h hm)
  have hd (h) (_ : h ∈ Icc 4 ctx.D) (hz : ¬ IsZOCovered ctx h) :
      layerW ctx.F h ≤ ctx.Δ+tauAB ctx.H 0 (h-1)+d h := by
    have hp : B h ≤ layerW ctx.F h := le_of_lt (Nat.lt_of_not_ge (fun hle =>
      hz ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle⟩))
    exact Nat.le_of_eq (Nat.add_sub_of_le hp).symm
  apply fitBdry_open_budget_dp_cost htop w h₃ h₂ d hd
  change (∑ h ∈ T,d h)+1 ≤ S₂+fitBdry_budget_component_credit w+ctx.Bonus
  by_cases hne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.zero_add]
    exact le_trans ctx.hBonus_pos (Nat.le_add_left ..)
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hs1 := isValidSeq_length_pos w.ha'
  have hper (h : ℕ) (hm : h ∈ T) :
      1 ≤ d h ∧ e+d h ≤ c ∧ c+d h ≤ countGe w.b' h := by
    have hhi := (Finset.mem_Icc.mp (hsub hm)).1
    have hpos : B h < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn h hm ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle⟩)
    have heq : d h+B h=layerW ctx.F h := Nat.sub_add_cancel (le_of_lt hpos)
    have hdpos : 1 ≤ d h := by linarith only [hpos,heq]
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hτ := fitBdry_budget_red_high w hs hK hx (le_trans (by decide : 2 ≤ 4) hhi)
    change countGe w.b' h ≤ 2*c-e+tauAB ctx.H 0 (h-1) at hτ
    have heq' : d h+(ctx.Δ+tauAB ctx.H 0 (h-1))=layerW ctx.F h := heq
    have hy : c+d h+tauAB ctx.H 0 (h-1) ≤ countGe w.b' h := by
      linarith only [hss h hm,hc,hsy,heq']
    have hec : e ≤ 2*c := by
      by_contra hneg
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hneg),Nat.zero_add] at hτ
      linarith only [hτ,hy,hdpos,Nat.zero_le c]
    refine ⟨hdpos,?_,?_⟩
    · linarith only [hτ,hy,Nat.sub_add_cancel hec]
    · exact (Nat.le_add_right ..).trans hy
  have hsum := Finset.sum_le_sum (fun h hm => show e+2*d h ≤ countGe w.b' h by
    linarith only [(hper h hm).2.1,(hper h hm).2.2])
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at hsum
  let r := T.min' hne
  have hrm := T.min'_mem hne
  have hr : 4 ≤ r := (Finset.mem_Icc.mp (hsub hrm)).1
  have hr3 : 3 ≤ r-1 := (Nat.le_sub_one_iff_lt (lt_of_lt_of_le (by decide : 0 < 4) hr)).mpr hr
  have hy : e+2 ≤ countGe w.b' r := by
    linarith only [(hper r hrm).1,(hper r hrm).2.1,(hper r hrm).2.2]
  have hreserved := Nat.mul_le_mul hr3 hy
  have hpop := Nat.mul_le_mul_right e (Finset.card_pos.mpr hne)
  rw [Nat.one_mul] at hpop
  have hdeg := fitBdry_open_budget_sum htop w hs T hsub hne hn hss
  change (r-1)*countGe w.b' r+_ ≤ w.w_star at hdeg
  have htotal : 4*e+6+2*(∑ h ∈ T,d h) ≤ w.w_star := by
    linarith only [hdeg,hreserved,hsum,hpop]
  change w.w_star ≤ 12*g+20 at hsize
  change 4*(countGe w.a' 2+g)+6+2*(∑ h ∈ T,d h) ≤ w.w_star at htotal
  linarith only [hsize,htotal,hx,fitBdry_budget_third htop w,ctx.hBonus_pos,Nat.zero_le S₂]

end Erdos561
