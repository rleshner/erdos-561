module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOnlyWide
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWideRight

public section

open Finset

namespace Erdos561

/-- Remaining geometry after the unique wide layer and the second-layer
endpoint have both been tested. -/
structure FitBdryWideEndpoint {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) where
  only : FitBdryOnlyWide w
  blueHigh : 3 ≤ only.donor.V
  rightTwo : c.Δ+(w.a'.length+countGe w.b' 2-1) < layerW c.F 2+w.w_star
  redVanish : countGe w.a' only.M=0
  failure : ∃ h ∈ Icc (only.donor.U+1) only.M, countGe w.a' h=0 ∧
    c.Δ+layerW (c.F_blue w.K_star) h < layerW c.F h
  several : 2 ≤ c.Ks.length

theorem fitBdry_open_wide_endpoint_or {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom3 : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) : c.Goal ∨ Nonempty (FitBdryWideEndpoint w) := by
  classical
  obtain done | rr := fitBdry_open_only_wide_or top w o hno big hit hw dom3 wide
  · exact Or.inl done
  let r := Classical.choice rr
  by_cases done : c.Goal
  · exact Or.inl done
  have hz3 : IsZOCovered c 3 := Classical.byContradiction
    (fun no => done (fitBdry_open_wide_nonZO_three_close top w o hno big hit hw wide no))
  have pos : c.Δ < layerW c.F (r.M+1) := Nat.lt_of_not_ge (fun le =>
    r.donor.hnotZO ⟨0,_,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have size : w.w_star+2 ≤ countGe w.a' r.donor.U+countGe w.b' r.donor.V := by
    have sum1 : 1 ≤ countGe w.a' r.donor.U+countGe w.b' r.donor.V := by
      by_contra hn
      have width := r.donor.hbound
      rw [Nat.eq_zero_of_not_pos hn,Nat.zero_sub] at width
      linarith only [width,pos,Nat.zero_le w.w_star]
    linarith only [r.donor.hbound,pos,Nat.sub_add_cancel sum1]
  have nonleft := fun left => done (fitBdry_open_wide_left_two_close top w o hno big hit hw hz3 r.hM
    (mem_Icc.mp r.donor.hh).2 r.donor.hnotZO r.lower r.red r.blue size r.donor.hbound r.donor.hgt left)
  have high : 3 ≤ r.donor.V := by
    by_contra! small
    exact nonleft (r.second (le_antisymm (Nat.le_of_lt_succ small) r.blue))
  have vanish : countGe w.a' r.M=0 := Nat.eq_zero_of_not_pos (fun hx =>
    (fitBdry_open_prefix_or_blue_two top w o big dom3 hit hx).elim r.prefixFails nonleft)
  have fail := r.prefixFails
  push Not at fail
  obtain ⟨h,hh,bad⟩ := fail
  have xh : countGe w.a' h=0 := Nat.eq_zero_of_not_pos (fun hx =>
    (fitBdry_open_prefix_or_blue_two top w o big dom3 hit hx).elim
      (fun le => (Nat.not_le_of_gt bad) (le h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,le_rfl⟩))) nonleft)
  have xu : 1 ≤ countGe w.a' r.donor.U := by
    linarith only [size,(countGe_antitone_nat w.b' r.blue).trans hw]
  have uh : r.donor.U<h := Nat.lt_of_not_ge (fun le => by
    linarith only [xh,xu,countGe_antitone_nat w.a' le])
  have several : 2 ≤ c.Ks.length := by
    by_contra! small
    have one : c.Ks.length=1 := le_antisymm (Nat.le_of_lt_succ small) (List.length_pos_of_mem w.hK)
    have vl := fitBdry_single_violating_blue_le_two top w o r.donor one
    omega
  exact Or.inr ⟨⟨r,high,Nat.lt_of_not_ge nonleft,vanish,⟨h,mem_Icc.mpr ⟨uh,(mem_Icc.mp hh).2⟩,xh,bad⟩,several⟩⟩

/-- Every moderate wide violation closes with one component. -/
theorem fitBdry_open_wide_single_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom3 : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) (single : c.Ks.length=1) : c.Goal := by
  obtain done | rr := fitBdry_open_wide_endpoint_or top w o hno big hit hw dom3 wide
  · exact done
  · have := (Classical.choice rr).several; omega

end Erdos561
