module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWidePrefix
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenPrefixRight
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingSlice

public section

open Finset

namespace Erdos561

/-- The unique uncovered high layer which can exceed its pure bound. -/
structure FitBdryOnlyWide {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) where
  M : ℕ
  hM : 3 ≤ M
  beforeAnchor : M+1 < j
  donor : FitBdryViolatingSlice w (M+1)
  red : 3 ≤ donor.U
  blue : 2 ≤ donor.V
  trigger : gap2Q w.w_star w.b_star donor.V < countGe w.b' donor.V
  lower : ∀ h ∈ Icc 4 M, IsZOCovered c h
  upper : ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h →
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)
  prefixFails : ¬ ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h
  second : donor.V=2 → layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)
  components : 3 ≤ donor.V → w.a'.length+6+2*(w.W₂+c.X.card) ≤ w.W₁

theorem fitBdry_open_only_wide_or {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom3 : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) : c.Goal ∨ Nonempty (FitBdryOnlyWide w) := by
  classical
  by_cases done : c.Goal
  · exact Or.inl done
  have h3 := Classical.byContradiction (fun hn => done (fitBdry_open_wide_nonZO_three_close top w o hno big hit hw wide hn))
  obtain ⟨g,hg,ng,bad,_,U,V,hU,hV,uv,_,size,dom,trig,_⟩ := wide
  let I := (Icc 4 c.D).filter (fun h => ¬IsZOCovered c h)
  have gmem : g ∈ I := mem_filter.mpr ⟨hg,ng⟩
  have ne : I.Nonempty := ⟨g,gmem⟩
  let s := I.min' ne
  obtain ⟨hs,ns⟩ := mem_filter.mp (I.min'_mem ne)
  have hs4 := (mem_Icc.mp hs).1
  have hsD := (mem_Icc.mp hs).2
  have sg : s ≤ g := I.min'_le g gmem
  have mid (h : ℕ) (hm : h ∈ Icc 4 (s-1)) : IsZOCovered c h := by
    by_contra hn
    have low : s ≤ h := I.min'_le h (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans ((Nat.sub_le ..).trans hsD)⟩,hn⟩)
    have up := (mem_Icc.mp hm).2
    omega
  have eq : s=g := le_antisymm sg (Nat.le_of_not_gt (fun lt => done (fitBdry_open_wide_later_close top w o hno big hit hw h3
    hs4 hsD ns mid lt (mem_Icc.mp hg).2 hU hV uv size dom trig)))
  let M := s-1
  have hM : 3 ≤ M := by change 3 ≤ s-1; omega
  have hm : M+1=g := (Nat.sub_add_cancel ((by decide : 1 ≤ 4).trans hs4)).trans eq
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  have HD : M+1 ≤ c.D := hm ▸ (mem_Icc.mp hg).2
  rw [← hm] at ng uv dom bad
  obtain solved | ⟨anchor,tail⟩ := fitBdry_open_wide_only_tail top w o hno big hit hw h3 hM HD ng mid hU hV hx dom bad
  · exact Or.inl solved
  have prefixFails :=  fun low => done (fitBdry_open_wide_prefix_close top w o hno big hit hw h3 hM HD ng mid
    hU hV uv size dom trig bad low)
  let donor : FitBdryViolatingSlice w (M+1) :=
    ⟨U,V,mem_Icc.mpr ⟨by omega,HD⟩,ng,bad,(by decide : 2 ≤ 3).trans hU,
      (by decide : 1 ≤ 2).trans hV,uv,dom,fun one => False.elim (by omega)⟩
  refine Or.inr ⟨⟨M,hM,anchor,donor,hU,hV,trig,mid,tail,prefixFails,?_,
    fitBdry_violating_three_mass top w o donor⟩⟩
  intro hv
  change V=2 at hv
  have eqU : U=M := by omega
  exact (fitBdry_open_prefix_or_blue_two (M := M) top w o big dom3 hit (eqU ▸ hx)).resolve_left prefixFails

end Erdos561
