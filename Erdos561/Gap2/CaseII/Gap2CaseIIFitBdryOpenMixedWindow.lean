module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowUnique

public section

open Finset

namespace Erdos561

/-- Below the uniform ninths bound, a trigger at height three or higher closes
the branch even when height two also triggers. -/
theorem fitBdry_open_mixed_higher_close_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ h₁ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (cap : 9*countGe w.b' 2 ≤ 8*w.w_star+2)
    (trigger : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j) : c.Goal := by
  by_cases small : 3*countGe w.b' 2 ≤ 2*w.w_star+4
  · exact fitBdry_open_small_close top w o v hno small
  have big := Nat.lt_of_not_ge small
  obtain ⟨J,u,_⟩ := fitBdry_open_higher_unique_of_cap top w o hno cap big trigger v.hh v.hnotZO v.hgt
  exact fitBdry_open_mixed_unique_close top w o big (by linarith only [cap]) u

/-- With a blue trigger at two and a mixed non-covered layer above three, the
branch closes throughout `9 y₂ ≤ 8 w* + 2`. -/
theorem fitBdry_open_mixed_window_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h₁ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (cap : 9*countGe w.b' 2 ≤ 8*w.w_star+2) {h : ℕ} (hh : h ∈ Icc 4 c.D)
    (hn : ¬ IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : c.Goal := by
  by_cases small : 3*countGe w.b' 2 ≤ 2*w.w_star+4
  · exact fitBdry_open_small_close top w o v hno small
  have big := Nat.lt_of_not_ge small
  obtain ⟨h3,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have hh4 := (mem_Icc.mp hh).1
  have hh2 := mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 4) hh4,(mem_Icc.mp hh).2⟩
  have strict := fitBdry_open_mixed_strict w o hn bad
  obtain ⟨_,_,U,V,_,hV,hsum,cases,hV0,htrig,hsize,hdom⟩ :=
    fitBdry_open_higher_anchor_slice_of_cap top w o hno cap h3 hpack hh2 hn strict
  rcases cases with rfl | ⟨rfl,rfl,h04⟩
  · have hV3 : 3 ≤ V := by linarith only [hsum,hh4]
    have hVD : V ≤ c.D := by linarith only [hsum,(mem_Icc.mp hh).2]
    exact fitBdry_open_mixed_higher_close_of_cap top w o v hno cap
      ⟨V,mem_Icc.mpr ⟨hV3,hVD⟩,htrig.resolve_left (by linarith only [hV3])⟩
  · have he : h = 4 := by linarith only [hsum]
    subst h
    have hn4 : h₀ ≠ 4 := fun he => bad (he ▸ (fitBdry_open_mixed_anchor_eq w o.hu1).le)
    have he3 : h₀ = 3 := by omega
    subst h₀
    exact fitBdry_open_mixed_three_close top w o hno cap big hit hsize hdom

end Erdos561
