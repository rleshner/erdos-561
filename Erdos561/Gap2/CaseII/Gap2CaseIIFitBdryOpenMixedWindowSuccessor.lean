module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree

public section

open Finset

namespace Erdos561

theorem fitBdry_open_mixed_size {W d w x y : ℕ} (hp : d < W) (hdom : W+w ≤ d+(x+y-1)) : w+2 ≤ x+y := by omega

/-- A contributing blue index lies below the anchor. If it is at least three,
it and height three both trigger. -/
theorem fitBdry_open_mixed_index {c : CaseIICtx} (top : CaseIITopData c) {h₀ U V : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hU : 2 ≤ U) (hV : 2 ≤ V) (hsize : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V) :
    V<h₀ ∧ (V=2 ∨ (gap2Q w.w_star w.b_star V < countGe w.b' V ∧
      gap2Q w.w_star w.b_star 3 < countGe w.b' 3)) := by
  obtain ⟨h3,hpack,hx,_⟩ := fitBdry_open_anchor_large top w o big
  have hy3 := (Nat.mul_le_mul_right (countGe w.b' h₀) h3).trans hpack
  have hxu := countGe_antitone_nat w.a' hU
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  constructor
  · by_contra hlarge
    have hm := countGe_antitone_nat w.b' (Nat.le_of_not_gt hlarge)
    linarith only [hm,hy3,hx,hsize,hxu]
  by_cases he : V=2
  · exact Or.inl he
  right
  have hV3 := lt_of_le_of_ne hV (Ne.symm he)
  have key : gap2Q w.w_star w.b_star 3 < countGe w.b' V := by
    linarith only [gap2Q_mul_le w.w_star w.b_star 3,hbc,hx,hsize,hy3,hxu]
  exact ⟨lt_of_le_of_lt (gap2Q_anti w.w_star w.b_star hV3) key,lt_of_lt_of_le key (countGe_antitone_nat _ hV3)⟩

theorem fitBdry_open_mixed_pure_le {c : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (v : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hsum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hy : countGe w.b' h ≤ countGe w.b' h-(w.w_star+1-w.a'.length)+(w.w_star+1-w.a'.length) := by omega
  linarith only [v,hc,hsum,hy]

/-- The width of the `(2,h−1)` slice controls every violating non-covered layer. -/
abbrev FitBdryMixedWidthTwo {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  ∀ h ∈ Icc 2 c.D, ¬IsZOCovered c h →
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h →
    layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' 2+countGe w.b' (h-1)-1)

theorem fitBdry_open_mixed_successors_of_width {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (width : FitBdryMixedWidthTwo w) : FitBdryMixedSuccessors w := by
  intro h hh hn hgt
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh hn
  have hU2 : 2 ≤ U := by
    by_contra hsmall
    have hu : U=1 := by omega
    have hv : V=h := by linarith only [hsum,hu]
    rw [hu,hv,countGe_one_eq_length w.ha'] at hdom
    exact (Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o hdom)) hgt
  have h2 : 2 ≤ h-1 := by omega
  have hle := width h hh hn hgt
  have size := fitBdry_open_mixed_size (lt_of_le_of_lt (Nat.le_add_right ..) hgt) hle
  have ⟨hlt,htr⟩ := fitBdry_open_mixed_index top w o big (U := 2) le_rfl h2 size
  have hne : h ≠ h₀ := fun he => (Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o (fitBdry_open_mixed_anchor_eq w o.hu1).le)) (he ▸ hgt)
  exact ⟨h-1,h2,by omega,by omega,htr.imp id And.left,size,hle⟩

/-- A positive mixed layer must use red index two as soon as the red count at
three and blue count at two sum to at most `w*+1`. -/
theorem fitBdry_open_mixed_successors {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (limit : countGe w.a' 3+countGe w.b' 2 ≤ w.w_star+1) : FitBdryMixedSuccessors w := by
  apply fitBdry_open_mixed_successors_of_width top w o hno big
  intro h hh hn hgt
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh hn
  have size := fitBdry_open_mixed_size (lt_of_le_of_lt (Nat.le_add_right ..) hgt) hdom
  by_cases h1 : U=1
  · have hVh : V=h := by linarith only [h1,hsum]
    rw [h1,hVh,countGe_one_eq_length w.ha'] at hdom
    exact False.elim ((Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o hdom)) hgt)
  have hU2 : U=2 := by
    by_contra hn2
    have h3u : 3 ≤ U := by omega
    linarith only [limit,size,countGe_antitone_nat w.a' h3u,countGe_antitone_nat w.b' hV]
  simpa only [hU2,show V=h-1 by omega] using hdom

end Erdos561
