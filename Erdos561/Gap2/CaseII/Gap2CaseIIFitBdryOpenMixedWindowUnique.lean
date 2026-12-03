module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowReserve
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigherEndpoint

public section

open Finset

namespace Erdos561

private lemma reserve_top {c : CaseIICtx} {h₀ J : ℕ} (w : TrappedWitness c h₀)
    (hJ : 3 ≤ J) (hD : J+1 ≤ c.D) (r : FitBdryMixedReserve w J)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {A : Finset ℕ}
    (hA : ∀ x ∈ A, x ≤ d) (hH : ArrowsFam c.H (shiftFam n m d A c.k))
    (hL : targetLFam (shiftFam n m d A c.k) < c.L_bound)
    (low : ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (shiftFam n m d A c.k) h) : c.Goal := by
  obtain ⟨a,b,hab,hcredit,hcost,_⟩ := r
  let I := Icc (J+2) c.D
  let Q := shiftFam n m d A c.k
  let fee := if J=3 then 1 else J/2+1
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  change layerW c.F (J+1)+p ≤ c.Δ+tauAB c.H 1 (J-1) at hcredit
  change (∑ h ∈ I,layerW c.F h)+fee ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+p at hcost
  have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := c.D) hJ (show 1+(J-1)=J by omega) (Or.inl rfl)
    hn hm hA hH c.hIH hL a b hab
  change (∑ h ∈ Icc 1 J,layerW Q h)+tauAB c.H 1 (J-1)+(∑ h ∈ I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard+fee at hpeel
  have hlo := sum_le_sum low
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hlo
  change (∑ h ∈ Icc 1 J,layerW c.F h) ≤ J*c.Δ+(∑ h ∈ Icc 1 J,layerW Q h) at hlo
  have hc : J+1+I.card=c.D := by change J+1+(Icc (J+2) c.D).card=c.D; rw [Nat.card_Icc]; omega
  have hmul := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul,Nat.one_mul] at hmul
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hneed := (Nat.le_add_right ..).trans c.hneed
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_M_M1 _ (le_trans (by decide : 1 ≤ 3) hJ) hD]
  change (∑ h ∈ Icc 1 J,layerW c.F h)+layerW c.F (J+1)+(∑ h ∈ I,layerW c.F h)+_ ≤ _
  linarith only [hlo,hcredit,hcost,hpeel,hmul,hneed,he]

private lemma reserve_donor {c : CaseIICtx} {h₀ J g : ℕ} (w : TrappedWitness c h₀)
    (hJ : 3 ≤ J) (hD : J+1 ≤ c.D) (r : FitBdryMixedReserve w J)
    (hz : ∀ h ∈ Icc 2 J, IsZOCovered c h) (hg : g ∈ Icc 2 J)
    (hb : layerW c.F g+(w.w_star-gap2Q w.w_star w.b_star 3) ≤ c.Δ+tauAB c.H 0 (g-1)) : c.Goal := by
  classical
  obtain ⟨a,b,hab,_,_,hc⟩ := r
  let I := Icc (J+2) c.D
  let L := Icc 2 J
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  change (∑ h ∈ I,layerW c.F h)+layerW c.F (J+1) ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+p+c.Δ at hc
  have lo (h : ℕ) (hh : h ∈ L) : ∃ x y, x+y=h-1 ∧ (x=0 ∨ y=0 ∨ (Even x ∧ Even y)) ∧
      layerW c.F h+(if h=g then p else 0) ≤ c.Δ+tauAB c.H x y := by
    by_cases he : h=g
    · subst h; exact ⟨0,_,Nat.zero_add _,Or.inl rfl,by rw [if_pos rfl]; exact hb⟩
    obtain ⟨x,y,hs,hz,hle⟩ := hz h hh
    exact ⟨x,y,hs,hz,by simpa only [if_neg he,Nat.add_zero] using hle⟩
  let A := fun h => if hh : h ∈ L then (lo h hh).choose else a h
  let B := fun h => if hh : h ∈ L then (lo h hh).choose_spec.choose else b h
  have spec (h : ℕ) (hh : h ∈ L) := (lo h hh).choose_spec.choose_spec
  have disj (h : ℕ) (hh : h ∈ I) : h ∉ L := fun hl => by
    have hlow := (mem_Icc.mp hl).2
    have hhi := (mem_Icc.mp hh).1
    omega
  have hpeel := degree_peel_sum_skip_one (M := 1) (s := J+1) le_rfl (by omega) hD c.hn c.hm c.hS'
    c.hH_arr c.hIH c.hF'_lt A B (fun h hh => by
      have hh' : h ∈ L := by simpa only [Nat.add_sub_cancel] using hh
      simp only [A,B,dif_pos hh']; exact ⟨(spec h hh').1,(spec h hh').2.1⟩) (fun h hh => by
        simp only [A,B,dif_neg (disj h hh)]; exact (hab h hh).1)
  simp only [Icc_self,Finset.sum_singleton,Nat.add_sub_cancel] at hpeel
  change layerW c.F' 1+(∑ h ∈ L,tauAB c.H (A h) (B h))+(∑ h ∈ I,tauAB c.H (A h) (B h)) ≤ c.H.edgeSet.ncard at hpeel
  have htail : (∑ h ∈ I,tauAB c.H (A h) (B h)) = ∑ h ∈ I,tauAB c.H (a h) (b h) :=
    sum_congr rfl (fun h hh => by simp only [A,B,dif_neg (disj h hh)])
  rw [htail] at hpeel
  have hlo := sum_le_sum (fun h (hh : h ∈ L) => show layerW c.F h+(if h=g then p else 0) ≤ c.Δ+tauAB c.H (A h) (B h) from by
    simp only [A,B,dif_pos hh]; exact (spec h hh).2.2)
  have hp : (∑ h ∈ L,if h=g then p else 0) = p := by rw [Finset.sum_ite_eq',if_pos hg]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hp] at hlo
  have hs : (∑ h ∈ Icc 1 J,layerW c.F h) = layerW c.F 1+(∑ h ∈ L,layerW c.F h) := by
    rw [sum_Icc_split_at (M := 1) (le_trans (by decide : 1 ≤ 3) hJ),Icc_self,Finset.sum_singleton]
  have hc' : 1+L.card+1+I.card=c.D := by
    change 1+(Icc 2 J).card+1+(Icc (J+2) c.D).card=c.D
    rw [Nat.card_Icc,Nat.card_Icc]; omega
  have hmul := congrArg (fun n => n*c.Δ) hc'
  simp only [Nat.add_mul,Nat.one_mul] at hmul
  have h1 : layerW c.F 1 ≤ c.Δ+layerW c.F' 1 := c.h1_untrapped
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hneed := (Nat.le_add_right ..).trans c.hneed
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_M_M1 _ (le_trans (by decide : 1 ≤ 3) hJ) hD,hs]
  change layerW c.F 1+(∑ h ∈ L,layerW c.F h)+layerW c.F (J+1)+(∑ h ∈ I,layerW c.F h)+_ ≤ _
  linarith only [hlo,hc,hpeel,hmul,h1,hneed,he]

/-- A unique successor violation closes for the full moderate range. -/
theorem fitBdry_open_mixed_unique_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ J : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hyw : countGe w.b' 2 ≤ w.w_star+1) (u : FitBdryHigherUnique w J) : c.Goal := by
  have r := fitBdry_open_mixed_reserve top w o big hyw u
  have hJ := (mem_Icc.mp u.1).1
  have hD := u.2.1.le.trans w.hh_bounds.2
  by_cases blue : ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h
  · obtain ⟨_,_,_,_,act,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
    exact reserve_top w hJ hD r c.hn (isValidSeq_exactRemQK _ _ _ _ act) (c.hS_rest w.K_star)
      (c.arrows_F_blue w.hK) (c.targetLFam_F_blue_lt w.hK act) blue
  by_cases donor : ∃ g ∈ Icc 3 J, layerW c.F g+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' g-1)
  · obtain ⟨g,hg,hdom⟩ := donor
    have gg := (mem_Icc.mp hg).1
    have g2 : 2 ≤ g := le_trans (by decide) gg
    have pre := fitBdry_open_higher_before top w o big u
    have gain := (fitBdry_blue_trig_single_slice_ZO top w g2 (pre.1 g hg) hdom).1
    exact reserve_donor w hJ hD r pre.2 (mem_Icc.mpr ⟨g2,(mem_Icc.mp hg).2⟩)
      ((Nat.add_le_add_left (Nat.sub_le_sub_left (gap2Q_anti w.w_star w.b_star gg) _) _).trans gain)
  obtain shift | ⟨K,hK,act,red⟩ := fitBdry_open_higher_endpoint_or_of_moderate top w o big hyw u blue
    (fun h hh hs => donor ⟨h,hh,hs⟩)
  · exact reserve_top w hJ hD r c.hn c.hm c.hS' c.hH_arr c.hF'_lt shift
  · exact reserve_top w hJ hD r (isValidSeq_exactRemQK _ _ _ _ act) c.hm (c.hS_rest K)
      (c.arrows_F_red hK) (c.targetLFam_F_red_lt hK act) red

private lemma successor_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hw : countGe w.b' 2 ≤ w.w_star+1)
    (cl : FitBdryMixedSuccessors w) (hh : h ∈ Icc 4 c.D) (hn : ¬IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : c.Goal := by
  have hh4 := (mem_Icc.mp hh).1
  have hh2 := mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 4) hh4,(mem_Icc.mp hh).2⟩
  have hgt := fitBdry_open_mixed_strict w o hn bad
  obtain ⟨V,_,he,_,hor,_,_⟩ := cl h hh2 hn hgt
  have hV3 : 3 ≤ V := by linarith only [hh4,he]
  have htr : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j :=
    ⟨V,mem_Icc.mpr ⟨hV3,by linarith only [he,(mem_Icc.mp hh).2]⟩,hor.resolve_left (by linarith only [hV3])⟩
  obtain ⟨J,u,_⟩ := fitBdry_open_higher_unique_of_successors top w o hw big htr cl hh2 hn hgt
  exact fitBdry_open_mixed_unique_close top w o big hw u

/-- Once the red count at three and the blue count at two sum to at most `w*+1`,
any high mixed layer forces a unique successor violation. -/
theorem fitBdry_open_mixed_red_three_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (limit : countGe w.a' 3+countGe w.b' 2 ≤ w.w_star+1) (hh : h ∈ Icc 4 c.D)
    (hn : ¬IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : c.Goal :=
  successor_close top w o big ((Nat.le_add_left ..).trans limit) (fitBdry_open_mixed_successors top w o hno big limit) hh hn bad

/-- A non-covered layer above three exceeds both its blue endpoint and its red-index-two
width. Every dominating interior slice needs a red index at least three. -/
abbrev FitBdryMixedWide {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  ∃ h ∈ Icc 4 c.D, ¬IsZOCovered c h ∧
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h ∧
    c.Δ+(countGe w.a' 2+countGe w.b' (h-1)-1) < layerW c.F h+w.w_star ∧
    ∃ U V, 3 ≤ U ∧ 2 ≤ V ∧ U+V=h+1 ∧ V<h₀ ∧
      w.w_star+2 ≤ countGe w.a' U+countGe w.b' V ∧
      layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1) ∧
      gap2Q w.w_star w.b_star V < countGe w.b' V ∧
      (countGe w.b' 3 ≤ gap2Q w.w_star w.b_star 3 → V=2)

theorem fitBdry_open_mixed_wide_or {c : CaseIICtx} (top : CaseIITopData c) {h₀ h : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hw : countGe w.b' 2 ≤ w.w_star+1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hh : h ∈ Icc 4 c.D)
    (hn : ¬IsZOCovered c h) (bad : ¬layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    c.Goal ∨ FitBdryMixedWide w := by
  by_cases width : FitBdryMixedWidthTwo w
  · exact Or.inl (successor_close top w o big hw (fitBdry_open_mixed_successors_of_width top w o hno big width) hh hn bad)
  right
  unfold FitBdryMixedWidthTwo at width
  push Not at width
  obtain ⟨k,hk,hnk,hpure,hwidth⟩ := width
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hk hnk
  have hU3 : 3 ≤ U := by
    by_cases h1 : U=1
    · have hVk : V=k := by linarith only [h1,hsum]
      rw [h1,hVk,countGe_one_eq_length w.ha'] at hdom
      exact False.elim ((Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o hdom)) hpure)
    by_cases h2 : U=2
    · have hVk : V=k-1 := by omega
      rw [h2,hVk] at hdom
      exact False.elim ((Nat.not_lt.mpr hdom) hwidth)
    omega
  have size := fitBdry_open_mixed_size (lt_of_le_of_lt (Nat.le_add_right ..) hpure) hdom
  obtain ⟨hV0,htr⟩ := fitBdry_open_mixed_index top w o big (le_trans (by decide) hU3) hV size
  refine ⟨k,mem_Icc.mpr ⟨by linarith only [hU3,hV,hsum],(mem_Icc.mp hk).2⟩,hnk,hpure,hwidth,U,V,hU3,hV,hsum,hV0,size,hdom,?_,?_⟩
  · exact htr.elim (fun he => he ▸ hit) And.left
  · intro h3
    exact htr.elim id (fun hv => False.elim ((Nat.not_lt.mpr h3) hv.2))

end Erdos561
