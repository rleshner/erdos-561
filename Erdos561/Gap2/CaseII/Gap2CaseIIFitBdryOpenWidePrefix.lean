module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWideFirst
public import Erdos561.Gap2.CaseII.Gap2CaseIIExpPeel

public section

open Finset
open scoped Classical

namespace Erdos561

/-- After a first wide mixed layer, any further impure, non-covered layer
would provide a strictly later donor. -/
theorem fitBdry_open_wide_only_tail {c : CaseIICtx} (top : CaseIITopData c) {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (hn : ¬IsZOCovered c (M+1)) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (hx : 1 ≤ countGe w.a' U)
    (dom : layerW c.F (M+1)+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (bad : c.Δ+(countGe w.b' (M+1)-(w.w_star+1-w.a'.length)) < layerW c.F (M+1)) :
    c.Goal ∨ (M+1<j ∧ ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h →
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) := by
  by_cases done : c.Goal
  · exact .inl done
  right
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨hj,pack,x2,_⟩ := fitBdry_open_anchor_large top w o big
  have hj4 : 4 ≤ j := by
    by_contra! lt
    have eq : j=3 := by omega
    exact o.hnotZO (eq ▸ h3)
  have hsj : M+1<j := by
    rcases lt_trichotomy (M+1) j with lt | eq | gt
    · exact lt
    · subst j
      have hjw := fitBdry_open_mixed_anchor_eq w o.hu1
      have bound := (fitBdry_open_multi_anchor_bound w hsl hn hjw.le).1
      have hpos : c.Δ < layerW c.F (M+1) := Nat.lt_of_not_ge (fun he => hn ⟨0,_,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
      have hk : w.w_star+1-w.a'.length ≤ countGe w.b' (M+1) := by linarith only [bound,hpos]
      exact False.elim (by linarith only [bound,bad,Nat.sub_add_cancel hk])
    · exact False.elim (o.hnotZO (hmid j (mem_Icc.mpr ⟨hj4,by omega⟩)))
  refine ⟨hsj,?_⟩
  intro h hh hz
  by_contra impure
  have hh2 : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ M+2) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩
  obtain ⟨u,v,hu,hv,uv,d⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh2 hz
  have size : w.w_star+2 ≤ countGe w.a' u+countGe w.b' v := by
    have hp : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun he => hz ⟨0,_,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
    have one : 1 ≤ countGe w.a' u+countGe w.b' v := by
      by_contra z
      rw [Nat.eq_zero_of_not_pos z,Nat.zero_sub] at d
      linarith only [hp,d,Nat.zero_le w.w_star]
    linarith only [d,hp,Nat.sub_add_cancel one]
  have hulo : 2 ≤ u := by
    by_contra! small
    have eq : u=1 := by omega
    have ev : v=h := by omega
    rw [eq,ev,countGe_one_eq_length w.ha'] at d
    exact impure d
  have hhigh : 3 ≤ u := by
    by_contra! small
    have eq : u=2 := by omega
    have hvb : M+1 ≤ v := by have := (mem_Icc.mp hh).1; omega
    rw [eq] at size
    have raw : layerW c.F (M+1) ≤ c.Δ+countGe w.a' U := by
      linarith only [dom,(countGe_antitone_nat w.b' hV).trans hw,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))]
    have hsub : countGe w.b' (M+1) ≤ (countGe w.b' (M+1)-(w.w_star+1-w.a'.length))+(w.w_star+1-w.a'.length) := by omega
    have hyj := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans pack
    have hanc := fitBdry_open_mixed_anchor_eq w o.hu1
    have hpos : c.Δ < layerW c.F j := Nat.lt_of_not_ge (fun he => o.hnotZO ⟨0,_,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
    have hk := (fitBdry_open_multi_anchor_bound w hsl o.hnotZO hanc.le).1
    linarith only [raw,hsub,bad,size,countGe_antitone_nat w.b' hvb,hyj,x2,hk,hpos,countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hU)]
  have tr := (fitBdry_open_mixed_index top w o big hulo hv size).2
  have hitv : gap2Q w.w_star w.b_star v < countGe w.b' v := by
    rcases tr with rfl | hyp
    · exact hit
    · exact hyp.1
  exact done (fitBdry_open_wide_later_close top w o hno big hit hw h3 (by omega : 4 ≤ M+1) hD hn
    (by simpa only [Nat.add_sub_cancel] using hmid) (mem_Icc.mp hh).1 (mem_Icc.mp hh).2 hhigh hv uv size d hitv)

private lemma prefix_pay {c : CaseIICtx} {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (top : CaseIITopData c) (hM : 3 ≤ M) (hD : M+1 ≤ c.D) (hj : M+1<j)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (uv : U+V=M+2) (hx : 1 ≤ countGe w.a' U)
    (width : layerW c.F (M+1) ≤ c.Δ+countGe w.a' U)
    {P : ℕ} (credit : w.w_star ≤ 4*P+3) (win : layerW c.F (M+1)+P ≤ c.Δ+tauAB c.H (U-1) (V-1))
    (pure : ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h → layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1))
    (low : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h) : c.Goal := by
  let I := Icc (M+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let L := fun h => layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
  let E := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : E<k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : 2*countGe w.a' U ≤ E :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ U-1)).trans (mul_countGe_le_excessSum w.ha' (le_trans (by decide) hU))
  have ht (h : ℕ) (hh : h ∈ T) := (mem_filter.mp hh).2
  have sub : T ⊆ I := filter_subset ..
  have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr ⟨le_trans (by omega : 4 ≤ M+2) (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
  have spec (h : ℕ) (hh : h ∈ T) : 1 ≤ L h ∧ E+2*L h ≤ countGe w.b' h ∧ L h ≤ countGe w.a' U := by
    have hz := ht h hh
    have hp : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h := Nat.lt_of_not_ge (fun le => hz ⟨0,_,Nat.zero_add _,Or.inl rfl,le⟩)
    have eq : L h+(c.Δ+tauAB c.H 0 (h-1))=layerW c.F h := Nat.sub_add_cancel hp.le
    have hbound := fitBdry_U_bound w o.hfitA (le_trans (by decide) (mem_Icc.mp (sub4 hh)).1)
    change countGe w.b' h ≤ 2*k-E+tauAB c.H 0 (h-1) at hbound
    have h2 : E ≤ 2*k := by linarith only [he,Nat.zero_le k]
    have p := pure h (sub hh) hz
    have hsy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hm : layerW c.F h ≤ layerW c.F (M+1) := layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (le_trans (Nat.le_succ _) (mem_Icc.mp (sub hh)).1)
    refine ⟨by linarith only [eq,hp],?_,?_⟩
    · linarith only [eq,p,hsy,hbound,hk,Nat.sub_add_cancel h2,Nat.zero_le (tauAB c.H 0 (h-1))]
    · linarith only [eq,hm,width,Nat.zero_le (tauAB c.H 0 (h-1))]
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,w.hh_bounds.2⟩,o.hnotZO⟩⟩
  let r := T.min' ne
  have hr := T.min'_mem ne
  have yr : 4 ≤ countGe w.b' r := by linarith only [(spec r hr).1,(spec r hr).2.1,hE,hx]
  have res := Nat.mul_le_mul (by have := (mem_Icc.mp (sub hr)).1; omega : M+1 ≤ r-1) yr
  have sum4 := sum_le_sum (fun h hh => show 4*L h ≤ countGe w.b' h by linarith only [(spec h hh).2.1,(spec h hh).2.2,hE])
  rw [←Finset.mul_sum] at sum4
  have tot := fitBdry_open_budget_sum top w hsl T sub4 ne ht (fun h hh => pure h (sub hh) (ht h hh))
  change (r-1)*countGe w.b' r+_ ≤ _ at tot
  have pay : (∑ h ∈ T,L h)+M+1 ≤ P := by omega
  let a := fun h => if hz : IsZOCovered c h then hz.choose else 0
  let b := fun h => if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  have offset (h : ℕ) : a h+b h=h-1 ∧ (a h=0 ∨ b h=0 ∨ (Even (a h) ∧ Even (b h))) := by
    by_cases hz : IsZOCovered c h
    · simp only [a,b,dif_pos hz]; exact ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [a,b,dif_neg hz,Nat.zero_add,true_or,true_and]
  have high (h : ℕ) (hh : h ∈ I) : layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h)+(if ¬IsZOCovered c h then L h else 0) := by
    by_cases hz : IsZOCovered c h
    · simpa only [a,b,dif_pos hz,hz,not_true_eq_false,if_false,Nat.add_zero] using hz.choose_spec.choose_spec.2.2
    · simp only [a,b,dif_neg hz,hz,not_false_eq_true,if_true]
      dsimp only [L]
      omega
  have hsum := sum_le_sum high
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.sum_filter] at hsum
  change (∑ h ∈ I,layerW c.F h) ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+(∑ h ∈ T,L h) at hsum
  obtain ⟨_,_,_,_,active,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  let fee := Nat.log 2 M+1+(if 3 ≤ M ∧ (U-1=1 ∨ V-1=1) then 0 else 1)
  have hfee : fee ≤ M+1 := by
    have hlog := Nat.log_lt_self 2 (by omega : M≠0)
    dsimp only [fee]; split_ifs <;> omega
  have peel := degree_peel_sum_topTau_skip_allM_exp (D := c.D) (s := c.D+1) (α₀ := U-1) (β₀ := V-1)
    (by omega : 2 ≤ M) (by omega) (by omega) (by omega) (by omega) c.hn (isValidSeq_exactRemQK _ _ _ _ active)
    (c.hS_rest w.K_star) (c.arrows_F_blue w.hK) c.hIH (c.targetLFam_F_blue_lt w.hK active) a b
    (fun h _ => offset h) (fun h hh => (offset h).1)
  have emp : Icc (c.D+1+1) c.D=∅ := Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel,emp,sum_empty,Nat.add_zero] at peel
  change (∑ h ∈ Icc 1 M,layerW (c.F_blue w.K_star) h)+tauAB c.H (U-1) (V-1)+(∑ h ∈ I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard+fee at peel
  have hlo := sum_le_sum low
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hlo
  have hc : M+1+I.card=c.D := by change M+1+(Icc (M+2) c.D).card=c.D; rw [Nat.card_Icc]; omega
  have hmul := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul,Nat.one_mul] at hmul
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hneed := (Nat.le_add_right ..).trans c.hneed
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_M_M1 _ (le_trans (by decide : 1 ≤ 3) hM) hD]
  change (∑ h ∈ Icc 1 M,layerW c.F h)+layerW c.F (M+1)+(∑ h ∈ I,layerW c.F h)+_ ≤ _
  linarith only [hlo,peel,hsum,pay,hfee,win,hneed,hmul,he]

/-- A first wide violation with a blue-covered preceding prefix closes for
all component boundaries and all interior index pairs. -/
theorem fitBdry_open_wide_prefix_close {c : CaseIICtx} (top : CaseIITopData c) {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (hn : ¬IsZOCovered c (M+1)) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (uv : U+V=M+2) (size : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V)
    (dom : layerW c.F (M+1)+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (trig : gap2Q w.w_star w.b_star V < countGe w.b' V)
    (bad : c.Δ+(countGe w.b' (M+1)-(w.w_star+1-w.a'.length)) < layerW c.F (M+1))
    (low : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h) : c.Goal := by
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  obtain closed | ⟨hj,tail⟩ := fitBdry_open_wide_only_tail top w o hno big hit hw h3 hM hD hn hmid hU hV hx dom bad
  · exact closed
  have raw : layerW c.F (M+1) ≤ c.Δ+countGe w.a' U := by
    linarith only [dom,(countGe_antitone_nat w.b' hV).trans hw,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))]
  obtain ⟨P,small,gain⟩ := fitBdry_open_wide_quarter top w o (by omega) hU hV hx trig dom
  exact prefix_pay w o top hM hD hj hU hV uv hx raw small gain tail low

end Erdos561
