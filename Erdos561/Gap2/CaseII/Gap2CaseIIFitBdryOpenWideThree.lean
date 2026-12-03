module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWidePair
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowUnique
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowDonor
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWidePeel

public section

open Finset

namespace Erdos561

private lemma blue_two {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hn3 : ¬IsZOCovered c 3) (h3 : layerW c.F 3+w.w_star=c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hx : 1 ≤ countGe w.a' 3) : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1) := by
  have ⟨hj,_,hx0,_⟩ := fitBdry_open_anchor_large top w o big
  have hx2 := hx0.trans (countGe_antitone_nat w.b' hj)
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hpack := (fitBdry_open_filtered_mul w.b' 3).trans (fitBdry_open_budget_pack_three top w hs le_rfl hn3 h3.le)
  have hred := fitBdry_open_slice_le w top.hk0 (h := 3) (U := 3) (V := 1)
    (by decide) (by decide) le_rfl rfl hx ((countGe_one_eq_length w.hb') ▸ isValidSeq_length_pos w.hb')
  rw [countGe_one_eq_length w.hb'] at hred
  have h1 := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ w.b'.length))
  have hs1 := isValidSeq_length_pos w.ha'
  have h2 := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' 3)))
  have comp : countGe w.a' 2+w.b'.length ≤ w.a'.length+countGe w.b' 2 := by
    linarith only [hred,h3,h1,h2,big,hx2,hpack,Nat.zero_le (countGe w.a' 3)]
  by_cases hp : 1 ≤ layerW c.F 2
  · obtain ⟨U,V,hu,hv,hsum,hdom⟩ := fitBdry_k0_UV_le w top.hk0 (by decide : 1 ≤ 2) hp
    rcases (show (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rwa [countGe_one_eq_length w.ha'] at hdom
    · rw [countGe_one_eq_length w.hb'] at hdom
      exact hdom.trans (Nat.add_le_add_left (Nat.sub_le_sub_right comp 1) _)
  · have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
    rw [Nat.eq_zero_of_not_pos hp,Nat.zero_add]
    linarith only [hΔ,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le c.X.card,
      Nat.zero_le (w.a'.length+countGe w.b' 2-1)]

/-- At a pure, non-covered third layer, the omitted height and all higher pure
charges cost at most half a component including the full third-layer gap. -/
private lemma half_cost {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hn3 : ¬IsZOCovered c 3) (h3 : layerW c.F 3+w.w_star=c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hw : countGe w.b' 2 ≤ w.w_star+1) {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hn : ¬IsZOCovered c s) :
    2*(layerW c.F s+(layerW c.F 3-c.Δ)+(∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h))+2 ≤ 2*c.Δ+w.w_star := by
  let I := Icc (s+1) c.D
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  let k := w.w_star+1-w.a'.length
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : excessSum w.a' < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hpack := fitBdry_open_budget_pack_three top w hsl le_rfl hn3 h3.le
  have h3pos : c.Δ < layerW c.F 3 := Nat.lt_of_not_ge (fun hle => hn3 ⟨0,2,rfl,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  have h3sub := Nat.sub_add_cancel h3pos.le
  have h3sum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' 3)))
  have hanc : layerW c.F 3-c.Δ+k = countGe w.b' 3 := by linarith only [h3,h3sub,h3sum,hk]
  have hypos : k+1 ≤ countGe w.b' 3 := by linarith only [hanc,h3sub,h3pos]
  have hns : s ∉ I := fun hm => Nat.not_succ_le_self s (mem_Icc.mp hm).1
  have hnot3 : 3 ∉ insert s I := by
    intro h; rcases mem_insert.mp h with e | hh
    · omega
    · have := (mem_Icc.mp hh).1; omega
  have htail := fitBdry_open_tail_degrees (by decide : 1 ≤ 3) (insert 3 (insert s I))
    (fun h hh => by
      rcases mem_insert.mp hh with rfl | hh
      · exact le_rfl
      rcases mem_insert.mp hh with rfl | hh
      · exact le_trans (by decide) hs4
      · exact le_trans (by omega : 3 ≤ s+1) (mem_Icc.mp hh).1) w.b'
  rw [sum_insert hnot3,sum_insert hns] at htail
  have ht := htail.trans hpack
  have cc := sum_le_sum (fun h (_ : h ∈ I) => fitBdry_open_multi_twice_cost (h := h) w hsl)
  rw [← Finset.mul_sum] at cc
  have hh2 : s ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by decide) hs4,hsD⟩
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh2 hn
  change 2*(layerW c.F s+(layerW c.F 3-c.Δ)+(∑ h ∈ I,fitBdryMultiTailCost w h))+2 ≤ _
  by_cases h1 : U=1
  · have hv : V=s := by linarith only [hsum,h1]
    rw [h1,hv,countGe_one_eq_length w.ha'] at hdom
    have hy := countGe_antitone_nat w.b' (le_trans (by decide : 3 ≤ 4) hs4)
    have hsy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' s)))
    linarith only [ht,cc,hdom,hk,hsy,hy,hanc,he,Nat.zero_le (excessSum w.a')]
  · have hu := lt_of_le_of_ne hU (Ne.symm h1)
    have x := (countGe_antitone_nat w.a' hu).trans hE
    have y := (countGe_antitone_nat w.b' hV).trans hw
    have hpos : 1 ≤ countGe w.a' U+countGe w.b' V := by
      by_contra hz
      rw [Nat.eq_zero_of_not_pos hz,Nat.zero_sub] at hdom
      exact hn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,by linarith only [hdom,Nat.zero_le w.w_star,Nat.zero_le (tauAB c.H 0 (s-1))]⟩
    linarith only [ht,cc,hanc,he,hypos,hdom,Nat.sub_add_cancel hpos,x,y,Nat.zero_le (countGe w.b' s),Nat.zero_le k]

/-- If the first non-covered high layer is the mixed donor, each higher
pure charge consumes at least four blue degree counts. -/
private lemma mixed_cost {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hn3 : ¬IsZOCovered c 3)
    (h3 : layerW c.F 3+w.w_star=c.Δ+(w.a'.length+countGe w.b' 3-1)) {s U : ℕ} (hs4 : 4 ≤ s) (hU : 3 ≤ U)
    (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    (hW : layerW c.F s ≤ c.Δ+countGe w.a' U) :
    3*((layerW c.F 3-c.Δ)+∑ h ∈ Icc 4 c.D, fitBdryMultiTailCost w h)+3 ≤ w.w_star := by
  classical
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  let k := w.w_star+1-w.a'.length
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : excessSum w.a' < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : 2*countGe w.a' U ≤ excessSum w.a' :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ U-1)).trans (mul_countGe_le_excessSum w.ha' (le_trans (by decide) hU))
  have pack := fitBdry_open_budget_pack_three top w hsl le_rfl hn3 h3.le
  have h3pos : c.Δ < layerW c.F 3 := Nat.lt_of_not_ge (fun hle => hn3 ⟨0,2,rfl,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  have h3sub := Nat.sub_add_cancel h3pos.le
  have h3sum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' 3)))
  have hanc : layerW c.F 3-c.Δ+k = countGe w.b' 3 := by linarith only [h3,h3sub,h3sum,hk]
  let I := Icc 4 c.D
  have hnot3 : 3 ∉ I := fun h => Nat.not_succ_le_self 3 (mem_Icc.mp h).1
  have t := fitBdry_open_tail_degrees (by decide : 1 ≤ 3) (insert 3 I) (fun h hh => by
    rcases mem_insert.mp hh with rfl|hm
    · exact le_rfl
    · exact le_trans (by decide) (mem_Icc.mp hm).1) w.b'
  rw [sum_insert hnot3] at t
  have ht := t.trans pack
  have high (h : ℕ) (hh : h ∈ I) : 4*fitBdryMultiTailCost w h ≤ countGe w.b' h := by
    unfold fitBdryMultiTailCost
    split_ifs with hp
    · have hsh : s ≤ h := by
        by_contra! small
        exact hp.2.1 (hmid h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,by omega⟩))
      have hWs : layerW c.F h ≤ c.Δ+countGe w.a' U := (layerW_shiftFam_antitone c.hn c.hm c.hS (le_trans (by decide) hs4) hsh).trans hW
      let d := min (k-excessSum w.a') (layerW c.F h-c.Δ)
      have d1 : d ≤ k-excessSum w.a' := min_le_left .. 
      have d2 : d ≤ layerW c.F h-c.Δ := min_le_right ..
      have hpos : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hz => hp.2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hz.trans (Nat.le_add_right ..)⟩)
      have hsum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
      change 4*d ≤ countGe w.b' h
      linarith only [d1,d2,hWs,hE,hp.2.2,hk,hsum,Nat.sub_add_cancel hpos.le,Nat.sub_add_cancel he.le]
    · exact Nat.zero_le _
  have hc := sum_le_sum high
  rw [←Finset.mul_sum] at hc
  have h0 := Nat.zero_le (∑ h ∈ I, countGe w.b' h)
  change 3*((layerW c.F 3-c.Δ)+∑ h ∈ I, fitBdryMultiTailCost w h)+3 ≤ _
  linarith only [ht,hc,hanc,he,h0,Nat.zero_le (excessSum w.a')]

/-- A moderate wide violation closes for any anchor when the third layer is
pure and is not ZO-covered. -/
theorem fitBdry_open_wide_pure_three_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (wide : FitBdryMixedWide w) (hn3 : ¬IsZOCovered c 3)
    (pure : layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1)) : c.Goal := by
  classical
  obtain ⟨g,hg,hgn,_,_,U,V,hU,_,huv,_,size,dom,_,onlyTwo⟩ := wide
  have ve : V=2 := onlyTwo (Nat.le_of_not_gt (fun htr => hn3 (fitBdry_blue_trig_single_slice_ZO top w (by decide) htr pure).2))
  subst V
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,hw]
  have ⟨hj,_,hxy,_⟩ := fitBdry_open_anchor_large top w o big
  have hy3 : 1 ≤ countGe w.b' 3 := (le_trans (by omega : 1 ≤ countGe w.a' 2+2) hxy).trans (countGe_antitone_nat w.b' hj)
  have hxl : countGe w.a' 1=w.a'.length := countGe_one_eq_length w.ha'
  have lower := fitBdry_open_slice_le w top.hk0 (h := 3) (U := 1) (V := 3) (by decide) le_rfl (by decide) rfl
    (hxl ▸ isValidSeq_length_pos w.ha') hy3
  rw [hxl] at lower
  have h3 := le_antisymm pure lower
  have hx3 := hx.trans (countGe_antitone_nat w.a' hU)
  have hx2 := hx3.trans (countGe_antitone_nat w.a' (by decide : 2 ≤ 3))
  have size2 := size.trans (Nat.add_le_add_right (countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hU)) _)
  let q := gap2Q w.w_star w.b_star 2
  let p := w.w_star-q
  let P := fitBdry_budget_component_credit w
  let O := fitBdry_budget_other_credit w
  have hc3 : w.w_star ≤ 3*P+1 := fitBdry_budget_third top w
  have hq : 3*q ≤ 2*w.w_star+1+w.b_star := gap2Q_mul_le ..
  have hqw : q ≤ w.w_star := by linarith only [hq,fitBdry_bstar_lt_wstar top w]
  have hqadd : p+q=w.w_star := Nat.sub_add_cancel hqw
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  have hO : w.b_star ≤ 6*O+1 := fitBdry_budget_other_gain top w
  have gain := fitBdry_open_wide_gain top w (le_trans (by decide) hU) le_rfl hit hx
  have hcap : (w.K_star.card+noTrigBCap w.b_star U 2)/3 ≤ q := by
    change _ ≤ (2*w.w_star+1+w.b_star)/3
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have credit : p+O ≤ w.w_star-(w.K_star.card+noTrigBCap w.b_star U 2)/3+O :=
    Nat.add_le_add_right (Nat.sub_le_sub_left hcap _) _
  have hsum := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' 2)))
  have donor : layerW c.F g+(p+O) ≤ c.Δ+tauAB c.H (U-1) 1 := by linarith only [gain,credit,hsum,dom]
  have hab : (U-1)+1=g-1 := by omega
  let T := (Icc 4 c.D).filter (fun j => ¬IsZOCovered c j)
  have hgm : g ∈ T := mem_filter.mpr ⟨hg,hgn⟩
  have hne : T.Nonempty := ⟨g,hgm⟩
  let s := T.min' hne
  have hs := mem_filter.mp (T.min'_mem hne)
  have hs4 := (mem_Icc.mp hs.1).1
  have hsD := (mem_Icc.mp hs.1).2
  have hsg : s ≤ g := T.min'_le g hgm
  have hmid (i : ℕ) (hi : i ∈ Icc 4 (s-1)) : IsZOCovered c i := by
    by_contra hz
    have hsi : s ≤ i := T.min'_le i (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by have := (mem_Icc.mp hi).2; omega⟩,hz⟩)
    have := (mem_Icc.mp hi).2
    omega
  have two := blue_two top w o big hn3 h3 hx3
  by_cases first : s=g
  · have hbound : layerW c.F s ≤ c.Δ+countGe w.a' U := by rw [first]; linarith only [dom,hsum,hw]
    have cost := mixed_cost top w o hn3 h3 hs4 hU hmid hbound
    have comp : countGe w.a' 1=w.a'.length := countGe_one_eq_length w.ha'
    have blue2 := fitBdry_blue_lower_slice_surplus top w o.ht_gt (h := 2) (U := 1) (V := 2) (j := 2) (credit := p)
      (by decide) le_rfl (by decide) rfl le_rfl le_rfl (comp ▸ isValidSeq_length_pos w.ha') hit (comp ▸ two)
      (by linarith only [hqadd])
    apply fitBdry_open_wide_blue_paid w top o hno hg hab donor blue2
    have hpos : c.Δ ≤ layerW c.F 3 := Nat.le_of_lt (Nat.lt_of_not_ge (fun hz =>
      hn3 ⟨0,2,rfl,Or.inl rfl,hz.trans (Nat.le_add_right ..)⟩))
    linarith only [cost,hq,hbc,hO,hqadd,Nat.sub_add_cancel hpos,c.hBonus_pos]
  · have pair := fitBdry_open_wide_pair_gain top w hit hx2
    change countGe w.a' 2+countGe w.b' 2+P ≤ w.w_star+1+tauAB c.H 1 1 at pair
    have ht3 : layerW c.F 3+P ≤ c.Δ+tauAB c.H 1 1+(layerW c.F 3-c.Δ) := by
      have hpos : c.Δ ≤ layerW c.F 3 := Nat.le_of_lt (Nat.lt_of_not_ge (fun hle =>
        hn3 ⟨0,2,rfl,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩))
      linarith only [pair,size2,Nat.sub_add_cancel hpos]
    have ht2 := (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit two).1
    apply fitBdry_open_wide_skip_paid w top o hno hs4 hsD hmid
      (mem_Icc.mpr ⟨lt_of_le_of_ne hsg first,(mem_Icc.mp hg).2⟩) hab donor ht2 ht3
    have cost := half_cost top w o hno hn3 h3 hw hs4 hsD hs.2
    change layerW c.F s+(layerW c.F 3-c.Δ)+(∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+1 ≤
      c.Δ+c.Bonus+p+P+(p+O)
    linarith only [cost,hc3,hq,hqadd,hbc,c.hBonus_pos,Nat.zero_le O,Nat.zero_le p]

/-- At a non-covered third layer the only possible slices are `(1,3)` and
`(2,2)`. Both close the moderate wide case, for every anchor height. -/
theorem fitBdry_open_wide_nonZO_three_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (wide : FitBdryMixedWide w) (hn3 : ¬IsZOCovered c 3) : c.Goal := by
  obtain ⟨U,V,hU,hV,hsum,dom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno
    (mem_Icc.mpr ⟨by decide,le_trans (by decide : 3 ≤ 5) c.hD5⟩) hn3
  rcases (show (U=1 ∧ V=3) ∨ (U=2 ∧ V=2) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [countGe_one_eq_length w.ha'] at dom
    exact fitBdry_open_wide_pure_three_close top w o hno big hit hw wide hn3 dom
  · obtain ⟨_,_,_,_,_,u,v,hu,hv,_,_,size,_⟩ := wide
    have x := countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hu)
    have y := (countGe_antitone_nat w.b' hv).trans hw
    exact fitBdry_open_mixed_three_donor top w o hno big hit (by linarith only [size,x,y]) hw dom

/-- A witness anchored at three supplies the local pure, non-covered layer automatically. -/
theorem fitBdry_open_wide_three_close {c : CaseIICtx} (top : CaseIITopData c) (w : TrappedWitness c 3)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (wide : FitBdryMixedWide w) : c.Goal :=
  fitBdry_open_wide_pure_three_close top w o hno big hit hw wide o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le

end Erdos561
