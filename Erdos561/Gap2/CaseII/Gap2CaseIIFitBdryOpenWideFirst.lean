module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWideThree
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetBlue
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetRight

public section

open Finset
open scoped Classical

namespace Erdos561

private noncomputable abbrev strong {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) :=
  ∑ K ∈ c.Ks.toFinset.erase w.K_star, (K.card/2-(K.card+bdryDef c.G c.D K)/4)

private lemma strong_gain {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j) :
    w.b_star ≤ 2*strong w+1 := by
  by_cases hb : 1 ≤ w.b_star
  swap
  · exact le_trans (le_of_not_ge hb) (Nat.le_add_left ..)
  have hm : w.b_star ∈ c.Ks.map (bdryDef c.G c.D) := List.mem_map.mpr ⟨_,w.hK,rfl⟩
  have hKs := top.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem hm))
  let rest := c.Ks.toFinset.erase w.K_star
  have hcard : 1 ≤ rest.card := by
    have h := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup c.hnd] at h
    change (c.Ks.toFinset.erase w.K_star).card+1 = _ at h
    change 1 ≤ (c.Ks.toFinset.erase w.K_star).card
    linarith only [h,hKs]
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hcard
  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)
  let a := (K.card+bdryDef c.G c.D K)/4
  have ha : a ≤ K.card/2 :=
    (Nat.div_le_div_left (by decide : 3 ≤ 4) (by decide)).trans (fitBdry_budget_q_other hKm)
  have hpos := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5)
  have hbk := top.hbdry3 K hKm
  have hb0 := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb0
  have hmk : c.D+1 ≤ K.card := (c.hcomp K hKm).hge
  have hk := c.hodd K hKm
  have had : 4*a ≤ K.card+bdryDef c.G c.D K := Nat.mul_div_le ..
  have hd : w.b_star ≤ 2*(K.card/2-a)+1 := by
    linarith only [hpos,hbk,hb0,hmk,hk,had,Nat.sub_add_cancel ha]
  have hle := Finset.single_le_sum (f := fun A : Finset (Fin c.N) => A.card/2-(A.card+bdryDef c.G c.D A)/4)
    (fun A _ => Nat.zero_le _) hK
  exact hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)

private lemma pure_half {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) {s : ℕ} (hs : 4 ≤ s) (hn : ¬IsZOCovered c s)
    (pure : layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) :
    2*(layerW c.F s+∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+4 ≤ 2*c.Δ+w.w_star := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨hW,hy⟩ := fitBdry_open_multi_anchor_bound w hsl hn pure
  have hpack := fitBdry_open_budget_pack_three top w hsl (le_trans (by decide) hs) hn pure
  let I := Icc (s+1) c.D
  have hns : s ∉ I := fun h => Nat.not_succ_le_self s (mem_Icc.mp h).1
  have t := fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 4) hs) (insert s I)
    (fun h hh => by
      rcases mem_insert.mp hh with rfl|hm
      · exact le_rfl
      · exact (Nat.le_succ s).trans (mem_Icc.mp hm).1) w.b'
  rw [sum_insert hns] at t
  have ht := t.trans hpack
  have low := Nat.mul_le_mul_right (countGe w.b' s) (by omega : 3 ≤ s-1)
  have cc := sum_le_sum (fun h (_ : h ∈ I) => fitBdry_open_multi_twice_cost (h := h) w hsl)
  rw [←Finset.mul_sum] at cc
  change 2*(layerW c.F s+∑ h ∈ I, fitBdryMultiTailCost w h)+4 ≤ _
  linarith only [hW,hy,ht,low,cc,Nat.zero_le (w.w_star+1-w.a'.length)]

/-- A red star of height s allows the pure blue bound at s to be compared
to the right endpoint at two. -/
private lemma left_two {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    {s : ℕ} (hs : 4 ≤ s) (hn : ¬IsZOCovered c s)
    (pure : layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) (hx : 1 ≤ countGe w.a' s) :
    layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1) := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨hj,hyj,hxy,_⟩ := fitBdry_open_anchor_large top w o big
  have hy3 := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans hyj
  have pack := (fitBdry_open_filtered_mul w.b' s).trans
    (fitBdry_open_budget_pack_three top w hsl (le_trans (by decide) hs) hn pure)
  have hy4 := (Nat.mul_le_mul_right (countGe w.b' s) hs).trans pack
  have hred := fitBdry_open_slice_le w top.hk0 (h := s) (U := s) (V := 1) (le_trans (by decide) hs)
    (le_trans (by decide) hs) le_rfl rfl hx ((countGe_one_eq_length w.hb') ▸ isValidSeq_length_pos w.hb')
  rw [countGe_one_eq_length w.hb'] at hred
  have h1 := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ w.b'.length))
  have h2 := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' s)))
  have comp : countGe w.a' 2+w.b'.length ≤ w.a'.length+countGe w.b' 2 := by
    linarith only [hred,h1,h2,pure,hy3,hy4,hxy,big,Nat.zero_le (countGe w.a' s)]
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

private lemma mixed_width {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    {s : ℕ} (hs : s ∈ Icc 2 c.D) (hn : ¬IsZOCovered c s) (hw : countGe w.b' 2 ≤ w.w_star+1)
    (mix : ¬layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) :
    layerW c.F s ≤ c.Δ+excessSum w.a' := by
  obtain ⟨U,V,hu,hv,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hs hn
  have hU2 : 2 ≤ U := by
    by_contra! small
    have he : U=1 := by omega
    have hv' : V=s := by omega
    rw [he,hv',countGe_one_eq_length w.ha'] at hdom
    exact mix hdom
  have hE : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have xpos : 1 ≤ countGe w.a' U+countGe w.b' V := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,Nat.zero_sub] at hdom
    exact hn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,by linarith only [hdom,Nat.zero_le w.w_star,Nat.zero_le (tauAB c.H 0 (s-1))]⟩
  linarith only [hdom,Nat.sub_add_cancel xpos,(countGe_antitone_nat w.a' hU2).trans hE,(countGe_antitone_nat w.b' hv).trans hw]

private lemma mixed_third {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    {s : ℕ} (hs4 : 4 ≤ s) (hW : layerW c.F s ≤ c.Δ+excessSum w.a') :
    3*(layerW c.F s+∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+3 ≤ 3*c.Δ+w.w_star ∧
    3*(excessSum w.a'+1) ≤ w.w_star := by
  classical
  let E := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : E<k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  obtain ⟨hj,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have hv : w.v=j := by linarith only [w.huv,o.hu1]
  have hz : layerW c.F' j+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 := w.hW'_lt
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hz
  have hp3 := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans hpack
  have hcap : 3*(E+1) ≤ w.w_star := by
    linarith only [hz,Nat.sub_le (w.a'.length+countGe w.b' j) 1,hp3,he,hk,Nat.zero_le (layerW c.F' j)]
  refine ⟨?_,hcap⟩
  let I := Icc (s+1) c.D
  let T := I.filter (fun h => 0<fitBdryMultiTailCost w h)
  have sub : T ⊆ I := filter_subset ..
  have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr ⟨le_trans (by omega : 4 ≤ s+1) (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
  have sumEq : (∑ h ∈ I,fitBdryMultiTailCost w h) = ∑ h ∈ T,fitBdryMultiTailCost w h :=
    (sum_subset sub (fun h hi hn => Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)))).symm
  change 3*(layerW c.F s+∑ h ∈ I,fitBdryMultiTailCost w h)+3 ≤ _
  rw [sumEq]
  change layerW c.F s ≤ c.Δ+E at hW
  by_cases ne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.add_zero]
    linarith only [hcap,hW]
  have should (h : ℕ) (hh : h ∈ T) : h ∈ c.T ∧ ¬IsZOCovered c h ∧
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    have pos := (mem_filter.mp hh).2
    by_contra no
    simp only [fitBdryMultiTailCost,if_neg no,Nat.lt_irrefl] at pos
  have per (h : ℕ) (hh : h ∈ T) : E+2*fitBdryMultiTailCost w h ≤ countGe w.b' h ∧
      fitBdryMultiTailCost w h ≤ E := by
    have hp := should h hh
    have hdom : layerW c.F h ≤ layerW c.F s := layerW_shiftFam_antitone c.hn c.hm c.hS
      (le_trans (by decide) hs4) (le_trans (Nat.le_succ _) (mem_Icc.mp (sub hh)).1)
    have hpos : c.Δ ≤ layerW c.F h := Nat.le_of_lt (Nat.lt_of_not_ge (fun hle =>
      hp.2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩))
    have d1 : fitBdryMultiTailCost w h ≤ k-E := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_left ..
    have d2 : fitBdryMultiTailCost w h ≤ layerW c.F h-c.Δ := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_right ..
    have hsum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
    constructor <;> linarith only [d1,d2,hpos,hdom,hW,hk,hsum,hp.2.2,Nat.sub_add_cancel hpos,Nat.sub_add_cancel he.le]
  have total := fitBdry_open_budget_sum top w hsl T sub4 ne (fun h hh => (should h hh).2.1) (fun h hh => (should h hh).2.2)
  let r := T.min' ne
  have hr := T.min'_mem ne
  have hRy : E+1 ≤ countGe w.b' r := by linarith only [(per r hr).1,(mem_filter.mp hr).2]
  have hR := Nat.mul_le_mul (by have := (mem_Icc.mp (sub hr)).1; omega : 3 ≤ r-1) hRy
  have hsumCost := sum_le_sum (fun h hh => show 3*fitBdryMultiTailCost w h ≤ countGe w.b' h by linarith only [(per h hh).1,(per h hh).2])
  rw [←Finset.mul_sum] at hsumCost
  change (r-1)*countGe w.b' r+_ ≤ _ at total
  linarith only [hsumCost,hR,total,hW]

/-- A wide donor saves a quarter of the component after the graph restrictions
at the pure anchor are imposed. -/
theorem fitBdry_open_wide_quarter {c : CaseIICtx} (top : CaseIITopData c) {j s U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hj : 4 ≤ j) (hU : 3 ≤ U) (hV : 2 ≤ V)
    (hx : 1 ≤ countGe w.a' U) (hit : gap2Q w.w_star w.b_star V < countGe w.b' V)
    (dom : layerW c.F s+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1)) :
    ∃ P, w.w_star ≤ 4*P+3 ∧ layerW c.F s+P ≤ c.Δ+tauAB c.H (U-1) (V-1) := by
  let q := gap2Q w.w_star w.b_star V
  let p := w.w_star-q
  have hc := gap2Q_mul_le w.w_star w.b_star 2
  have q2 : q ≤ gap2Q w.w_star w.b_star 2 := gap2Q_anti w.w_star w.b_star hV
  have qw : q ≤ w.w_star := by linarith only [hc,q2,fitBdry_bstar_lt_wstar top w]
  have hq : p+q=w.w_star := Nat.sub_add_cancel qw
  have cap : (w.K_star.card+noTrigBCap w.b_star U V)/(V+1) ≤ q := by
    change _ ≤ (2*w.w_star+1+w.b_star)/(V+1)
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have donor {A : ℕ} (gain : countGe w.a' U+countGe w.b' V+
      (w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+A) ≤ w.w_star+1+tauAB c.H (U-1) (V-1)) :
      layerW c.F s+(p+A) ≤ c.Δ+tauAB c.H (U-1) (V-1) := by
    have hdiff : p ≤ w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1) := Nat.sub_le_sub_left cap _
    linarith only [gain,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V))),dom,hdiff]
  by_cases hb : 3*w.b_star ≤ w.w_star
  · refine ⟨_,?_,donor (fitBdry_open_wide_gain top w (le_trans (by decide) hU) hV hit hx)⟩
    linarith only [hb,hq,hc,q2,fitBdry_budget_other_gain top w,Nat.zero_le w.w_star]
  · have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
    have hbc := top.hbdry3 w.K_star w.hK
    change 3*w.b_star ≤ c.D-1 at hbc
    have empty : c.Ks.toFinset.erase w.K_star \ w.Ks₁=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro K hK
      have dim := fitBdry_budget_blue_dimension top w hsl hj o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le hK
      linarith only [dim,hbc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),Nat.lt_of_not_ge hb,
        Nat.zero_le (w.w_star+1-w.a'.length),Nat.zero_le w.w_star]
    refine ⟨_,?_,donor (A := strong w) (fitBdry_open_wide_gain_at top w (L := 3) (by decide) hU hV (.inr empty) hit hx)⟩
    linarith only [hq,hc,q2,strong_gain top w,Nat.zero_le w.b_star,Nat.zero_le w.w_star]

/-- A mixed donor strictly after the first high non-covered layer pays that
layer and the full pure tail, whether the first layer is pure or mixed. -/
theorem fitBdry_open_wide_later_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) {s g U V : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hsn : ¬IsZOCovered c s) (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    (hsg : s<g) (hgD : g ≤ c.D) (hU : 3 ≤ U) (hV : 2 ≤ V) (huv : U+V=g+1)
    (size : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V)
    (dom : layerW c.F g+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (htr : gap2Q w.w_star w.b_star V < countGe w.b' V) : c.Goal := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  have hgt : g ∈ Icc (s+1) c.D := mem_Icc.mpr ⟨hsg,hgD⟩
  have hab : (U-1)+(V-1)=g-1 := by omega
  let pure := layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)
  have mix (hm : ¬pure) := mixed_width top w hno (mem_Icc.mpr ⟨le_trans (by decide) hs4,hsD⟩) hsn hw hm
  have third (hm : ¬pure) := mixed_third top w o big hs4 (mix hm)
  have hcost : 2*(layerW c.F s+∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+4 ≤ 2*c.Δ+w.w_star := by
    by_cases hp : pure
    · exact pure_half top w o hs4 hsn hp
    · have hn : c.Δ < layerW c.F s := Nat.lt_of_not_ge (fun he => hsn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
      linarith only [(third hp).1,hn,Nat.zero_le (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)]
  have ht3 := fitBdry_open_multi_three_cost w top o hno
  have cz : fitBdryMultiTailCost w 3=0 := by
    unfold fitBdryMultiTailCost
    exact if_neg (fun h => h.2.1 h3)
  rw [cz,Nat.add_zero] at ht3
  have ht2 := fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top w hno hit)
  let q := gap2Q w.w_star w.b_star V
  let p := w.w_star-q
  have q2 := gap2Q_mul_le w.w_star w.b_star 2
  have qw : q ≤ w.w_star := by
    dsimp only [q]; linarith only [gap2Q_anti w.w_star w.b_star hV,q2,fitBdry_bstar_lt_wstar top w]
  have qp : p+q=w.w_star := Nat.sub_add_cancel qw
  have cap : (w.K_star.card+noTrigBCap w.b_star U V)/(V+1) ≤ q := by
    change _ ≤ (2*w.w_star+1+w.b_star)/(V+1)
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have inside := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))
  have donor {O : ℕ} (gain : countGe w.a' U+countGe w.b' V+
      (w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+O) ≤ w.w_star+1+tauAB c.H (U-1) (V-1)) :
      layerW c.F g+(p+O) ≤ c.Δ+tauAB c.H (U-1) (V-1) := by
    have hdiff : p ≤ w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1) := Nat.sub_le_sub_left cap _
    linarith only [gain,inside,dom,hdiff]
  have close {A O : ℕ} (ha : layerW c.F 2+A ≤ c.Δ+tauAB c.H 0 1)
      (gain : layerW c.F g+(p+O) ≤ c.Δ+tauAB c.H (U-1) (V-1))
      (pay : w.w_star ≤ 2*(A+p+O)+3) : c.Goal := by
    apply fitBdry_open_wide_skip_paid w top o hno hs4 hsD hmid hgt hab gain ha (S₃ := 0) (C₃ := 0) ht3
    linarith only [hcost,pay,c.hBonus_pos]
  have cheap := fitBdry_budget_other_gain top w
  have rich := strong_gain top w
  have hbc := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hbc
  have hbw : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  by_cases hv : 3 ≤ V
  · have gain := donor (O := strong w) (fitBdry_open_wide_gain_at top w (L := 3) (by decide) hU hV (Or.inl hv) htr hx)
    have q3 : 4*q ≤ 2*w.w_star+1+w.b_star :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hv)).trans (gap2Q_mul_le ..)
    exact close (A := 0) ht2 gain (by linarith only [q3,qp,rich,Nat.zero_le (strong w)])
  · have ve : V=2 := by omega
    have hsU : s ≤ U := by omega
    have hxs := hx.trans (countGe_antitone_nat w.a' hsU)
    by_cases hpure : pure
    swap
    · have gain := donor (fitBdry_open_wide_gain top w (le_trans (by decide) hU) hV htr hx)
      have hq : q=gap2Q w.w_star w.b_star 2 := congrArg (gap2Q w.w_star w.b_star) ve
      have pay {A : ℕ} (low : layerW c.F 2+A ≤ c.Δ+tauAB c.H 0 1)
          (budget : w.w_star ≤ 3*(A+p+fitBdry_budget_other_credit w)+3) : c.Goal := by
        apply fitBdry_open_wide_skip_paid w top o hno hs4 hsD hmid hgt hab gain low (S₃ := 0) (C₃ := 0) ht3
        linarith only [(third hpure).1,budget,c.hBonus_pos]
      by_cases left : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)
      · have lo := (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit left).1
        apply pay (A := p) (by simpa only [p,hq] using lo)
        linarith only [cheap,q2,qp,hq,hbw]
      · have hr := fitBdry_open_slice_le w top.hk0 (h := s) (U := s) (V := 1) (le_trans (by decide) hs4)
          (le_trans (by decide) hs4) le_rfl rfl hxs ((countGe_one_eq_length w.hb') ▸ isValidSeq_length_pos w.hb')
        rw [countGe_one_eq_length w.hb'] at hr
        have ton := Nat.sub_add_cancel (le_trans hxs (Nat.le_add_right _ w.b'.length))
        have es := (third hpure).2
        have x2 := hx.trans (countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hU))
        have lo := fitBdry_open_budget_right_surplus top w x2 o.hb_notfit left
        apply pay lo
        have ones := starPackCap_3_bound w.hb' w.K_star.card
        have yt : countGe w.b' 2 ≤ w.b'.length := List.length_filter_le ..
        have sub := Nat.sub_add_cancel yt
        have cap : w.w_star ≤ (w.w_star-starPackCap w.b' w.K_star.card)+starPackCap w.b' w.K_star.card := by omega
        have width := mix hpure
        linarith only [hr,ton,hxs,es,width,ones,sub,cap,w.hK_card,cheap,big,q2,hq,qp,hbw]
    have blue := left_two top w o big hs4 hsn hpure hxs
    have low := (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit blue).1
    have hq : q=gap2Q w.w_star w.b_star 2 := congrArg (gap2Q w.w_star w.b_star) ve
    have low' : layerW c.F 2+p ≤ c.Δ+tauAB c.H 0 1 := by simpa only [p,hq] using low
    by_cases hb : 3*w.b_star ≤ w.w_star
    · have gain := donor (fitBdry_open_wide_gain top w (le_trans (by decide) hU) hV htr hx)
      exact close low' gain (by linarith only [cheap,hb,qp,hq,q2])
    · have empty : c.Ks.toFinset.erase w.K_star \ w.Ks₁=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro K hK
        have dim := fitBdry_budget_blue_dimension top w hsl hs4 hsn hpure hK
        linarith only [dim,hbc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),Nat.lt_of_not_ge hb,
          Nat.zero_le (w.w_star+1-w.a'.length),Nat.zero_le w.w_star]
      have gain := donor (O := strong w) (fitBdry_open_wide_gain_at top w (L := 3) (by decide) hU hV (Or.inr empty) htr hx)
      exact close low' gain (by linarith only [rich,hbw,qp,hq,q2,Nat.zero_le w.w_star])

/-- If the first non-covered high layer is pure, every wide donor is strictly later. -/
theorem fitBdry_open_wide_first_pure_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (wide : FitBdryMixedWide w) {s : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hsn : ¬IsZOCovered c s)
    (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    (pure : layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) : c.Goal := by
  by_cases h3 : IsZOCovered c 3
  swap
  · exact fitBdry_open_wide_nonZO_three_close top w o hno big hit hw wide h3
  obtain ⟨g,hg,hgn,bad,_,U,V,hU,hV,huv,_,size,dom,htr,_⟩ := wide
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hsg : s<g := by
    rcases lt_trichotomy g s with lt | eq | gt
    · exact False.elim (hgn (hmid g (mem_Icc.mpr ⟨(mem_Icc.mp hg).1,by omega⟩)))
    · subst g
      have ⟨bound,hy⟩ := fitBdry_open_multi_anchor_bound w hsl hsn pure
      have h₀ : c.Δ < layerW c.F s := Nat.lt_of_not_ge (fun he => hsn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
      have hk : w.w_star+1-w.a'.length ≤ countGe w.b' s := by linarith only [h₀,bound]
      exact False.elim (by linarith only [bound,bad,Nat.sub_add_cancel hk])
    · exact gt
  exact fitBdry_open_wide_later_close top w o hno big hit hw h3 hs4 hsD hsn hmid hsg (mem_Icc.mp hg).2 hU hV huv size dom htr

end Erdos561
