module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingSlack

public section

open Finset
open scoped Classical

namespace Erdos561

@[expose] noncomputable def fitBdryEndpointDebit (c : CaseIICtx) (h : ℕ) : ℕ :=
  layerW c.F h - (c.Δ + tauAB c.H 0 (h-1))

@[expose] def fitBdryEndpointPays {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (h : ℕ) : Prop :=
  layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star+1-w.a'.length))

/-- A pure endpoint above the zero-offset bound uses at most half of its blue count. -/
theorem fitBdry_endpoint_spec {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h) (dom : fitBdryEndpointPays w h) :
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) ∧
      2 * fitBdryEndpointDebit c h ≤ countGe w.b' h := by
  let C := w.w_star+1-w.a'.length
  let y := countGe w.b' h
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have hc : C + w.a'.length = w.w_star+1 := Nat.sub_add_cancel (hs.trans (Nat.le_succ _))
  have fail : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h := lt_of_not_ge
    (fun le => hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le⟩)
  change layerW c.F h ≤ c.Δ+(y-C) at dom
  have cy : C≤y := by
    by_contra! less
    rw [Nat.sub_eq_zero_of_le less.le,Nat.add_zero] at dom
    linarith only [dom,fail,Nat.zero_le (tauAB c.H 0 (h-1))]
  have sum : 1 ≤ w.a'.length+y := (isValidSeq_length_pos w.ha').trans (Nat.le_add_right ..)
  have countBound := fitBdry_U_bound w o.hfitA hh
  change y ≤ 2*C-excessSum w.a'+tauAB c.H 0 (h-1) at countBound
  refine ⟨?_,?_⟩
  · change _ ≤ c.Δ+(w.a'.length+y-1)
    linarith only [hc,Nat.sub_add_cancel sum,dom,Nat.sub_add_cancel cy]
  · unfold fitBdryEndpointDebit
    change _ ≤ y
    linarith only [countBound,dom,Nat.sub_add_cancel cy,Nat.sub_add_cancel fail.le,
      Nat.sub_le (2*C) (excessSum w.a'),Nat.zero_le (tauAB c.H 0 (h-1))]

/-- The first charged height reserves enough blue degree to pay for the matching deficit. -/
private theorem endpoint_sum {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (P : Finset ℕ)
    (spec : ∀ h ∈ P, 2 ≤ h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h) :
    2*(∑ h ∈ P, fitBdryEndpointDebit c h)+(w.w_star+1-w.a'.length)+1 ≤ max w.w_star (2*w.b_star-2) := by
  by_cases ne : P.Nonempty
  · let r := P.min' ne
    have hr := P.min'_mem ne
    obtain ⟨r2,notZO,pays⟩ := spec r hr
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
    have pure := (fitBdry_endpoint_spec w o r2 notZO pays).1
    have pack := fitBdry_open_budget_reserve w hs r2 notZO pure
    have twice := (Nat.mul_le_mul_right (countGe w.b' r) r2).trans (fitBdry_open_filtered_mul ..)
    have packed : (w.b'.filter (fun x => decide (r ≤ x))).sum ≤ max w.w_star (2*w.b_star-2) := by
      by_cases le : w.b_star ≤ w.w_star+1-countGe w.b' r
      · rw [Nat.sub_eq_zero_of_le le,Nat.add_zero] at pack
        exact pack.trans (le_max_left ..)
      have y := fitBdry_countGe_le_wstar_of_not_ZO w r2 notZO pays
      have pos := Nat.sub_add_cancel (Nat.le_succ_of_le y)
      omega
    have degrees := fitBdry_open_tail_degrees ((by decide : 1≤2).trans r2) P (fun h hh => P.min'_le h hh) w.b'
    have compare := (fitBdry_open_multi_anchor_bound w hs notZO pure).1
    have gt : c.Δ < layerW c.F r := lt_of_not_ge (fun le =>
      notZO ⟨0,r-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
    have firstCount : (w.w_star+1-w.a'.length)+1 ≤ countGe w.b' r := by linarith only [gt,compare]
    have reserve := Nat.mul_le_mul (by omega : 1≤r-1) firstCount
    have total := sum_le_sum (s := P) (fun h hh =>
      (fitBdry_endpoint_spec w o (spec h hh).1 (spec h hh).2.1 (spec h hh).2.2).2)
    rw [← Finset.mul_sum] at total
    rw [Nat.one_mul] at reserve
    linarith only [degrees,packed,total,reserve]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.mul_zero,Nat.zero_add]
    have len : 2≤w.a'.length := by
      have hw := w.hxu_lo
      change c.X.card + 2 ≤ countGe w.a' w.u at hw
      exact (le_trans (Nat.le_add_left ..) hw).trans (List.length_filter_le ..)
    have size := (c.hK_bounds w.hK).2.2.1
    change 3≤w.w_star at size
    omega

/-- Retain the unused short-side matching capacity when only one orientation
has to pay the specified collection of pure hitting-number deficits. -/
theorem fitBdry_orientation_debit_bound {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (P : Finset ℕ)
    (spec : ∀ h ∈ P, 2 ≤ h ∧ ¬IsZOCovered c h ∧
      layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))) :
    2*(∑ h ∈ P, (layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))))+
      (w.w_star+1-w.a'.length)+1 ≤ max w.w_star (2*w.b_star-2) := endpoint_sum w o P spec

private theorem combined_endpoint_sum {c : CaseIICtx} {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (Z : Finset ℕ) (spec : ∀ h ∈ Z, 2 ≤ h ∧ ¬IsZOCovered c h ∧ (fitBdryEndpointPays w h ∨ fitBdryEndpointPays v h)) :
    2*(∑ h ∈ Z, fitBdryEndpointDebit c h)+(w.w_star+1-w.a'.length)+(v.w_star+1-v.a'.length)+2 ≤
      max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) := by
  classical
  let P := Z.filter (fun h => fitBdryEndpointPays w h)
  have left := endpoint_sum w o P (fun h hh => by
    obtain ⟨hz,pay⟩ := mem_filter.mp hh
    exact ⟨(spec h hz).1,(spec h hz).2.1,pay⟩)
  have right := endpoint_sum v p (Z \ P) (fun h hh => by
    obtain ⟨hz,out⟩ := mem_sdiff.mp hh
    obtain ⟨lo,nonzo,pay⟩ := spec h hz
    exact ⟨lo,fun z => nonzo ((isZOCovered_swap_iff c h).mp z),
      pay.resolve_left (fun yes => out (mem_filter.mpr ⟨hz,yes⟩))⟩)
  have debit : fitBdryEndpointDebit c.swap = fitBdryEndpointDebit c := by
    funext h
    simp only [fitBdryEndpointDebit,swap_layerW_F]
    rfl
  rw [debit] at right
  have parts := sum_sdiff (s₁ := P) (s₂ := Z) (f := fitBdryEndpointDebit c) (filter_subset ..)
  linarith only [left,right,parts]

private theorem filtered_debit_sum (c : CaseIICtx) (I Z : Finset ℕ) (sub : Z ⊆ I) :
    (∑ h ∈ I, if h ∈ Z then fitBdryEndpointDebit c h else 0) = ∑ h ∈ Z, fitBdryEndpointDebit c h := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem fitBdry_first_matching_excess {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    layerW c.F 1+excessSum w.a' ≤ c.Δ+matchingNum c.H+(w.w_star+1-w.a'.length) := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have width := fitBdry_k0_W1_le w top.hk0
  have len := isValidSeq_length_pos w.hb'
  have countBound := fitBdry_U_bound_one w o.hfitA
  change w.b'.length ≤ (2*C-excessSum w.a')+_ at countBound
  have pos : 1 ≤ c.Δ+w.a'.length+w.b'.length := len.trans (Nat.le_add_left ..)
  change _ ≤ c.Δ+matchingNum c.H+C
  have id : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (hs.trans (Nat.le_succ _))
  have small := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  change excessSum w.a' < C at small
  omega

private theorem first_matching {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    layerW c.F 1 ≤ c.Δ+matchingNum c.H+(w.w_star+1-w.a'.length) := by
  have kept := fitBdry_first_matching_excess top w o
  omega

private theorem endpoint_of_witness {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : TrappedWitness c h)
    (one : z.u=1) (nonzo : ¬IsZOCovered c h) : fitBdryEndpointPays w h := by
  have d := fitBdry_open_multi_compare_witness w z top.hk0
  rw [one,show z.v=h by linarith only [one,z.huv],countGe_one_eq_length w.ha'] at d
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have raw := (fitBdry_open_multi_anchor_bound w hs nonzo d).1
  unfold fitBdryEndpointPays
  omega

private theorem either_endpoint {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hh : h∈Icc 2 c.D) (no : ¬HasTauBound c h) : fitBdryEndpointPays w h ∨ fitBdryEndpointPays v h := by
  have hz : ¬IsZOCovered c h := fun eq => no eq.toHasTauBound
  have ht : h∈c.T := by_contra fun out => no (untrapped_hasTauBound c hh out)
  let z := c.witness_of_mem_T ht
  by_cases one : z.u=1
  · exact .inl (endpoint_of_witness top w o z one hz)
  have y : z.v=1 := by
    by_contra bad
    have u2 := lt_of_le_of_ne z.hu1 (Ne.symm one)
    have v2 := lt_of_le_of_ne z.hv1 (Ne.symm bad)
    exact no ⟨z.u-1,z.v-1,by have := z.huv; omega,noTrig_layerW_le_add_tauAB c ht z u2 v2⟩
  obtain ⟨s,hs,_,hn⟩ := trappedWitness_swap_blue z y hz
  exact .inr (endpoint_of_witness top.swap v p s hs hn)

theorem fitBdry_uncovered_endpoint {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hh : h∈Icc 2 c.D) (no : ¬HasTauBound c h) :
    layerW c.F h≤c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) ∨
    layerW c.swap.F h≤c.swap.Δ+(countGe v.b' h-(v.w_star+1-v.a'.length)) :=
  either_endpoint top w v o p hh no

/-- Each orientation reserves the matching deficit of layer one before paying its other rows. -/
theorem fitBdry_double_split_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, fitBdrySplitSlack c h)+1)) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let Z := I.filter (fun h => ¬HasTauBound c h)
  have charged := combined_endpoint_sum w v o p Z (fun h hh => by
    obtain ⟨hi,hn⟩ := mem_filter.mp hh
    exact ⟨(mem_Icc.mp hi).1,fun zo => hn zo.toHasTauBound,either_endpoint top w v o p hi hn⟩)
  let cost := fun h => if h ∈ Z then fitBdryEndpointDebit c h else 0
  let gain := fitBdrySplitSlack c
  have point (h : ℕ) (hh : h ∈ I) :
      ∃ a b, a+b=h-1 ∧ layerW c.F h+gain h ≤ c.Δ+tauAB c.H a b+cost h := by
    by_cases empty : gain h=0
    swap
    · obtain ⟨a,b,eq,paid⟩ := fitBdry_positive_split_slack empty
      exact ⟨a,b,eq,paid.trans (Nat.le_add_right ..)⟩
    rw [empty,Nat.add_zero]
    by_cases hn : HasTauBound c h
    · obtain ⟨a,b,sum,le⟩ := hn
      exact ⟨a,b,sum,le.trans (Nat.le_add_right ..)⟩
    · have hz : h∈Z := mem_filter.mpr ⟨hh,hn⟩
      exact ⟨0,h-1,Nat.zero_add _,by simp only [cost,if_pos hz,fitBdryEndpointDebit]; omega⟩
  have total := filtered_debit_sum c I Z (filter_subset ..)
  change (∑ h ∈ I, cost h) = _ at total
  have firstW := first_matching top w o
  have firstV := first_matching top.swap v p
  rw [swap_layerW_F] at firstV
  change layerW c.F 1 ≤ c.Δ+matchingNum c.H+(v.w_star+1-v.a'.length) at firstV
  have pay : layerW c.F 1 + (∑ h∈I, cost h) ≤ c.Δ+matchingNum c.H+c.Bonus+∑ h∈I,gain h := by
    change max w.w_star (2*w.b_star-2)+max v.w_star (2*v.b_star-2) ≤ 2*(c.Bonus+(∑ h∈I,gain h)+1) at budget
    linarith only [charged,total,firstW,firstV,budget]
  exact fitBdry_matching_peel_with_debits c gain cost point pay

theorem fitBdry_double_matching_hitting_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ+tauAB c.H 0 (h-1)-layerW c.F h))+1)) : c.Goal := by
  apply fitBdry_double_split_budget top w v o p
  have le := sum_le_sum (s:=Icc 2 c.D)
    (fun h _ => fitBdry_split_slack (c:=c) (h:=h) (Nat.zero_add (h-1)))
  linarith only [budget,le]

/-- Each orientation reserves the matching deficit of layer one before paying its other rows. -/
theorem fitBdry_double_matching_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ-layerW c.F h))+1)) : c.Goal := by
  apply fitBdry_double_matching_hitting_budget top w v o p
  have term h : c.Δ-layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)-layerW c.F h :=
    Nat.sub_le_sub_right (Nat.le_add_right ..) _
  have total := sum_le_sum (s := Icc 2 c.D) (fun h _ => term h)
  linarith only [total,budget]

/-- If the two original counts at height two fit under the baseline, the extracted family pays
the entire first layer and releases one additional unit per orientation. -/
theorem fitBdry_double_mixed_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (raw : countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1)
    (budget : max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2) ≤
      2*(c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ-layerW c.F h))+2)) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let Z := I.filter (fun h => ¬IsZOCovered c h)
  have charged := combined_endpoint_sum w v o p Z (fun h hh => by
    obtain ⟨hi,hn⟩ := mem_filter.mp hh
    refine ⟨(mem_Icc.mp hi).1,hn,?_⟩
    by_cases pay : fitBdryEndpointPays w h
    · exact Or.inl pay
    right
    have shrt {t : CaseIICtx} {J : ℕ} (x : TrappedWitness t J) (ox : FitBdryOneFitOverflow x) :
        x.a'.length ≤ x.w_star := by
      linarith only [ox.hfitA,x.hK_card,Nat.zero_le (excessSum x.a')]
    have h1 := (by decide : 1≤2).trans (mem_Icc.mp hi).1
    have leftLt := fitBdry_match_violation_low_counts top.hk0 w (shrt w o) h1 (.inr raw)
      (lt_of_not_ge pay)
    by_contra bad
    have cap : countGe c.swap.n 2+countGe c.swap.m 2 ≤ c.swap.d+c.swap.Δ+1 :=
      (Nat.add_comm ..).le.trans raw
    have rightLt := fitBdry_match_violation_low_counts top.swap.hk0 v (shrt v p) h1 (.inr cap)
      (lt_of_not_ge bad)
    exact Nat.lt_asymm leftLt rightLt)
  let cost := fun h => if h ∈ Z then fitBdryEndpointDebit c h else 0
  apply fitBdry_open_zero_debits cost
  · intro h hi hn
    have hz : h∈Z := mem_filter.mpr ⟨hi,hn⟩
    simp only [cost,if_pos hz,fitBdryEndpointDebit]
    omega
  · have total := filtered_debit_sum c I Z (filter_subset ..)
    change (∑ h ∈ I, cost h) ≤ _
    rw [show (∑ h ∈ I, cost h) = _ from total]
    have short {t : CaseIICtx} {J : ℕ} (x : TrappedWitness t J) (ox : FitBdryOneFitOverflow x) :
        1 ≤ x.w_star+1-x.a'.length := by
      have len : x.a'.length ≤ x.w_star := by linarith only [ox.hfitA,x.hK_card,Nat.zero_le (excessSum x.a')]
      omega
    linarith only [charged,budget,short w o,short v p]

/-- With one component the original two-star counts always fit under the baseline. -/
theorem fitBdry_double_single_budget {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (budget : w.w_star ≤ c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ-layerW c.F h))+2) : c.Goal := by
  apply fitBdry_double_mixed_budget top w v o p (fitBdry_match_opposite_original top w v o p single)
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  simp only [fitBdry_single_boundary_zero top w single,fitBdry_single_boundary_zero top.swap v single,
    Nat.mul_zero,Nat.zero_sub,Nat.max_zero,same]
  linarith only [budget]

/-- Adding the anchor makes the set nonempty even when every high row has a degree-split bound. -/
private theorem endpoint_sum_three {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (j3 : 3≤j) (P : Finset ℕ)
    (spec : ∀ h ∈ P, 3 ≤ h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h) :
    2*(∑ h ∈ P, fitBdryEndpointDebit c h)+2*(w.w_star+1-w.a'.length)+2 ≤ w.w_star := by
  let Q := insert j P
  have allQ (h) (hh : h ∈ Q) : 3 ≤ h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h := by
    rcases mem_insert.mp hh with rfl|hp
    · exact ⟨j3,o.hnotZO,endpoint_of_witness top w o w o.hu1 o.hnotZO⟩
    · exact spec h hp
  have nonempty : Q.Nonempty := ⟨j,mem_insert_self ..⟩
  let r := Q.min' nonempty
  obtain ⟨r3,nz,ep⟩ := allQ r (Q.min'_mem nonempty)
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have pure := (fitBdry_endpoint_spec w o ((by decide : 2≤3).trans r3) nz ep).1
  have packed := fitBdry_open_budget_pack_three top w hs r3 nz pure
  have degrees := fitBdry_open_tail_degrees ((by decide : 1≤3).trans r3) Q (fun h hh => Q.min'_le h hh) w.b'
  have compare := (fitBdry_open_multi_anchor_bound w hs nz pure).1
  have gt : c.Δ < layerW c.F r := lt_of_not_ge (fun le =>
    nz ⟨0,r-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have firstCount : (w.w_star+1-w.a'.length)+1 ≤ countGe w.b' r := by linarith only [gt,compare]
  have reserve := Nat.mul_le_mul (by omega : 2≤r-1) firstCount
  have total := sum_le_sum (s := Q) (fun h hh =>
    (fitBdry_endpoint_spec w o ((by decide : 2≤3).trans (allQ h hh).1) (allQ h hh).2.1 (allQ h hh).2.2).2)
  rw [← Finset.mul_sum] at total
  have sub : P ⊆ Q := subset_insert ..
  have smaller := sum_le_sum_of_subset_of_nonneg (f := fitBdryEndpointDebit c) sub (fun _ _ _ => Nat.zero_le _)
  linarith only [degrees,packed,total,reserve,smaller]

/-- The second row contributes its full pure-split surplus. The first remaining unpaid row
starts at height three or higher, reserving two copies of the matching deficit. -/
theorem fitBdry_blue_split_budget_or {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ z : TrappedWitness c h, z.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (budget : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1) ∨ (c.D+w.b_star≤7 ∧ min (countGe w.b' j) (2*(w.w_star+1-w.a'.length)-excessSum w.a')≤c.Bonus+
      (c.Δ+tauAB c.H 0 1-layerW c.F 2)+(∑ h∈Icc 3 c.D,fitBdrySplitSlack c h))) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let J := Icc 3 c.D
  let Z := I.filter (fun h => ¬HasTauBound c h)
  let cost := fun h => if h ∈ Z then fitBdryEndpointDebit c h else 0
  let credit := c.Δ+tauAB c.H 0 1-layerW c.F 2
  let gain := fun h => if h=2 then credit else fitBdrySplitSlack c h
  have zo2 := fitBdry_y2_gt_q2_ZO2 top w hno trigger
  have bound2 := fitBdry_open_multi_two_bound zo2
  have j3 : 3 ≤ j := by
    have j2 := w.hh_bounds.1
    exact lt_of_le_of_ne j2 (fun eq => o.hnotZO (eq ▸ zo2))
  have endpoint (h) (hh : h∈Z) : 3≤h ∧ ¬IsZOCovered c h ∧ fitBdryEndpointPays w h := by
    obtain ⟨hi,no⟩ := mem_filter.mp hh
    have h2 := (mem_Icc.mp hi).1
    have nz := fun zo : IsZOCovered c h => no zo.toHasTauBound
    have pure := Classical.byContradiction (fun bad => no (fitBdry_open_multi_mixed_tau w top.hk0 hno hi nz bad))
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
    have raw := (fitBdry_open_multi_anchor_bound w hs nz pure).1
    refine ⟨lt_of_le_of_ne h2 (fun eq => nz (eq ▸ zo2)),nz,?_⟩
    unfold fitBdryEndpointPays
    omega
  apply fitBdry_matching_peel_with_debits c gain cost
  · intro h hh
    by_cases eq : h=2
    · subst h
      refine ⟨0,1,rfl,?_⟩
      simp only [gain,if_pos rfl,credit,Nat.add_sub_of_le bound2]
      exact Nat.le_add_right ..
    have g : gain h=fitBdrySplitSlack c h := if_neg eq
    rw [g]
    by_cases empty : fitBdrySplitSlack c h=0
    swap
    · obtain ⟨a,b,ab,paid⟩ := fitBdry_positive_split_slack empty
      exact ⟨a,b,ab,paid.trans (Nat.le_add_right ..)⟩
    rw [empty,Nat.add_zero]
    by_cases hn : HasTauBound c h
    · obtain ⟨a,b,sum,up⟩ := hn
      exact ⟨a,b,sum,up.trans (Nat.le_add_right ..)⟩
    · have hz : h∈Z := mem_filter.mpr ⟨hh,hn⟩
      exact ⟨0,h-1,Nat.zero_add _,by simp only [cost,if_pos hz,fitBdryEndpointDebit]; omega⟩
  · have total := filtered_debit_sum c I Z (filter_subset ..)
    change (∑ h ∈ I, cost h) = _ at total
    have eq : I = insert 2 J := by
      ext h; simp only [I,J,mem_insert,mem_Icc]; have := c.hD5; omega
    have g : (∑ h ∈ I,gain h) = credit+∑ h ∈ J,fitBdrySplitSlack c h := by
      rw [eq,sum_insert (by simp [J])]
      simp only [gain,if_pos rfl,Nat.add_left_cancel_iff]
      apply sum_congr rfl
      intro h hh
      exact if_neg (by have := (mem_Icc.mp hh).1; omega)
    have first := first_matching top w o
    change layerW c.F 1+(∑ h ∈ I,cost h) ≤ c.Δ+matchingNum c.H+c.Bonus+∑ h ∈ I,gain h
    rcases budget with budget | ⟨low,budget⟩
    · have charged := endpoint_sum_three top w o j3 Z endpoint
      change w.w_star ≤ 2*(c.Bonus+credit+(∑ h ∈ J,fitBdrySplitSlack c h)+1) at budget
      linarith only [total,g,first,budget,charged]
    · have cap := fitBdry_open_anchor_cutoff w top o
      have anchor := endpoint_of_witness top w o w o.hu1 o.hnotZO
      have fit := o.hfitA
      have hs : w.a'.length≤w.w_star := by linarith only [fit,w.hK_card,Nat.zero_le (excessSum w.a')]
      have sub : Z⊆{j} := by
        intro h hh
        obtain ⟨hh3,hn,hp⟩ := endpoint h hh
        have h2 : 2≤h := by omega
        have pure := (fitBdry_endpoint_spec w o h2 hn hp).1
        have hc := fitBdry_open_pure_cutoff w hs h2 hn pure
        exact mem_singleton.mpr (by omega)
      have le := sum_le_sum_of_subset_of_nonneg (f:=fitBdryEndpointDebit c) sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_singleton] at le
      have pure := (fitBdry_endpoint_spec w o (by omega) o.hnotZO anchor).1
      have above : c.Δ < layerW c.F j := by
        by_contra! sm
        exact o.hnotZO ⟨0,j-1,Nat.zero_add _,.inl rfl,sm.trans (Nat.le_add_right ..)⟩
      have pos := isValidSeq_length_pos w.ha'
      change (∑ h∈Z,fitBdryEndpointDebit c h) ≤ layerW c.F j-(c.Δ+tauAB c.H 0 (j-1)) at le
      have y := fitBdry_U_bound w o.hfitA (show 2≤j by omega)
      change countGe w.b' j≤2*(w.w_star+1-w.a'.length)-excessSum w.a'+tauAB c.H 0 (j-1) at y
      have ex := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
      change min (countGe w.b' j) (2*(w.w_star+1-w.a'.length)-excessSum w.a') ≤ c.Bonus+credit+(∑ h∈J,fitBdrySplitSlack c h) at budget
      omega

theorem fitBdry_blue_split_budget {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ z : TrappedWitness c h, z.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (budget : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)) : c.Goal :=
  fitBdry_blue_split_budget_or top w o hno trigger (.inl budget)

theorem fitBdry_blue_matching_budget {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ z : TrappedWitness c h, z.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (budget : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, (c.Δ-layerW c.F h))+1)) : c.Goal := by
  apply fitBdry_blue_split_budget top w o hno trigger
  have le := sum_le_sum (s:=Icc 3 c.D) (fun h _ =>
    (Nat.sub_le_sub_right (Nat.le_add_right c.Δ (tauAB c.H 0 (h-1))) _).trans
      (fitBdry_split_slack (c:=c) (h:=h) (Nat.zero_add (h-1))))
  linarith only [budget,le]

end Erdos561
