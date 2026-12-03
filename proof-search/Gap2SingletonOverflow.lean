module

import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingObstruction
import Erdos561.Gap2.CaseII.Gap2CaseIIPeelCore
import Erdos561.Gap2.Core.Gap2SymmGrid
import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingExtremeTail
import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBlueRestrictions
import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointPay
import all Erdos561.Gap2.CaseII.FitBdry
import Batteries.Tactic.OpenPrivate

open Erdos561 Finset SimpleGraph
open scoped Classical

namespace GapClosure

/-- A star of size n contributes at most two charges per pair of excess edges
to the blue layer area starting at height three. -/
theorem parity_area {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (source : (A,B) ∈ c.F) {d : ℕ} (bound : ∀ b ∈ B, b ≤ d) :
    2 + (∑ h ∈ Icc 3 d, countGe B h) ≤ A.length := by
  have e : (∑ h ∈ Icc 3 d, countGe B h) = ∑ i : Fin B.length, (B[i]-2) := by
    rw [← excessAbove_eq_sum_countGe B 2 d bound]
    unfold excessAbove
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [e]
  apply le_trans _ (fitBdry_source_parity_charge top source)
  apply Nat.add_le_add_left
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  omega

/-- A final-layer saving pays every high blue count at once. Prefix widths and
any part of the later widths already present in the smaller shifted family can
use the ordinary extraction. This works for arbitrary sources. -/
theorem parity_tail_extraction {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (source : (A,B) ∈ c.F) (bound : ∀ b ∈ B, b ≤ c.D)
    (short : A.length ≤ c.Δ)
    (early : ∀ h ∈ Icc 1 3, layerW c.F h ≤ c.Δ + layerW c.F' h)
    (high : ∀ h ∈ Icc 4 (c.D-1),
      layerW c.F h ≤ c.Δ + layerW c.F' h + countGe B h)
    (last : layerW c.F c.D ≤ countGe B 3) : c.Goal := by
  classical
  let I := Icc 1 (c.D-1)
  let J := Icc 4 (c.D-1)
  let charge (h : ℕ) := if h∈J then countGe B h else 0
  have d5 := c.hD5
  have widths := sum_le_sum (s := I) (f := layerW c.F)
    (g := fun h => c.Δ + layerW c.F' h + charge h) (fun h hh => by
      by_cases hj : h∈J
      · simpa [charge,hj] using high h hj
      · have hi := mem_Icc.mp hh
        have h3 : h≤3 := by simp only [J,mem_Icc] at hj; omega
        simpa [charge,hj] using early h (mem_Icc.mpr ⟨hi.1,h3⟩))
  have charges : (∑ h ∈ I, charge h) = ∑ h ∈ J, countGe B h := by
    change (∑ h ∈ I, if h ∈ J then _ else _) = _
    rw [← Finset.sum_filter]
    congr 1
    ext h
    simp only [I,J,mem_filter,mem_Icc]
    omega
  have area := parity_area top source bound
  have subset : J ⊆ Icc 4 c.D := by
    intro h hh
    obtain ⟨h5,up⟩ := mem_Icc.mp hh
    exact mem_Icc.mpr ⟨h5,up.trans (Nat.sub_le ..)⟩
  have area_tail := sum_le_sum_of_subset_of_nonneg (f := countGe B) subset
    (fun _ _ _ => Nat.zero_le _)
  rw [← insert_Icc_add_one_left_eq_Icc (show 3 ≤ c.D by omega),sum_insert (by simp)] at area
  change 2+(countGe B 3+∑ h ∈ Icc 4 c.D, countGe B h) ≤ A.length at area
  have widths' : (∑ h ∈ I, layerW c.F h) ≤
      (c.D-1)*c.Δ + (∑ h ∈ I, layerW c.F' h) + ∑ h ∈ J, countGe B h := by
    rw [sum_add_distrib,sum_add_distrib,charges,sum_const] at widths
    simpa [I,Nat.card_Icc,nsmul_eq_mul] using widths
  have residual := sum_layerW_Icc_le_targetLFam
    (show IsValidFam c.F' from isValidFam_shiftFam c.hn c.hm _ _ _) (c.D-1)
  have last_step := sum_Icc_succ_top (f := layerW c.F) (a := 1) (b := c.D-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤c.D)] at last_step
  have prod : (c.D-1)*c.Δ+c.Δ = c.D*c.Δ := by
    rw [← Nat.succ_mul, show (c.D-1).succ=c.D by omega]
  have full := c.hIH le_rfl c.hn c.hm c.hS' c.hH_arr c.hF'_lt
  change targetLFam c.F' ≤ c.H.edgeSet.ncard at full
  have total := c.he_tot
  change c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard at total
  change (∑ h ∈ Icc 1 c.D, layerW c.F h) + c.need ≤ _
  rw [last_step]
  change (∑ h ∈ I, layerW c.F h) + layerW c.F c.D + c.need ≤ _
  change (∑ h ∈ I, layerW c.F' h) ≤ targetLFam c.F' at residual
  linarith only [widths',charges,area,area_tail,last,short,prod,residual,full,total,c.hneed,
    Nat.zero_le c.Ks.length]

theorem singleton_retained_blue {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (onlyPair : c.F = {(A,B)}) (retained : (A,B.drop c.Δ) ∈ c.F')
    (bound : ∀ b ∈ B, b ≤ c.D) (short : A.length ≤ c.Δ)
    (heavy : c.Δ < countGe B 2) (many : A.length+countGe B 2 ≤ B.length)
    (three : 1 ≤ countGe A 3) (mix : countGe A 2+countGe B 3 ≤ c.Δ+1)
    (last : layerW c.F c.D ≤ countGe B 3) : c.Goal := by
  have source : (A,B) ∈ c.F := onlyPair ▸ mem_singleton_self _
  have va : IsValidSeq A := (c.hF_val _ source).1
  have vb : IsValidSeq B := (c.hF_val _ source).2
  have pay {u v h : ℕ} (height : u+v=h+1) (hpos : 1≤h) (ca : 1≤countGe A u)
      (cb : c.Δ<countGe B v) :
      countGe A u+countGe B v-1 ≤ c.Δ+layerW c.F' h := by
    have x := ns_countGe_drop_antitone vb.2.2 c.Δ v
    have dy : 1 ≤ countGe (B.drop c.Δ) v := by omega
    have vb' : IsValidSeq (B.drop c.Δ) := (c.hF'_val _ retained).2
    have low := layerW_singleton_ge_of_countGe va vb' ca dy
    rw [show u+v-1=h by omega] at low
    have upper : layerW {(A,B.drop c.Δ)} h ≤ layerW c.F' h := by
      rw [layerW_eq_sup_singleton c.hF'_val h hpos]
      exact le_sup (f := fun p => layerW {p} h) retained
    omega
  apply parity_tail_extraction top source bound short _ _ last
  · intro h hh
    obtain ⟨hpos,h3⟩ := mem_Icc.mp hh
    have hv1 : c.Δ<countGe B 1 := heavy.trans_le (countGe_antitone_nat B (by decide))
    have ca := three.trans (countGe_antitone_nat A h3)
    have best := pay (u:=h) (v:=1) rfl hpos ca hv1
    rw [countGe_one_eq_length vb] at best
    by_contra! positive
    have nz : 1 ≤ layerW {(A,B)} h := by rw [← onlyPair]; omega
    obtain ⟨u,v,u1,v1,uv,x,y,w⟩ := layerW_singleton_achieved va vb hpos nz
    change layerW {(A,B)} h = countGe A u + countGe B v - 1 at w
    change 1 ≤ countGe A u at x
    rw [← onlyPair] at w
    by_cases one : v=1
    · subst v
      rw [show u=h by omega,countGe_one_eq_length vb] at w
      omega
    · have b := countGe_antitone_nat B (show 2≤v by omega)
      have a : countGe A u ≤ A.length := List.length_filter_le ..
      omega
  · intro h hh
    have hpos : 1≤h := by have := (mem_Icc.mp hh).1; omega
    by_contra! positive
    have nz : 1 ≤ layerW {(A,B)} h := by rw [← onlyPair]; omega
    obtain ⟨u,v,u1,v1,uv,x,y,w⟩ := layerW_singleton_achieved va vb hpos nz
    change layerW {(A,B)} h = countGe A u + countGe B v - 1 at w
    change 1 ≤ countGe A u at x
    rw [← onlyPair] at w
    by_cases v2 : v≤2
    · have k := pay uv hpos x (heavy.trans_le (countGe_antitone_nat B v2))
      omega
    by_cases u2 : 2 ≤ u
    · have a := countGe_antitone_nat A u2
      have b := countGe_antitone_nat B (show 3≤v by omega)
      omega
    · rw [show u=1 by omega,show v=h by omega,countGe_one_eq_length va] at w
      omega

#print axioms singleton_retained_blue

/-- For a singleton whose two head sizes sum to D+2, only the two neighbors
of the largest-degree pair can attain layer D. -/
theorem singleton_last_layer {c : CaseIICtx} {A B : List ℕ} (onlyPair : c.F={(A,B)})
    (va : IsValidSeq A) (vb : IsValidSeq B)
    (sumHeads : A[0]'(isValidSeq_length_pos va)+B[0]'(isValidSeq_length_pos vb)=c.D+2)
    (atop : 3≤A[0]'(isValidSeq_length_pos va)) (btop : 4≤B[0]'(isValidSeq_length_pos vb))
    (mix : countGe A 2 ≤ countGe B 3) (thin : layerW c.F (c.D+1) ≤ 1) :
    layerW c.F c.D ≤ countGe B 3 := by
  let p := A[0]'(isValidSeq_length_pos va)
  let q := B[0]'(isValidSeq_length_pos vb)
  have a0 (u) : u≤p ↔ 0<countGe A u := getElem_ge_iff_lt_countGe va.2.2 (isValidSeq_length_pos va) u
  have b0 (v) : v≤q ↔ 0<countGe B v := getElem_ge_iff_lt_countGe vb.2.2 (isValidSeq_length_pos vb) v
  change 3≤p at atop
  change 4≤q at btop
  change p+q=c.D+2 at sumHeads
  have ap := (a0 p).mp le_rfl
  have bq := (b0 q).mp le_rfl
  have top := layerW_singleton_ge_of_countGe va vb ap bq
  rw [show p+q-1=c.D+1 by omega, ← onlyPair] at top
  by_contra! pos
  have one : 1≤layerW {(A,B)} c.D := by rw [← onlyPair]; omega
  obtain ⟨u,v,_,_,eq,x,y,width⟩ := layerW_singleton_achieved va vb (by have := c.hD5; omega) one
  have ue := (a0 u).mpr x
  have ve := (b0 v).mpr y
  rw [← onlyPair] at width
  by_cases hp : u=p
  · rw [hp] at width
    have le := countGe_antitone_nat B (show 3≤v by omega)
    omega
  · rw [show v=q by omega] at width
    have le := countGe_antitone_nat A (show 2≤u by omega)
    omega

#print axioms singleton_last_layer

/-- The blue-overflow case closes by parity area for a singleton source family
when the one extracted component has a fitting target with a three-star. -/
theorem blue_single_source_three {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (one : c.F={(w.a,w.b)}) (large : w.w_star+2≤countGe w.b' 2) (j3 : 3≤j)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (three : 1≤countGe w.a 3) : c.Goal := by
  obtain ⟨r,b⟩ := fitBdry_single_rest_zero w single
  have a : w.a'=w.a := by change w.a.drop w.W₁=_; rw [r,List.drop_zero]
  have tail : w.b'=w.b.drop c.X.card := by change w.b.drop (w.W₂+c.X.card)=_; rw [b,Nat.zero_add]
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  rw [r,b,Nat.zero_add,Nat.add_zero] at mass
  have bs := fitBdry_single_boundary_zero top w single
  have fit := o.hfitA
  rw [a,w.hK_card] at fit
  have short : w.a.length ≤ w.w_star := by linarith only [fit,Nat.zero_le (excessSum w.a)]
  have drop2 : countGe w.b' 2=countGe w.b 2-c.X.card := by rw [tail,ns_countGe_drop_antitone w.hb.2.2]
  have blue : c.Δ<countGe w.b 2 := by omega
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  have rmem : i∈c.S' := by simpa [r] using fitBdry_shift_mem_S' w hi
  have nonempty : w.b.drop c.Δ ≠ [] := by
    intro nil
    have e := congrArg List.length nil
    have limit : countGe w.b 2 ≤ w.b.length := List.length_filter_le ..
    simp only [List.length_drop,List.length_nil] at e
    omega
  have retained : (w.a,w.b.drop c.Δ)∈c.F' := by
    apply mem_shiftFam_iff.mpr
    refine ⟨⟨w.ha.1,nonempty⟩,i,rmem,0,by omega,?_,?_⟩
    · rw [dropSeqIter_zero (fun t ht => c.hn.2.1 t (List.mem_of_mem_drop ht)),aa]
    · rw [top.hk0,Nat.zero_sub,dropSeqIter_zero (fun t ht => c.hm.2.1 t (List.mem_of_mem_drop ht)),bb,List.drop_drop]
      change c.m.drop (c.d-i+c.Δ) = c.m.drop (c.d+c.Δ-i)
      have := c.hS i hi
      congr 1
      omega
  have ones := fitBdry_match_counts_many_ones top w o j3 (by omega) packing
    (show w.W₁≤(j-1)*(w.W₂+c.X.card)+4 by rw [r]; omega)
  have blen : w.b'.length=w.b.length-c.X.card := by rw [tail,List.length_drop]
  have l2 : countGe w.b 2 ≤ w.b.length := List.length_filter_le ..
  have many : w.a.length+countGe w.b 2 ≤ w.b.length := by omega
  have y3 := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at y3
  have b3j := countGe_antitone_nat w.b j3
  have bj : countGe w.b' j≤countGe w.b j := by rw [tail,ns_countGe_drop_antitone w.hb.2.2]; exact Nat.sub_le ..
  rw [a] at packing
  have mixed : countGe w.a 2+countGe w.b 3 ≤ c.Δ+1 := by omega
  obtain ⟨A,B,m,_,_,eq,_⟩ := top.hex_top
  rw [one,mem_singleton] at m
  obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp m
  let p := w.a[0]'(isValidSeq_length_pos w.ha)
  let q := w.b[0]'(isValidSeq_length_pos w.hb)
  change p+q=c.D+2 at eq
  have a0 (u) : u≤p ↔ 0<countGe w.a u := getElem_ge_iff_lt_countGe w.ha.2.2 (isValidSeq_length_pos w.ha) u
  have zero := fitBdry_extreme_source_separation top w o single j3 large w.hmem (by omega)
  have pj : p<j := lt_of_not_ge (fun h => by have := (a0 j).mp h; omega)
  have cutoff := fitBdry_open_anchor_cutoff w top o
  have q4 : 4≤q := by omega
  have bound (t) (ht : t∈w.b) : t≤c.D := by
    have nz : 0<countGe w.b t := by
      unfold countGe
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨ht,by simp⟩))
    have tq : t≤q := (getElem_ge_iff_lt_countGe w.hb.2.2 (isValidSeq_length_pos w.hb) t).mpr nz
    have p3 := (a0 3).mpr three
    omega
  have thin : layerW c.F (c.D+1)≤1 := by
    obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
    have kw : w.K_star=K := by have hk := w.hK; simpa [hK] using hk
    change bdryDef c.G c.D w.K_star=0 at bs
    rw [kw] at bs
    simpa [hK,bs,CaseIICtx.F] using c.hWD1
  exact singleton_retained_blue top one retained bound (by omega) blue many three mixed
    (singleton_last_layer one w.ha w.hb eq ((a0 3).mpr three) q4 (by omega) thin)

#print axioms blue_single_source_three

/-- Both possible red head sizes are covered at a singleton source family. -/
theorem blue_single_source {c : CaseIICtx} (top : CaseIITopData c) {j s : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (one : c.F={(w.a,w.b)}) (large : w.w_star+2≤countGe w.b' 2) (j3 : 3≤j)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (slice : FitBdryViolatingSlice w s)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1) : c.Goal := by
  by_cases three : 1≤countGe w.a 3
  · exact blue_single_source_three top w o single one large j3 packing three
  obtain ⟨r,b⟩ := fitBdry_single_rest_zero w single
  have a : w.a'=w.a := by change w.a.drop w.W₁=_; rw [r,List.drop_zero]
  have tail : w.b'=w.b.drop c.X.card := by change w.b.drop (w.W₂+c.X.card)=_; rw [b,Nat.zero_add]
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  rw [r,b,Nat.zero_add,Nat.add_zero] at mass
  have fit := o.hfitA
  rw [a,w.hK_card] at fit
  have short : w.a.length ≤ w.w_star := by linarith only [fit,Nat.zero_le (excessSum w.a)]
  have sshort : w.a'.length ≤ w.w_star := a ▸ short
  have bs := fitBdry_single_boundary_zero top w single
  have hit : gap2Q w.w_star w.b_star 2<countGe w.b' 2 := by unfold gap2Q; rw [bs]; omega
  have no2 := fitBdry_y2_gt_q2_ZO2 top w hno hit
  have y3 := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at y3
  have b3j := countGe_antitone_nat w.b j3
  have bj : countGe w.b' j≤countGe w.b j := by rw [tail,ns_countGe_drop_antitone w.hb.2.2]; exact Nat.sub_le ..
  rw [a] at packing
  have mixed : countGe w.a 2+countGe w.b 3 ≤ c.Δ+1 := by omega
  have post (h) (hh : h∈Icc 4 c.D) (nz : ¬IsZOCovered c h) :
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    have h4 := (mem_Icc.mp hh).1
    have pos : c.Δ < layerW c.F h := by
      by_contra! lo
      exact nz ⟨0,h-1,Nat.zero_add _,Or.inl rfl,lo.trans (Nat.le_add_right ..)⟩
    have ne : 1≤layerW {(w.a,w.b)} h := by rw [← one]; omega
    obtain ⟨u,v,u1,_,eq,x,_,width⟩ := layerW_singleton_achieved w.ha w.hb (by omega) ne
    rw [← one] at width
    by_cases u_one : u=1
    · rw [u_one,show v=h by omega,countGe_one_eq_length w.ha] at width
      rw [a,tail,ns_countGe_drop_antitone w.hb.2.2]
      have := isValidSeq_length_pos w.ha
      omega
    · have u2 : u=2 := by
        by_contra hn
        have le := countGe_antitone_nat w.a (show 3≤u by omega)
        omega
      have le := countGe_antitone_nat w.b (show 3≤v by omega)
      rw [u2] at width
      omega
  have at3 : s=3 := by
    have h := mem_Icc.mp slice.hh
    by_contra other
    by_cases h2 : s=2
    · exact slice.hnotZO (h2 ▸ no2)
    · have wide := post s (mem_Icc.mpr ⟨by omega,h.2⟩) slice.hnotZO
      have gt := slice.hgt
      omega
  subst s
  obtain ⟨U,V,hu,hv,eq,cmp⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno slice.hh slice.hnotZO
  have u_two : U=2 := by
    by_contra other
    rw [show U=1 by omega,show V=3 by omega,countGe_one_eq_length w.ha'] at cmp
    have gt := slice.hgt
    omega
  rw [u_two,show V=2 by omega] at cmp
  obtain ⟨A,B,m,red,_,_,_⟩ := top.hex_top
  rw [one,mem_singleton] at m
  obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp m
  have two := (getElem_ge_iff_lt_countGe w.ha.2.2 (isValidSeq_length_pos w.ha) 2).mp red
  exact fitBdry_open_joint_close top w o hit (a ▸ two) (fitBdry_open_multi_two_bound no2) cmp post

#print axioms blue_single_source

/-- In the opposite-color case the same source would force the fitting red
list to be both at most and strictly more than half the component size. -/
theorem double_single_source {c : CaseIICtx} {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (single : c.Ks.length=1) (one : c.F={(w.a,w.b)}) : False := by
  have m := v.hmem
  have sw : c.swap.F=c.F.image Prod.swap := shiftFam_swap c.hS
  rw [sw,one,image_singleton,mem_singleton] at m
  have vb : v.b=w.a := congrArg Prod.snd m
  have a : w.a'=w.a := by
    change w.a.drop w.W₁=_
    rw [(fitBdry_single_rest_zero w single).1,List.drop_zero]
  have fit := o.hfitA
  rw [a,w.hK_card] at fit
  obtain ⟨K,cs⟩ := List.length_eq_one_iff.mp single
  have kw : w.K_star=K := by have hk := w.hK; simpa [cs] using hk
  have kv : v.K_star=K := by
    have h := v.hK
    change v.K_star ∈ c.Ks at h
    change (v.K_star : Finset (Fin c.N)) = K
    exact List.mem_singleton.mp (cs ▸ h)
  have same : v.w_star=w.w_star := by
    change v.K_star.card/2=w.K_star.card/2
    rw [kw,kv]
    rfl
  have overflow := p.ht_gt
  change v.w_star+1≤(v.b.drop (v.W₂+c.swap.X.card)).length at overflow
  rw [vb,List.length_drop,same] at overflow
  omega

#print axioms double_single_source

open private Erdos561.FitBdryRemaining from Erdos561.Gap2.CaseII.FitBdry

/-- For a singleton family and a single extracted component, opposite overflows
contradict the singleton-source bound. -/
theorem fit_remaining_singleton {c : CaseIICtx}
    (one : c.F.card=1) (single : c.Ks.length=1) (rest : FitBdryRemaining c) : c.Goal := by
  have eq {j} (w : TrappedWitness c j) : c.F={(w.a,w.b)} := by
    obtain ⟨p,eq⟩ := card_eq_one.mp one
    have wp := w.hmem
    rw [eq,mem_singleton] at wp
    exact eq.trans (congrArg singleton wp.symm)
  cases rest with
  | doubleOverflow w v o p =>
    exact (double_single_source w v o p single (eq _)).elim

#print axioms fit_remaining_singleton
end GapClosure
