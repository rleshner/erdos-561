module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLastThird

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- At a pure uncovered layer, two copies of its deficit still fit within
the blue count left after paying the hitting number. -/
private theorem pure_deficit {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h)
    (pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    2*(layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))+tauAB c.H 0 (h-1) ≤ countGe w.b' h := by
  have gt : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h :=
    lt_of_not_ge (fun small => hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,small⟩)
  have sl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have cap := fitBdry_U_bound w o.hfitA hh
  have pos := isValidSeq_length_pos w.ha'
  have H : 1 ≤ w.a'.length+countGe w.b' h := pos.trans (Nat.le_add_right ..)
  linarith only [cap,pure,Nat.sub_add_cancel H,Nat.sub_add_cancel gt.le,
    Nat.sub_add_cancel (Nat.le_succ_of_le sl),Nat.sub_le (2*(w.w_star+1-w.a'.length)) (excessSum w.a')]

/-- Charge the pure tail to the combined savings at the mixed and final layers. -/
private theorem close_pivot {c : CaseIICtx} {j M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hM : 3 ≤ M) (hMD : M+1 < c.D)
    (pre : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ + layerW c.F' h)
    (tail : ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h →
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1))
    (income : layerW c.F (M+1)+w.w_star/2 ≤ c.Δ+tauAB c.H (M-1) 1+(c.Δ-layerW c.F c.D))
    (bonus : (if M=3 then 1 else M/2+1) ≤ c.Bonus) : c.Goal := by
  classical
  let I := Icc (M+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let debit (h : ℕ) := layerW c.F h - (c.Δ+tauAB c.H 0 (h-1))
  have sub : T ⊆ I := filter_subset ..
  have notZO (h) (hh : h∈T) := (mem_filter.mp hh).2
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have blue : (∑ h ∈ T, countGe w.b' h) ≤ w.w_star := by
    by_cases ne : T.Nonempty
    · have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr
        ⟨(by omega : 4 ≤ M+2).trans (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
      exact (Nat.le_add_left ..).trans (fitBdry_open_budget_sum top w hs T sub4 ne notZO
        (fun h hh => tail h (sub hh) (notZO h hh)))
    · simp only [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.zero_le]
  have each (h) (hh : h∈T) : 2*debit h+tauAB c.H 0 (h-1) ≤ countGe w.b' h :=
    pure_deficit w o ((by omega : 2≤M+2).trans (mem_Icc.mp (sub hh)).1) (notZO h hh)
      (tail h (sub hh) (notZO h hh))
  have total := sum_le_sum each
  rw [sum_add_distrib,←Finset.mul_sum] at total
  let α := fun h => if hz : IsZOCovered c h then hz.choose else 0
  let β := fun h => if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  have spec (h) : α h+β h=h-1 ∧ (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) := by
    by_cases hz : IsZOCovered c h
    · simpa only [α,β,dif_pos hz] using ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [α,β,dif_neg hz,Nat.zero_add,true_or,and_self]
  have peel := degree_peel_sum_topTau_zero_alpha1 (D:=c.D) hM (show (M-1)+1=M by omega)
    (Or.inr rfl) c.hn c.hm c.hS' c.hH_arr c.hIH c.hF'_lt α β (fun h _ => spec h)
  change (∑ h ∈ Icc 1 M, layerW c.F' h) + tauAB c.H (M-1) 1 +
    (∑ h ∈ I, tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard+(if M=3 then 1 else M/2+1) at peel
  let saving (h : ℕ) := if h=c.D then c.Δ-layerW c.F h else 0
  have hi (h) (_ : h∈I) : layerW c.F h+saving h ≤ c.Δ+tauAB c.H (α h) (β h)+
      (if ¬IsZOCovered c h then debit h else 0) := by
    by_cases small : layerW c.F h ≤ c.Δ
    · unfold saving
      split_ifs <;> omega
    have noSaving : saving h=0 := by simp [saving,Nat.sub_eq_zero_of_le (le_of_not_ge small)]
    rw [noSaving,Nat.add_zero]
    by_cases hz : IsZOCovered c h
    · simpa only [α,β,dif_pos hz,if_neg (not_not_intro hz),Nat.add_zero] using hz.choose_spec.choose_spec.2.2
    · simp only [α,β,dif_neg hz,if_pos hz,debit]
      omega
  have tailSum := sum_le_sum hi
  have last : c.D ∈ I := mem_Icc.mpr ⟨hMD,le_rfl⟩
  have saved : (∑ h ∈ I, saving h) = c.Δ - layerW c.F c.D := by simp [saving,last]
  rw [sum_add_distrib,saved,sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul] at tailSum
  have size : I.card = c.D-(M+1) := by simp only [I,Nat.card_Icc];omega
  rw [size] at tailSum
  have low := sum_le_sum pre
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at low
  have small : 2*(∑ h ∈ T, debit h) ≤ w.w_star := (Nat.le_add_right ..).trans (total.trans blue)
  have pay : layerW c.F (M+1)+(∑ h ∈ T, debit h) ≤ c.Δ+tauAB c.H (M-1) 1+(c.Δ-layerW c.F c.D) := by
    omega
  have prod : M*c.Δ+c.Δ+(c.D-(M+1))*c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul,← Nat.add_mul, Nat.add_sub_of_le hMD.le]
  have eq := sum_Icc_split_M_M1 (layerW c.F) (by omega : 1≤M) hMD.le
  have edges : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have eb : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le ((Nat.le_add_right ..).trans c.hneed)
  change (∑ h ∈ Icc 1 c.D, layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  change (∑ h ∈ I, layerW c.F h) + (c.Δ-layerW c.F c.D) ≤ _ + ∑ h ∈ T, debit h at tailSum
  change _ = _ + _ + ∑ h ∈ I, layerW c.F h at eq
  linarith only [eq,low,tailSum,pay,peel,edges,bonus,eb,prod]

/-- With one extracted component, the unique mixed violation and the pure
tail are covered by the savings at the last layer. -/
theorem fitBdry_extreme_single_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (area : j*countGe w.b' j≤w.w_star)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w r) : c.Goal := by
  have bounds := fitBdry_extreme_slice_before top w o single hj big hno z
  have tail {h : ℕ} := fitBdry_extreme_unique_mixed top w o single hj big packing hno z (h := h)
  by_cases three : r=3
  · subst r
    apply fitBdry_extreme_single_pure_tail top w o single hj big hno z
    intro h hh hn
    have lo := (mem_Icc.mp hh).1
    exact tail (mem_Icc.mpr ⟨(by decide : 2≤4).trans lo,(mem_Icc.mp hh).2⟩) hn (by omega)
  let M := r-1
  have m3 : 3≤M := by dsimp [M]; omega
  have mr : M+1=r := by dsimp [M]; omega
  have short : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have mixed : ¬ layerW c.F r+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' r-1) := by
    intro pure
    have cap := (fitBdry_open_multi_anchor_bound w short z.hnotZO pure).1
    have gt := z.hgt
    omega
  obtain ⟨raw,t,ht,red,blue⟩ := fitBdry_extreme_mixed_source top w o single hno z.hh z.hnotZO mixed
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht red blue
  have ar : 1≤countGe A M := by
    change 1≤countGe (c.n.drop t) (r-1)
    rw [ns_countGe_drop_antitone c.hn.2.2]
    omega
  have bl : 1≤countGe B 2 := by
    change 1≤countGe (c.m.drop (c.d-t)) 2
    rw [ns_countGe_drop_antitone c.hm.2.2]
    omega
  have gain := fitBdry_extreme_pivot_gain top w single m3 mem ar bl raw z.hnotZO
  have last := fitBdry_extreme_last_third top w o single hj (by omega) big packing area hno z
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  rw [za,zb,Nat.zero_add,Nat.add_zero] at mass
  have zero := fitBdry_single_boundary_zero top w single
  have cut := fitBdry_open_anchor_cutoff w top o
  rw [zero,Nat.add_zero] at cut
  apply close_pivot top w o m3 (by omega)
  · intro h hh
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    exact (fitBdry_extreme_prefix_before top w o single hj big packing hno z lo (by omega)).1
  · intro h hh hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    exact tail (mem_Icc.mpr ⟨by omega,hi⟩) hn (by omega)
  · rw [mr]
    rcases gain with good | ⟨_,_,_,light⟩ <;> omega
  · obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
    have eq : w.K_star=K := by simpa only [hK,List.mem_singleton] using w.hK
    have bd : bdryDef c.G c.D K=0 := eq ▸ zero
    have credit : c.E_const=c.D/2 := by simp [CaseIICtx.E_const,hK,bd]
    have need := c.hneed_bdry
    simp only [hK,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bd,Nat.add_zero,Nat.max_zero] at need
    rw [CaseIICtx.Bonus,credit]
    split_ifs <;> omega

end Erdos561
