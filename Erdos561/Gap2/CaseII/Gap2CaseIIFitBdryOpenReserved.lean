module
public import Erdos561.Gap3.Leaf3.Gap3Leaf3PrefixCount
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositeBudget
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private theorem last_width_after_sublist {c : CaseIICtx} (top : CaseIITopData c)
    (fail : ¬c.Goal) {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks)
    {m : ℕ} (bound : ∀ K∈P, K.card/2 ≤ m) (pay : c.need ≤ prefixCredit c.G c.D P) :
    layerW c.F c.D < prefixMass P+m := by
  have eqF : c.F = shiftFam c.n c.m c.d c.S 0 := by change shiftFam _ _ _ _ c.k=_; rw [top.hk0]
  have hi : IH_shift_le c.k c.L_bound := c.hIH
  rw [top.hL_eq,eqF,top.hk0] at hi
  have head := top.hell
  rw [eqF] at head
  have ar : ArrowsFam c.G c.F := c.hG
  rw [eqF] at ar
  have bad : ¬targetLFam c.F≤c.G.edgeSet.ncard := fun le => fail (top.goal_iff.mpr le)
  have positive : 1≤layerW c.F (c.D+1) := by
    obtain ⟨a,b,mem,_⟩ := top.hex_top
    have va := isValidSeq_length_pos (c.hF_val _ mem).1
    have vb := isValidSeq_length_pos (c.hF_val _ mem).2
    change 1≤a.length at va
    change 1≤b.length at vb
    have sup := Finset.le_sup (f:=fun p : List ℕ × List ℕ => p.1.length+p.2.length-1) mem
    change a.length+b.length-1≤lenFam c.F at sup
    exact Finset.card_pos.mpr ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,top.hell.ge⟩⟩
  have cost := top.hneed_eq
  rw [eqF] at cost bad positive
  rw [cost] at pay
  have hx : c.D*(∅ : Finset (Fin c.N)).card+(deleteVertsEdges (delIntEdgesList c.G c.Ks) ∅).edgeSet.ncard
      ≤ (delIntEdgesList c.G c.Ks).edgeSet.ncard := by simp only [card_empty,mul_zero,zero_add,deleteVertsEdges_empty,le_refl]
  have real : P≠[] := by
    intro eq
    change layerW _ _ ≤ prefixCredit _ _ P at pay
    simp only [eq,prefixCredit,List.map_nil,List.sum_nil] at pay
    omega
  obtain ⟨h,hh,_,small⟩ := exists_layer_in_prefix_band (show 3≤c.D by have := c.hD5; omega)
    c.hn c.hm c.hS ar head hi (c.hnd.sublist sub) (c.hdisj.sublist sub)
    sub.subset (fun K hK => (c.hcomp K hK).toOddDegDComp) hx real bound pay bad
  rw [← eqF,card_empty,Nat.add_zero] at small
  exact (layerW_antitone_h c.F (mem_Icc.mp hh).2).trans_lt small

/-- Removing all components except the chosen one either proves the edge bound
or locates the last width within the remaining mass and its largest half-size. -/
theorem fitBdry_reserve_complement {c : CaseIICtx} (top : CaseIITopData c)
    {A : Finset (Fin c.N)} (hA : A∈c.Ks) {m : ℕ}
    (bound : ∀ K∈c.Ks.erase A, K.card/2 ≤ m)
    (pay : c.need ≤ prefixCredit c.G c.D (c.Ks.erase A)) :
    c.Goal ∨ layerW c.F c.D+A.card/2+c.X.card < c.Δ+m := by
  by_cases goal : c.Goal
  · exact .inl goal
  right
  have weight : prefixMass c.Ks = A.card/2+prefixMass (c.Ks.erase A) :=
    ((List.perm_cons_erase hA).map (fun K => K.card/2)).sum_eq
  have tail := last_width_after_sublist top goal (List.erase_sublist ..) bound pay
  change _ < prefixMass c.Ks+c.X.card+m
  omega

/-- Two affordable component erasures yield a full component weight of last-row slack. -/
theorem fitBdry_reserve_component {c : CaseIICtx} (top : CaseIITopData c)
    {A : Finset (Fin c.N)} (hA : A∈c.Ks)
    (reserve : c.need+2 ≤ c.Ks.length ∨ c.D ≤ c.Bonus) :
    c.Goal ∨ layerW c.F c.D+A.card/2+c.X.card < c.Δ := by
  by_cases goal : c.Goal
  · exact .inl goal
  right
  let P := c.Ks.erase A
  have sub : P.Sublist c.Ks := List.erase_sublist ..
  have perm := List.perm_cons_erase hA
  have size : c.Ks.length = P.length+1 := perm.length_eq
  have credit : c.E_const = (c.D-bdryDef c.G c.D A)/2+prefixCredit c.G c.D P :=
    (perm.map (fun K => (c.D-bdryDef c.G c.D K)/2)).sum_eq
  have weight : prefixMass c.Ks = A.card/2+prefixMass P := (perm.map (fun K => K.card/2)).sum_eq
  have more : P≠[] := by
    intro eq
    rw [eq] at size credit
    simp only [prefixCredit,List.map_nil,List.sum_nil,Nat.add_zero,List.length_nil,Nat.zero_add] at size credit
    have cap : c.Bonus≤c.E_const := Nat.sub_le .. 
    have hd := c.hD5
    omega
  obtain ⟨B,hB,maximal⟩ := exists_max_mem P more (fun K => K.card/2)
  let R := P.erase B
  have subR : R.Sublist c.Ks := (List.erase_sublist ..).trans sub
  have split := List.perm_cons_erase hB
  have weightB : prefixMass P=B.card/2+prefixMass R := (split.map (fun K => K.card/2)).sum_eq
  have creditB : prefixCredit c.G c.D P=(c.D-bdryDef c.G c.D B)/2+prefixCredit c.G c.D R :=
    (split.map (fun K => (c.D-bdryDef c.G c.D K)/2)).sum_eq
  have pay : c.need ≤ prefixCredit c.G c.D R := by
    rcases reserve with enough | bonus
    · have length : P.length=R.length+1 := split.length_eq
      have low := (smallBdryComp_Ks_sum_bounds c.hD5 c.hα3 R
        (fun K hK => c.hcomp K (subR.subset hK))).2.1
      change 2*R.length ≤ prefixCredit c.G c.D R at low
      omega
    · change c.D ≤ c.E_const-c.need at bonus
      have hd := c.hD5
      omega
  have tail := last_width_after_sublist top goal subR
    (fun K hK => maximal K (List.mem_of_mem_erase hK)) pay
  change _ < prefixMass c.Ks+c.X.card
  omega

theorem fitBdry_double_reserved {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (reserve : c.need+2 ≤ c.Ks.length ∨ c.D ≤ c.Bonus) : c.Goal := by
  rcases fitBdry_reserve_component top w.hK reserve with done | slack
  · exact done
  apply fitBdry_double_matching_budget top w v o p
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have inside : c.D∈Icc 2 c.D := mem_Icc.mpr ⟨by have := c.hD5; omega,le_rfl⟩
  have total := single_le_sum (f:=fun h => c.Δ-layerW c.F h) (fun _ _ => Nat.zero_le _) inside
  have wb := top.hbdry_bonus _ w.hK
  have vb := top.hbdry_bonus _ v.hK
  change w.b_star≤c.Bonus at wb
  change v.b_star≤c.Bonus at vb
  have smallW := fitBdry_bstar_lt_wstar top w
  have smallV := fitBdry_bstar_lt_wstar top.swap v
  change layerW c.F c.D+w.w_star+c.X.card < c.Δ at slack
  omega

theorem fitBdry_blue_reserved {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (reserve : c.need+2 ≤ c.Ks.length ∨ c.D ≤ c.Bonus) : c.Goal := by
  rcases fitBdry_reserve_component top w.hK reserve with done | slack
  · exact done
  apply fitBdry_blue_matching_budget top w o hno trigger
  have inside : c.D∈Icc 3 c.D := mem_Icc.mpr ⟨by have := c.hD5; omega,le_rfl⟩
  have total := single_le_sum (f:=fun h => c.Δ-layerW c.F h) (fun _ _ => Nat.zero_le _) inside
  change layerW c.F c.D+w.w_star+c.X.card < c.Δ at slack
  omega

theorem fitBdry_double_complement {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) {m : ℕ}
    (bound : ∀ K∈c.Ks.erase w.K_star, K.card/2 ≤ m)
    (pay : c.need ≤ prefixCredit c.G c.D (c.Ks.erase w.K_star))
    (cost : m+max (max w.w_star (2*w.b_star-2)) (max v.w_star (2*v.b_star-2)) ≤ w.w_star+c.X.card+c.Bonus+2) :
    c.Goal := by
  rcases fitBdry_reserve_complement top w.hK bound pay with goal|slack
  · exact goal
  apply fitBdry_double_matching_budget top w v o p
  have inside : c.D∈Icc 2 c.D := mem_Icc.mpr ⟨by have := c.hD5; omega,le_rfl⟩
  have total := single_le_sum (f:=fun h => c.Δ-layerW c.F h) (fun _ _ => Nat.zero_le _) inside
  change layerW c.F c.D+w.w_star+c.X.card < c.Δ+m at slack
  omega


theorem fitBdry_blue_complement {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (trigger : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) {m : ℕ}
    (bound : ∀ K∈c.Ks.erase w.K_star, K.card/2 ≤ m)
    (pay : c.need ≤ prefixCredit c.G c.D (c.Ks.erase w.K_star))
    (cost : 2*m ≤ w.w_star+2*(c.X.card+c.Bonus+2)) : c.Goal := by
  rcases fitBdry_reserve_complement top w.hK bound pay with goal|slack
  · exact goal
  apply fitBdry_blue_matching_budget top w o hno trigger
  have inside : c.D∈Icc 3 c.D := mem_Icc.mpr ⟨by have := c.hD5; omega,le_rfl⟩
  have total := single_le_sum (f:=fun h => c.Δ-layerW c.F h) (fun _ _ => Nat.zero_le _) inside
  change layerW c.F c.D+w.w_star+c.X.card < c.Δ+m at slack
  omega

end Erdos561
