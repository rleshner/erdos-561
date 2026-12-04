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


end Erdos561
