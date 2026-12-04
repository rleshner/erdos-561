module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingExtremeTail
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryBothMa
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFourNeighbors
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositeBudget

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- The fit on the short side and the parity bound on five-stars control a high blue split. -/
theorem fitBdry_blue_high_interior {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hu : 2≤U) (hv : 5≤V) (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    4*layerW c.F h ≤ 4*c.X.card+3*w.w_star := by
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have aa : w.a'=w.a := by change w.a.drop w.W₁=_; rw [za,List.drop_zero]
  have short : w.a'.length ≤ w.w_star := by
    linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have redTwo := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2 ≤ excessSum w.a' at redTwo
  rw [Nat.one_mul] at redTwo
  have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have few : 2*countGe w.a 2 ≤ w.w_star := by
    have len := List.length_filter_le (fun x : ℕ => decide (2≤x)) w.a'
    change countGe w.a' 2 ≤ w.a'.length at len
    rw [← aa]
    omega
  have tall := fitBdry_source_parity_count top w.hmem 5
  change 2+4*countGe w.b 5 ≤ w.a.length at tall
  rw [aa] at short
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have red := countGe_antitone_nat c.n hu
  have blue := countGe_antitone_nat c.m hv
  rw [aw,ns_countGe_drop_antitone c.hn.2.2] at few
  rw [bw,ns_countGe_drop_antitone c.hm.2.2] at tall
  have valid := c.hS i hi
  omega

/-- Either orientation bounds an interior split from height eight onward. -/
theorem fitBdry_double_high_interior {c : CaseIICtx} {j k h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (hh : 8≤h) (u : 2≤U) (b : 2≤V) (eq : U+V=h+1)
    (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    4*layerW c.F h ≤ 4*c.X.card+3*w.w_star := by
  by_cases tall : 5≤V
  · exact fitBdry_blue_high_interior top w o single u tall width
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have rev : layerW c.swap.F h=countGe c.swap.n V+countGe c.swap.m U-c.swap.d-1 := by
    rw [swap_layerW_F]
    change layerW c.F h=countGe c.m V+countGe c.n U-c.d-1
    rwa [Nat.add_comm (countGe c.m V)]
  have a := fitBdry_blue_high_interior top.swap v p single b (by omega : 5≤U) rev
  rw [swap_layerW_F,same] at a
  exact a

/-- A pure maximizing endpoint is paid by the hitting number in the original graph. -/
theorem fitBdry_width_endpoint_or_interior {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (h2 : 2≤h) :
    layerW c.F h ≤ tauAB c.G (h-1) 0 ∨ ∃ A B U V, (A,B) ∈ c.F ∧
      2≤U ∧ 2≤V ∧ U+V=h+1 ∧ 1≤countGe A U ∧ 1≤countGe B V ∧
      layerW c.F h=countGe c.n U+countGe c.m V-c.d-1 ∧
      layerW c.F h=countGe A U+countGe B V-1 := by
  by_cases empty : layerW c.F h = 0
  · exact Or.inl (empty.le.trans (Nat.zero_le _))
  obtain ⟨t,ht,U,V,hu,hv,eq,ar,bl,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS
    ((by decide : 1≤2).trans h2) (Nat.pos_of_ne_zero empty)
  rw [top.hk0,Nat.add_zero] at eq
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht ar bl
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have red : 1≤countGe A U := by dsimp only [A]; rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have blue : 1≤countGe B V := by dsimp only [B]; rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have W : layerW c.F h = countGe A U+countGe B V-1 := by
    change layerW c.F h = countGe c.n U+countGe c.m V-c.d-1 at width
    dsimp only [A,B]
    rw [ns_countGe_drop_antitone c.hn.2.2,ns_countGe_drop_antitone c.hm.2.2]
    have td := c.hS t ht
    omega
  by_cases u : U=1
  · have v : V=h := by omega
    rw [u,v,countGe_one_eq_length va,Nat.add_comm] at W
    exact Or.inl (W.le.trans (arrows_starForest_v1_le_tauAB vb va (arrows_symm (c.hG _ mem)) h2
      (v ▸ blue) (isValidSeq_length_pos va)))
  by_cases v : V=1
  · have up : U=h := by omega
    rw [up,v,countGe_one_eq_length vb] at W
    exact Or.inl (W.le.trans (arrows_starForest_v1_le_tauAB va vb (c.hG _ mem) h2
      (up ▸ red) (isValidSeq_length_pos vb)))
  exact Or.inr ⟨A,B,U,V,mem,by omega,by omega,eq,red,blue,width,W⟩

end Erdos561
