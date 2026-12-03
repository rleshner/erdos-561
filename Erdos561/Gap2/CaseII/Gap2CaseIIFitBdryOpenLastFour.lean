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

private lemma single_component_cover {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (single : c.Ks.length=1) (large : 147≤c.D) :
    ∃ Q : Finset (Fin c.N), 3*Q.card ≤ w.K_star.card ∧
      ∀ z ∈ w.K_star, z∉Q → 4≤degIn c.G Q z := by
  have zero := fitBdry_single_boundary_zero top w single
  change (∑ x ∈ w.K_star, (c.D-degIn c.G w.K_star x))=0 at zero
  have full (z) (hz : z∈w.K_star) : degIn c.G w.K_star z = c.D := by
    have le := (fitBdry_K_deg_props c w.hK).1 z hz
    have rev := sum_eq_zero_iff.mp zero z hz
    omega
  obtain ⟨Q,_,size,cover⟩ := fitBdry_four_neighbor_set c.G w.K_star large full
  exact ⟨Q,size,cover⟩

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

private theorem last_four_credit {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (single : c.Ks.length=1) (large : 147≤c.D)
    (interior : ∀ h ∈ Icc (c.D-3) c.D, ∀ A B U V, (A,B)∈c.F →
      2≤U → 2≤V → U+V=h+1 → 1≤countGe A U → 1≤countGe B V →
      layerW c.F h = countGe c.n U+countGe c.m V-c.d-1 →
      4*layerW c.F h ≤ 4*c.X.card+3*w.w_star) :
    w.w_star ≤ ∑ h ∈ Icc (c.D-3) c.D,(c.Δ+tauAB c.H 0 (h-1)-layerW c.F h) := by
  let T := Icc (c.D-3) c.D
  obtain ⟨Q,size,cover⟩ := single_component_cover top w single large
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  simp only [z₁,z₂,Nat.zero_add,Nat.add_zero] at mass
  have hge := (c.hcomp w.K_star w.hK).hge
  have q : 4*Q.card ≤ 3*w.w_star := by rw [w.hK_card] at size hge; omega
  have per (h) (hh : h ∈ T) : w.w_star ≤ 4*(c.Δ+tauAB c.H 0 (h-1)-layerW c.F h) := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    rcases fitBdry_width_endpoint_or_interior top (show 2≤h by omega) with endpt | ⟨A,B,U,V,m,u,v,eq,red,blue,width,_⟩
    · have hit := fitBdry_single_pure_tau w single Q cover (show c.D ≤ h-1+4 by omega)
      rw [tauAB_comm c.H (h-1) 0] at hit
      have lim := endpt.trans hit
      omega
    · have bound := interior h hh A B U V m u v eq red blue width
      omega
  have summed := sum_le_sum (s := T) per
  rw [sum_const,nsmul_eq_mul,←Finset.mul_sum] at summed
  have card : T.card=4 := by simp only [T,Nat.card_Icc]; omega
  rw [card] at summed
  change w.w_star ≤ ∑ h ∈ T, _
  exact Nat.le_of_mul_le_mul_left summed (by decide)

/-- For a single component of degree at least 147, the last four layers pay opposite
overflow at every pair of anchors. -/
theorem fitBdry_double_single_large_degree {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 147≤c.D) : c.Goal := by
  have last := last_four_credit top w single large (fun h hh _ _ U V _ u b eq _ _ width =>
    fitBdry_double_high_interior top w v o p single (by have := (mem_Icc.mp hh).1; omega) u b eq width)
  have sub : Icc (c.D-3) c.D ⊆ Icc 2 c.D :=
    fun h hh => mem_Icc.mpr ⟨(by omega : 2≤c.D-3).trans (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩
  have more := sum_le_sum_of_subset_of_nonneg (f := fun h => c.Δ+tauAB c.H 0 (h-1)-layerW c.F h)
    sub (fun _ _ _ => Nat.zero_le _)
  apply fitBdry_double_matching_hitting_budget top w v o p
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  simp only [fitBdry_single_boundary_zero top w single,fitBdry_single_boundary_zero top.swap v single,
    Nat.mul_zero,Nat.zero_sub,Nat.max_zero,same]
  linarith only [last,more,Nat.zero_le c.Bonus]

end Erdos561
