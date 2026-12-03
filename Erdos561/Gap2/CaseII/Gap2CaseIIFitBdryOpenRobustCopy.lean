module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryMb
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointExtract
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenCutoff

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- Removing any set of at most the anchor deficiency from the distinguished
component still leaves a copy of the entire short star forest. -/
theorem fitBdry_open_robust_copy {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ}
    (w : TrappedWitness c h) (o : FitBdryOneFitOverflow w) (A : Finset (Fin c.N))
    (size : A.card ≤ w.w_star+1-w.a'.length) :
    (starForestL w.a').IsContained (inducedOn c.G (w.K_star \ A)) := by
  classical
  obtain ⟨G,sub,arr,del⟩ := fitBdry_joint_extract_subgraph w
  let R := inducedOn G (w.K_star \ A)
  have le : R ≤ G := fun _ _ adj => adj.2.2
  rcases arr R le with red | blueCopy
  · exact red.trans (IsContained.of_le (fun _ _ e => ⟨e.1,e.2.1,sub e.2.2⟩))
  obtain ⟨blue⟩ := blueCopy
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have pure := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v=h := by linarith only [w.huv,o.hu1]
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at pure
  have width := (fitBdry_open_multi_anchor_bound w hs o.hnotZO pure).1
  have hN : 0 < c.N := by
    have card : w.K_star.card ≤ c.N := by
      simpa only [card_univ,Fintype.card_fin] using card_le_univ w.K_star
    linarith only [card,w.hK_card,Nat.zero_le w.w_star]
  let J := univ.filter (fun i : Fin w.b'.length => h ≤ w.b'[i])
  let bad := J.filter (fun i => ∃ z : Fin (w.b'[i]+1), blue ⟨i,z⟩ ∈ A)
  have badCount : bad.card ≤ A.card :=
    card_stars_hitting_set_le_fb hN blue bad A (fun _ hi => (mem_filter.mp hi).2)
  have goodCount : (J \ bad).card ≤ tauAB c.H 0 (h-1) := by
    rw [tauAB_comm]
    refine disjoint_h_stars_in_H_le_tau_red hN w.hh_bounds.1 blue (J \ bad)
      (fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).2) ?_
    intro i hi z
    have clean (k : Fin (w.b'[i]+1)) : blue ⟨i,k⟩ ∉ A :=
      fun H => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,k,H⟩)
    have edge := blue.toHom.map_rel (starForest_adj_center_leaf (s := w.b'.length)
      (n := fun j => w.b'[j]) i z)
    rw [← del,delIntEdges_adj]
    exact ⟨edge.1,fun inside => edge.2 ⟨mem_sdiff.mpr ⟨inside.1,clean 0⟩,
      mem_sdiff.mpr ⟨inside.2,clean z.succ⟩,edge.1⟩⟩
  have split := card_sdiff_add_card_eq_card (show bad ⊆ J from filter_subset ..)
  have count : J.card=countGe w.b' h := (countGe_eq_card_fin ..).symm
  exact False.elim (o.hnotZO ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by
    linarith only [width,size,badCount,goodCount,split,count]⟩)

end Erdos561
