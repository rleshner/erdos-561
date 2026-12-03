module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSourceAnchor

public section
open Finset SimpleGraph
namespace Erdos561

/-- A blue top-degree star forces the red sequence to fit in a dominating set
after the vertices in the external cut have been removed. At a high trapped
anchor, the parity bound on the blue sequence forces a larger red length. -/
theorem fitBdry_extreme_no_blue_top {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length = 1)
    (hj : 5 ≤ j) (big : w.w_star + 2 ≤ countGe w.b' 2)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (blue : 1 ≤ countGe B c.D) : False := by
  have bz := fitBdry_single_boundary_zero top w single
  have cut := fitBdry_open_anchor_cutoff w top o
  rw [bz, Nat.add_zero] at cut
  have bd : bdryDef c.G c.D w.K_star = 0 := bz
  obtain ⟨Y, dom, card⟩ := exists_min_domSet c.G w.K_star
  have band := (domNumOn_oddDegDComp_bands (c.hcomp _ w.hK).toOddDegDComp
    (by rw [bd]; omega) (by rw [bd]; omega)).2.2.2.2.1 (by omega : 10 ≤ c.D)
  change 1000 * domNumOn c.G w.K_star ≤ 572 * w.w_star + 286 + 170 * (bdryDef c.G c.D w.K_star) at band
  rw [bd, ← card] at band
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have limit := dominating_kills_top_star_symm (by omega : 2 ≤ c.D) c.hdegG vb va
    (arrows_symm (c.hG _ mem)) w.hK w.hKs₁ c.hdegH dom.1 dom.2
  change Y.card < (A.drop (w.W₂+c.X.card)).length → countGe (B.drop w.W₁) c.D = 0 at limit
  rw [za, zb, Nat.zero_add, List.drop_zero, List.length_drop] at limit
  have small : A.length ≤ Y.card + c.X.card := by
    by_contra! large
    have := limit (by omega)
    omega
  have size := fitBdry_extreme_single_size top w o single (by omega) big
  have coeff : 4 ≤ 2*((j-1)/2) := by omega
  have xcost := Nat.mul_le_mul_right c.X.card coeff
  have bcost := Nat.mul_le_mul_right (countGe B j) coeff
  have parity := fitBdry_source_parity_count top mem j
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have trap := (mem_trappedLayers_iff.mp w.hhT).2
  have wide : w.w_star+2 ≤ w.a'.length + countGe w.b' j := by omega
  have bpos := blue.trans (countGe_antitone_nat B (show j≤c.D by omega))
  have apos := isValidSeq_length_pos va
  have ap := isValidSeq_length_pos w.ha'
  have bp := w.hyv_lo
  have vj : w.v=j := by linarith only [w.huv,o.hu1]
  change 2≤countGe w.b' w.v at bp
  rw [vj] at bp
  obtain ⟨i, hi, aa, bb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t, ht, at', bt⟩ := fitBdry_source_drops top.hk0 mem
  have adef : w.a' = c.n.drop i := by change w.a.drop w.W₁=_; rw [za,List.drop_zero,aa]
  have bdef : w.b' = c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card)=_; rw [zb,Nat.zero_add,bb,List.drop_drop]
  have aeq : w.a'.length+countGe w.b' j+c.X.card=A.length+countGe B j := by
    rw [at',List.length_drop] at apos ⊢
    rw [adef,List.length_drop] at ap ⊢
    rw [bdef,ns_countGe_drop_antitone c.hm.2.2] at bp ⊢
    rw [bt,ns_countGe_drop_antitone c.hm.2.2] at bpos ⊢
    have := c.hS t ht
    have := c.hS i hi
    omega
  omega

end Erdos561
