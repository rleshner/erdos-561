module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSignedCaps
public section
open SimpleGraph Finset
open scoped Classical
namespace Erdos561

private lemma interior_three {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hu : 2≤U) (hv : 3≤V) (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    4*layerW c.F h ≤ 3*w.w_star := by
  obtain ⟨aa,_,_,_,half⟩ := fitBdry_single_anchor_facts top w o single
  have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have red := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2≤excessSum w.a' at red
  rw [Nat.one_mul] at red
  rw [aa] at fit red
  have charge := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3≤w.a.length at charge
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have nc := countGe_antitone_nat c.n hu
  have mc := countGe_antitone_nat c.m hv
  have ax : countGe c.n 2≤countGe w.a 2+i := by rw [aw,ns_countGe_drop_antitone c.hn.2.2]; omega
  have bys : countGe c.m 3≤countGe w.b 3+(c.d-i) := by rw [bw,ns_countGe_drop_antitone c.hm.2.2]; omega
  have ti := c.hS i hi
  have size := isValidSeq_length_pos w.ha
  omega

/-- In the opposite singleton case, dominating the regular component saves at least
a sixteenth of its vertices at the last layer. -/
theorem fitBdry_double_single_last_eighth {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    8*layerW c.F c.D+w.w_star ≤ 8*c.Δ := by
  have mass := (fitBdry_single_anchor_facts top w o single).2.2.1
  have hd := c.hD5
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with endpoint | ⟨A,B,U,V,_,hu,hv,eq,_,_,width,_⟩
  · obtain ⟨_,four,defect,_⟩ := fitBdry_K_deg_props c w.hK
    obtain ⟨Q,_,dom,price⟩ := exists_dom_set_deg5 c.G w.K_star _ four defect
    have zero := fitBdry_single_boundary_zero top w single
    change bdryDef c.G c.D w.K_star=0 at zero
    rw [zero,w.hK_card] at price
    have hit (x) (mem : x ∈ w.K_star) (out : x∉Q) : 1≤degIn c.G Q x := by
      obtain ⟨y,hy,adj⟩ := (dom x mem).resolve_left out
      rw [degIn_eq_card_nbrIn]
      exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,adj.symm⟩⟩
    have bound := fitBdry_single_pure_tau w single Q hit (show c.D≤(c.D-1)+1 by omega)
    have empty : tauAB c.H (c.D-1) 0=0 :=
      tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right c.hdegH)
    rw [empty,Nat.add_zero] at bound
    have sz := (c.hK_bounds w.hK).2.2.1
    change 3≤w.w_star at sz
    by_cases large : 11≤w.w_star
    · omega
    · interval_cases h : w.w_star <;> omega
  · have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
      (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
    by_cases tall : 3≤V
    · have h := interior_three top w o single hu tall width
      omega
    · have swapped : layerW c.swap.F c.D=countGe c.swap.n V+countGe c.swap.m U-c.swap.d-1 := by
        rw [swap_layerW_F]
        change _=countGe c.m V+countGe c.n U-c.d-1
        rwa [Nat.add_comm (countGe c.m V)]
      have h := interior_three top.swap v p single hv (by omega : 3≤U) swapped
      rw [swap_layerW_F,same] at h
      omega

end Erdos561
