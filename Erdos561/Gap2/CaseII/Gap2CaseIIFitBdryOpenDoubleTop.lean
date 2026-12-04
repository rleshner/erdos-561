module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenDoubleShift
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenCutoff

public section

open Finset

namespace Erdos561

lemma fitBdry_source_drops {c : CaseIICtx} {a b : List ℕ}
    (hk : c.k=0) (m : (a,b) ∈ c.F) :
    ∃ t ∈ c.S, a=c.n.drop t ∧ b=c.m.drop (c.d-t) := by
  obtain ⟨_,t,ht,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp m
  have jj : j=0 := Nat.le_zero.mp (hk ▸ hj)
  subst j
  dsimp only at ea eb
  refine ⟨t,ht,?_,?_⟩
  · rw [ea]; exact dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))
  · rw [eb,hk,Nat.sub_zero]; exact dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))

private lemma reserved_shift {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    {t u : ℕ} (ht : t ∈ c.S) (hu : u ≤ c.X.card) : (t+w.W₁+w.w_star)+u ∈ c.S' := by
  have rest : t+(w.W₁+u) ∈ c.S_rest w.K_star := by
    apply mem_finsetAdd_iff.mpr
    refine ⟨t,ht,_,mem_achievableSet_iff.mpr ⟨w.Ks₁,?_,u,hu,rfl⟩,rfl⟩
    intro K hK
    have hh := mem_erase.mp (w.hKs₁ hK)
    exact List.mem_toFinset.mpr (c.hnd.mem_erase_iff.mpr ⟨hh.1,List.mem_toFinset.mp hh.2⟩)
  apply (c.mem_S'_iff_S_rest w.hK _).mpr
  exact Or.inr ⟨_,rest,by ac_rfl⟩

private lemma excludes_joint {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {z : ℕ} (hz : z ∈ c.S') (red : z<c.n.length)
    (blue : c.d+c.Δ-z<countGe c.m h) : False := by
  obtain ⟨_,x,hx,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp w.hmem
  have jj : j=0 := Nat.le_zero.mp (hk ▸ hj)
  have hv : w.v=h := by linarith only [hu,w.huv]
  rw [← countGe_one_eq_length c.hn] at red
  apply untrapped_no_dom w hx hj ea eb hz red blue
  rw [hu,hv,hk,jj]
  exact ⟨le_rfl,le_rfl⟩

/-- At each source with more than the complementary component mass of blue stars
reaching the anchor, its original red sequence fits in the selected components. -/
theorem fitBdry_source_high_blue_length {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {a b : List ℕ} (m : (a,b)∈c.F)
    (blue : w.W₂ < countGe b h) : a.length ≤ w.W₁+w.w_star := by
  obtain ⟨t,ht,ea,eb⟩ := fitBdry_source_drops hk m
  let z := t+w.W₁+w.w_star
  have lower : c.n.length ≤ z := by
    by_contra! low
    have nz : z ≤ c.n.length-1 := by omega
    by_cases reach : c.n.length-1-z ≤ c.X.card
    · have e := Nat.add_sub_of_le nz
      exact fitBdry_double_missing_last w hk hu (e ▸ reserved_shift w ht reach)
    · have red : z+c.X.card < c.n.length := by omega
      have hq := reserved_shift w ht (le_refl c.X.card)
      have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
      have comp : c.d+c.Δ-(z+c.X.card)=(c.d-t)+w.W₂ := by
        dsimp only [z]
        linarith only [mass,Nat.sub_add_cancel (c.hS t ht),Nat.sub_add_cancel (c.hS' _ hq)]
      rw [eb,ns_countGe_drop_antitone c.hm.2.2] at blue
      apply excludes_joint w hk hu hq red
      rw [comp]
      omega
  rw [ea,List.length_drop]
  dsimp only [z] at lower
  omega

/-- A global count bound on all original pairs above a trapped blue anchor. -/
theorem fitBdry_source_high_blue_counts {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {a b : List ℕ} (m : (a,b)∈c.F)
    (blue : w.W₂ < countGe b h) (U : ℕ) :
    countGe a U ≤ countGe w.a' U + w.W₁+(w.w_star-w.a'.length) := by
  obtain ⟨t,_,ea,_⟩ := fitBdry_source_drops hk m
  obtain ⟨i,_,ai,_⟩ := fitBdry_k0_witness_shift w hk
  have aw : w.a'=c.n.drop (i+w.W₁) := by
    change w.a.drop w.W₁=_; rw [ai,List.drop_drop]
  have len := fitBdry_source_high_blue_length w hk hu m blue
  rw [ea,List.length_drop] at len
  have pos := isValidSeq_length_pos w.ha'
  have eq : w.a'.length+(i+w.W₁)=c.n.length := by
    rw [aw,List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have order : i≤t+(w.w_star-w.a'.length) := by omega
  have e : countGe w.a' U = countGe c.n U-(i+w.W₁) := by
    rw [aw,ns_countGe_drop_antitone c.hn.2.2]
  rw [ea,ns_countGe_drop_antitone c.hn.2.2,e]
  omega

lemma fitBdry_single_boundary_zero {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (single : c.Ks.length=1) : w.b_star=0 := by
  by_contra hn
  have ge : 1 ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
    le_trans (Nat.pos_of_ne_zero hn) (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
  have := top.hb_pos_Ks2 ge
  omega

end Erdos561
