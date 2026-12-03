module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSignedCaps
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private lemma source_short_counts {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) :
    w.a.length≤w.w_star+w.W₁ ∧ countGe w.a 2+w.a.length≤w.w_star+2*w.W₁ := by
  have sh := o.hfitA
  rw [w.hK_card] at sh
  have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have cnt := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2≤excessSum w.a' at cnt
  have small : w.a.length≤w.a'.length+w.W₁ := by change _≤(w.a.drop w.W₁).length+_; rw [List.length_drop]; omega
  have two : countGe w.a 2≤countGe w.a' 2+w.W₁ := by
    change _≤countGe (w.a.drop w.W₁) 2+w.W₁
    rw [ns_countGe_drop_antitone w.ha.2.2]
    omega
  omega

private lemma short_mixed {c : CaseIICtx} {j h u v : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hu : 2≤u) (hv : 3≤v) (raw : layerW c.F h=countGe c.n u+countGe c.m v-c.d-1) :
    2*layerW c.F h≤2*w.w_star+3*w.W₁ := by
  obtain ⟨sh,fit⟩ := source_short_counts w o
  have cp := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3≤w.a.length at cp
  obtain ⟨i,mem,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  have ca := countGe_antitone_nat c.n hu
  have cb := countGe_antitone_nat c.m hv
  have red : countGe c.n 2≤ i+countGe w.a 2 := by rw [aa,ns_countGe_drop_antitone c.hn.2.2]; omega
  have blue : countGe c.m 3≤c.d-i+countGe w.b 3 := by rw [bb,ns_countGe_drop_antitone c.hm.2.2]; omega
  have mi := c.hS i mem
  have av := isValidSeq_length_pos w.ha'
  change 1≤(w.a.drop w.W₁).length at av
  rw [List.length_drop] at av
  omega

private lemma short_end {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (high : 3≤h) (endp : fitBdry_source_end c h) :
    2*layerW c.F h+4≤3*(w.w_star+w.W₁) ∧ (5≤h → 4*layerW c.F h+6≤5*(w.w_star+w.W₁)) := by
  obtain ⟨sh,_⟩ := source_short_counts w o
  have ep := fitBdry_raw_end_upper top w endp
  have cp := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3≤w.a.length at cp
  have ca := countGe_antitone_nat w.b high
  refine ⟨by omega,fun five => ?_⟩
  have cp' := fitBdry_source_parity_count top w.hmem 5
  change 2+4*countGe w.b 5≤w.a.length at cp'
  have cb := countGe_antitone_nat w.b five
  omega

private lemma allocated_rows {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hi : 4≤h) :
    let m := max w.W₁ v.W₁
    2*layerW c.F h≤3*(w.w_star+m) ∧ (5≤h → 4*layerW c.F h≤5*w.w_star+6*m) := by
  dsimp only
  have eq : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  by_cases no : layerW c.F h=0
  · simp [no]
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (Nat.pos_of_ne_zero no) with l|r|⟨u,b,lu,lb,uv,raw⟩
  · obtain ⟨first,last⟩ := short_end top w o (by omega) l
    exact ⟨by omega,fun hh => by have := last hh; omega⟩
  · obtain ⟨first,last⟩ := short_end top.swap v p (by omega) r
    simp only [swap_layerW_F,eq] at first last
    exact ⟨by omega,fun hh => by have := last hh; omega⟩
  · have pay : 2*layerW c.F h≤2*w.w_star+3*max w.W₁ v.W₁ := by
      by_cases tall : 3≤b
      · have := short_mixed top w o lu tall raw; omega
      have rew : layerW c.swap.F h=countGe c.swap.n b+countGe c.swap.m u-c.swap.d-1 := by
        rw [swap_layerW_F]
        change layerW c.F h=countGe c.m b+countGe c.n u-c.d-1
        rwa [Nat.add_comm (countGe c.m b)]
      have other := short_mixed top.swap v p lb (by omega) rew
      rw [swap_layerW_F,eq] at other
      omega
    omega

/-- A sufficiently small red allocation in both orientations bounds the higher
rows by the long-side degree counts of the original sources. -/
theorem fitBdry_double_allocation_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (mass : 15*w.w_star+12*max w.W₁ v.W₁≤8*c.Δ ∨
      (8≤c.D ∧ 3*(w.w_star+max w.W₁ v.W₁)≤2*c.Δ)) : c.Goal := by
  have d5 := c.hD5
  have eq : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  let m := max w.W₁ v.W₁
  let slack h := c.Δ-layerW c.F h
  have row (h : ℕ) (hi : 5≤h) : 4*c.Δ≤5*w.w_star+6*m+4*slack h := by
    have bound := (allocated_rows top w v o p (by omega : 4≤h)).2 hi
    dsimp [slack,m]; omega
  have four := (allocated_rows top w v o p (h:=4) (by decide)).1
  have total (S : Finset ℕ) (m : S⊆Icc 2 c.D) : (∑ h∈S,slack h)≤∑ h∈Icc 2 c.D,slack h :=
    sum_le_sum_of_subset_of_nonneg m (fun _ _ _ => Nat.zero_le _)
  have saved : w.w_star≤∑ h∈Icc 2 c.D,slack h := by
    change 15*w.w_star+12*m≤8*c.Δ ∨ (8≤c.D ∧ 3*(w.w_star+m)≤2*c.Δ) at mass
    rcases mass with size|⟨big,size⟩
    · have both := total {4,5} (fun h mem => by simp at mem; rcases mem with rfl|rfl <;> exact mem_Icc.mpr ⟨by decide,by omega⟩)
      simp at both
      have last := row 5 (by decide)
      have first : 2*c.Δ≤3*(w.w_star+m)+2*slack 4 := by dsimp [slack,m]; omega
      omega
    · have all := total {5,6,7,8} (by intro h mem; simp at mem; rcases mem with rfl|rfl|rfl|rfl <;> exact mem_Icc.mpr ⟨by decide,by omega⟩)
      simp at all
      have s5 := row 5 (by decide)
      have s6 := row 6 (by decide)
      have s7 := row 7 (by decide)
      have s8 := row 8 (by decide)
      omega
  apply fitBdry_double_matching_budget top w v o p
  have wb : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have vb : v.b_star≤c.Bonus := top.hbdry_bonus _ v.hK
  have sw := fitBdry_bstar_lt_wstar top w
  have sv := fitBdry_bstar_lt_wstar top.swap v
  change w.w_star≤_ at saved
  dsimp only [slack] at saved
  omega

end Erdos561
