module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositeBudget

/-! # Paying the first matching and the latest uncovered row -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds.Multiple

private theorem endpoint_caps {c : CaseIICtx} {j h : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (hh : 2≤h)
    (non : ¬IsZOCovered c h) (dom : fitBdryEndpointPays w h) (small : 2*w.b_star-2≤w.w_star) :
    2*h≤c.D+w.b_star ∧ h*(2*fitBdryEndpointDebit c h)≤w.w_star ∧
    h*(fitBdryEndpointDebit c h+(w.w_star+1-w.a'.length))≤w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  obtain ⟨raw,twice⟩ := fitBdry_endpoint_spec w o hh non dom
  have eq := fitBdry_open_pure_cutoff w hs hh non raw
  have pool := fitBdry_open_budget_reserve w hs hh non raw
  have count := fitBdry_countGe_le_wstar_of_not_ZO w hh non dom
  have countmass := (fitBdry_open_filtered_mul w.b' h).trans pool
  have twicesize := Nat.mul_le_mul_right (countGe w.b' h) hh
  have cap : h*countGe w.b' h≤w.w_star := by
    by_cases easy : w.b_star ≤ w.w_star+1-countGe w.b' h
    · rw [Nat.sub_eq_zero_of_le easy,Nat.add_zero] at countmass; exact countmass
    · omega
  have gt : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := lt_of_not_ge
    (fun le => non ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le⟩)
  change layerW c.F h≤c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) at dom
  have small : fitBdryEndpointDebit c h+(w.w_star+1-w.a'.length)≤countGe w.b' h := by
    unfold fitBdryEndpointDebit; omega
  exact ⟨eq,(Nat.mul_le_mul_left h twice).trans cap,(Nat.mul_le_mul_left h small).trans cap⟩

private theorem self_pays {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) : fitBdryEndpointPays w j := by
  have hf := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v=j := by have := w.huv; have := o.hu1; omega
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hf
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  unfold fitBdryEndpointPays
  omega

/-- The latest unpaid row pays the matching with the same allocation. -/
theorem latest_charge_budget {R q B first : ℕ} {fees : ℕ→ℕ} {I : Finset ℕ}
    (lo : ∀ n∈I, 2≤n) (firstCap : 2*first≤R) (emptyPay : R/2≤B)
    (caps : ∀ h∈I, 0<fees h → h≤q ∧ h*(2*fees h)≤R ∧ h*(fees h+first)≤R)
    (budget : ∀ r∈Icc 2 q, R/r + ∑ h∈Icc 2 (r-1), R/(2*h) ≤ B) :
    first+∑ h∈I,fees h ≤ B := by
  let Z := I.filter (fun h => 0< fees h)
  have total : (∑ h∈Z,fees h)=∑ h∈I,fees h := sum_subset (filter_subset ..) (fun h hi outside => by
    by_contra! pos
    exact outside (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero pos⟩))
  rw [←total]
  by_cases ne : Z.Nonempty
  · let r:=Z.max' ne
    have hr : r∈Z := Z.max'_mem ne
    obtain ⟨ri,rp⟩ := mem_filter.mp hr
    obtain ⟨rq,_,fc⟩ := caps r ri rp
    have r2 := lo r ri
    have last := (Nat.le_div_iff_mul_le (by omega : 0<r)).mpr ((Nat.mul_comm ..) ▸ fc)
    have sub : Z.erase r ⊆ Icc 2 (r-1) := by
      intro h hh
      obtain ⟨diff,hz⟩ := mem_erase.mp hh
      have lower := lo h (mem_filter.mp hz).1
      have upper := Z.le_max' h hz
      change h≤r at upper
      exact mem_Icc.mpr ⟨lower,by omega⟩
    have left := sum_le_sum (s:=Z.erase r) (f:=fees) (g:=fun h => R/(2*h)) (fun h hh => by
      obtain ⟨hi,pos⟩ := mem_filter.mp (mem_of_mem_erase hh)
      have lower:=lo h hi
      have cap := (caps h hi pos).2.1
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*h)).mpr
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cap)
    have full := sum_le_sum_of_subset_of_nonneg (f:=fun h => R/(2*h)) sub (fun _ _ _ => Nat.zero_le _)
    have paid:=budget r (mem_Icc.mpr ⟨r2,rq⟩)
    have back := sum_erase_add Z fees hr
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.add_zero]
    omega

/-- Charge the first matching together with the final unpaid row, then sum the
smaller debits of all earlier rows. -/
@[expose] noncomputable def latestCharge (W r : ℕ) : ℕ := W/r+∑h∈Icc 2 (r-1),W/(2*h)

theorem double_latest_matching {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (_small : c.D≤18)
    (affordable : ∀ r∈Icc 2 ((c.D+max w.b_star v.b_star)/2), latestCharge w.w_star r≤
      c.Bonus+∑ h∈Icc 2 c.D, fitBdrySplitSlack c h) : c.Goal := by
  let I:=Icc 2 c.D
  let fee := fun h => if ¬HasTauBound c h then fitBdryEndpointDebit c h else 0
  let first := layerW c.F 1-(c.Δ+matchingNum c.H)
  have eq : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb : 2*w.b_star-2≤w.w_star := by
    have side := (c.hK_bounds w.hK).1
    have deg := (c.hK_bounds w.hK).2.2.2
    change 3*w.b_star<c.D at side
    change c.D≤2*w.w_star at deg
    omega
  have vb : 2*v.b_star-2≤v.w_star := by
    have side := (c.hK_bounds v.hK).1
    have deg := (c.hK_bounds v.hK).2.2.2
    change 3*v.b_star<c.D at side
    change c.D≤2*v.w_star at deg
    omega
  have fw := fitBdry_first_matching_excess top w o
  have fv := fitBdry_first_matching_excess top.swap v p
  rw [swap_layerW_F] at fv
  change layerW c.F 1+excessSum v.a' ≤ c.Δ+matchingNum c.H+(v.w_star+1-v.a'.length) at fv
  have few : first≤w.w_star+1-w.a'.length := by dsimp only [first]; omega
  have fev : first≤v.w_star+1-v.a'.length := by dsimp only [first]; omega
  have half : 2*first≤w.w_star := by
    have A := (endpoint_caps top w o w.hh_bounds.1 o.hnotZO (self_pays top w o) wb).2.2
    have R := Nat.mul_le_mul w.hh_bounds.1 (show first≤fitBdryEndpointDebit c j+(w.w_star+1-w.a'.length) by omega)
    exact R.trans A
  have hit (h : ℕ) (hi : h∈I) (bad : ¬HasTauBound c h) :
      h≤(c.D+max w.b_star v.b_star)/2 ∧ h*(2*fee h)≤w.w_star ∧ h*(fee h+first)≤w.w_star := by
    have nh : ¬IsZOCovered c h := fun z => bad z.toHasTauBound
    have lo := (mem_Icc.mp hi).1
    have ff : fee h=fitBdryEndpointDebit c h := if_pos bad
    rw [ff]
    rcases fitBdry_uncovered_endpoint top w v o p hi bad with left|right
    · obtain ⟨cut,cap,paired⟩ := endpoint_caps top w o lo nh left wb
      exact ⟨by omega,cap,(Nat.mul_le_mul_left h (Nat.add_le_add_left few _)).trans paired⟩
    · have nz : ¬IsZOCovered c.swap h := fun zz => nh ((isZOCovered_swap_iff c h).mp zz)
      obtain ⟨cut,cap,paired⟩ := endpoint_caps top.swap v p lo nz right vb
      change 2*h≤c.D+v.b_star at cut
      have sd : fitBdryEndpointDebit c.swap h=fitBdryEndpointDebit c h := by simp only [fitBdryEndpointDebit,swap_layerW_F]; rfl
      rw [sd,eq] at cap
      rw [sd] at paired
      exact ⟨by omega,cap,(Nat.mul_le_mul_left h (Nat.add_le_add_left fev _)).trans (paired.trans_eq eq)⟩
  have in2 : 2∈Icc 2 ((c.D+max w.b_star v.b_star)/2) := mem_Icc.mpr ⟨le_rfl,by have := c.hD5; omega⟩
  have emptyPay := affordable 2 in2
  simp only [latestCharge,Nat.reduceSub,show Icc 2 1 = (∅ : Finset ℕ) by decide,sum_empty,Nat.add_zero] at emptyPay
  have pay := latest_charge_budget (fees:=fee) (I:=I) (fun _ hi => (mem_Icc.mp hi).1) half emptyPay
    (fun h hi hp => hit h hi (by by_contra! tau; simp [fee,tau] at hp)) affordable
  apply fitBdry_matching_peel_with_debits c (fitBdrySplitSlack c) fee
  · intro h hi
    by_cases zero : fitBdrySplitSlack c h=0
    · rw [zero,Nat.add_zero]
      by_cases tau : HasTauBound c h
      · obtain ⟨a,b,pair,paid⟩ := tau
        exact ⟨a,b,pair,paid.trans (Nat.le_add_right ..)⟩
      · exact ⟨0,h-1,Nat.zero_add _,by simp only [fee,if_pos tau,fitBdryEndpointDebit]; omega⟩
    · obtain ⟨a,b,pair,paid⟩ := fitBdry_positive_split_slack zero
      exact ⟨a,b,pair,paid.trans (Nat.le_add_right ..)⟩
  · change layerW c.F 1+(∑h∈I,fee h) ≤ _
    dsimp only [first] at pay
    omega

end Erdos561.FitBdryDegreeBounds.Multiple
