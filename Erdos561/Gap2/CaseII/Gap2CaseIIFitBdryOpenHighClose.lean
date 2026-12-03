module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLastFour
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHighMixed

public section
open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- The four highest layers together cover the cost of a maximal component
in either orientation. -/
theorem fitBdry_high_last_layers {c : CaseIICtx} {j ℓ : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    (large : 53≤c.D) (lo : ℓ≤c.D-3) :
    max w.w_star (2*w.b_star-2) ≤ c.Bonus+∑ h ∈ Icc ℓ c.D, fitBdrySplitSlack c h := by
  let T := Icc (c.D-3) c.D
  have per (h : ℕ) (hh : h∈T) : max w.w_star (2*w.b_star-2) ≤ 4*fitBdrySplitSlack c h+c.Bonus := by
    have hi := (mem_Icc.mp hh).1
    obtain endpoint | ⟨A,B,U,V,mem,u,v,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=h) (by omega)
    · have paid := fitBdry_high_pure_saving top w (by omega) (h:=h-1) (by omega)
      have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
      have b := top.hbdry_bonus _ w.hK
      have cap := top.hbdry3 _ w.hK
      have card := (c.hcomp _ w.hK).hge
      rw [w.hK_card] at card
      change w.b_star≤c.Bonus at b
      change 3*w.b_star≤c.D-1 at cap
      omega
    · have paid := fitBdry_high_mixed_saving top w maximal large (by omega : c.D≤h+3) eq u v mem red blue width
      have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=U-1) (b:=V-1) (by omega)
      omega
  have total := sum_le_sum per
  have count : T.card=4 := by simp only [T,Nat.card_Icc]; omega
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul,count] at total
  have sub : T ⊆ Icc ℓ c.D := fun h hh => mem_Icc.mpr ⟨lo.trans (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩
  have le := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  omega

theorem fitBdry_high_double_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (large : 53≤c.D) : c.Goal := by
  apply fitBdry_double_split_budget top w v o p
  have left := fitBdry_high_last_layers top w o.hK_max large (by omega : 2≤c.D-3)
  have right := fitBdry_high_last_layers top.swap v p.hK_max large (by change 2≤c.D-3; omega)
  simp only [fitBdry_split_slack_swap] at right
  change max v.w_star (2*v.b_star-2) ≤ c.Bonus+∑ h∈Icc 2 c.D, fitBdrySplitSlack c h at right
  omega

theorem fitBdry_high_blue_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v≠1)
    (hit : gap2Q w.w_star w.b_star 2<countGe w.b' 2) (large : 53≤c.D) : c.Goal := by
  apply fitBdry_blue_split_budget top w o hno hit
  have paid := fitBdry_high_last_layers top w o.hK_max large (by omega : 3≤c.D-3)
  omega

end Erdos561
