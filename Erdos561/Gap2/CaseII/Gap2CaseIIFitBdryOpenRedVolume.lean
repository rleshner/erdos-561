module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetRed
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree

public section

open Finset SimpleGraph

namespace Erdos561

/-- At height three the quarter-capacity bound removes at most two thirds
of the total red matching capacity, including integer rounding in each component. -/
theorem fitBdry_open_red_quarters {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) :
    3*(∑ K ∈ w.Ks₁, (K.card+bdryDef c.G c.D K)/4) ≤ 2*w.W₁ := by
  change _ ≤ 2*(∑ K ∈ w.Ks₁, K.card/2)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro K hK
  have hm := List.mem_toFinset.mp (mem_of_mem_erase (w.hKs₁ hK))
  have q := Nat.mul_div_le (K.card+bdryDef c.G c.D K) 4
  have b := c.hK_bounds hm
  by_contra! gt
  linarith only [q,c.hodd K hm,b.1,b.2.2.2,gt]

/-- At a pure uncovered anchor, any retained red forest in a residual
Ramsey pair fits after removing the anchor deficiency from the distinguished component. -/
theorem fitBdry_open_retained_volume {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) {G : SimpleGraph (Fin c.N)} {A : List ℕ}
    (ha : IsValidSeq A) (arr : Arrows G (starForestL A) (starForestL w.b'))
    (del : delIntEdges G w.K_star=c.H) :
    excessSum A+2*A.length ≤ w.K_star.card-(w.w_star+1-w.a'.length) := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have ht : C ≤ w.K_star.card := by
    linarith only [Nat.sub_add_cancel (Nat.le_succ_of_le hs),w.hK_card,isValidSeq_length_pos w.ha',Nat.zero_le w.w_star]
  by_contra! large
  have bound := fitBdry_open_red_volume_blue ha w.hb' arr w.K_star w.hh_bounds.1 ht large
  rw [del] at bound
  have width := (fitBdry_open_multi_anchor_bound w hs o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le).1
  exact o.hnotZO ⟨0,j-1,Nat.zero_add _,Or.inl rfl,by change countGe w.b' j ≤ C+_ at bound; linarith only [bound,width]⟩

/-- Any residual red forest at least as long as the fitting list has excess
strictly below the anchor deficiency. -/
theorem fitBdry_open_retained_excess {c : CaseIICtx} {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    {G : SimpleGraph (Fin c.N)} {A : List ℕ} (ha : IsValidSeq A)
    (arr : Arrows G (starForestL A) (starForestL w.b')) (del : delIntEdges G w.K_star=c.H)
    (len : w.a'.length ≤ A.length) : excessSum A < w.w_star+1-w.a'.length := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have ce : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have cut : C ≤ w.K_star.card := by linarith only [ce,w.hK_card,isValidSeq_length_pos w.ha',Nat.zero_le w.w_star]
  have volume := fitBdry_open_retained_volume w o ha arr del
  change excessSum A+2*A.length ≤ w.K_star.card-C at volume
  change excessSum A < C
  linarith only [volume,Nat.sub_add_cancel cut,w.hK_card,ce,len]

/-- The short red list has enough length to rule out an opposing red
component mass of this size at a high pure anchor. -/
theorem fitBdry_open_mass_shortfall {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4<3*countGe w.b' 2)
    (bound : w.W₁ < 2*(w.w_star+1-w.a'.length)) : w.W₁ < w.a'.length := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have ce : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  obtain ⟨hj,pack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have size := (fitBdry_open_multi_anchor_bound w hs o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le).1
  have width : c.Δ < layerW c.F j := Nat.lt_of_not_ge (fun le =>
    o.hnotZO ⟨0,j-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have tall : C+1 ≤ countGe w.b' j := by linarith only [width,size]
  change w.W₁ < 2*C at bound
  linarith only [(Nat.mul_le_mul hj tall).trans pack,ce,bound]

end Erdos561
