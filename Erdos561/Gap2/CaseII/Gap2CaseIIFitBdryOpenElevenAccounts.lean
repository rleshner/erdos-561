module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectivePure
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private lemma four_per_component {c : CaseIICtx} {L : List (Finset (Fin c.N))}
    (sub : L.Sublist c.Ks) (deg : c.D=10 ∨ c.D=11) : 4*L.length≤prefixCredit c.G c.D L := by
  let S := L.toFinset
  have per : ∀ K∈S,4≤(c.D-bdryDef c.G c.D K)/2 := by
    intro K h
    have bh := c.hK_bounds (sub.subset (List.mem_toFinset.mp h))
    rcases deg with e|e <;> omega
  have sum := sum_le_sum (s:=S) per
  change (∑ _∈L.toFinset,4) ≤ ∑ K∈L.toFinset,(c.D-bdryDef c.G c.D K)/2 at sum
  rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (c.hnd.sublist sub),
    List.sum_toFinset _ (c.hnd.sublist sub)] at sum
  simpa only [Nat.cast_id,Nat.mul_comm] using sum

/-- With at least three components, the credit outside the two leading ones
already funds the degree-ten terminal width. -/
theorem fitBdry_double_ten_many {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 3≤c.Ks.length) (degree : c.D=10) : c.Goal := by
  apply fitBdry_double_selective_funded top w v o p many (.inr (.inr (.inr ?_)))
  intro K mem
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  have sizes : c.Ks.length=R.length+1 := (List.perm_cons_erase w.hK).length_eq
  have sizes' : R.length=P.length+1 := (List.perm_cons_erase mem).length_eq
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have credit := four_per_component sub (.inl degree)
  have bound := top.hneed_count 2 (fun J h => by have := c.hK_bounds h;omega)
  change c.need≤prefixCredit c.G c.D P
  rcases bound with b|⟨b,_⟩ <;> omega

/-- At degree eleven, the boundary and matching inequalities supply both the
missing credit after two erasures and the last width needed for selective
extraction. -/
theorem fitBdry_eleven_accounts {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (many : 3≤c.Ks.length) (degree : c.D=11) (fail : ¬c.Goal) :
    let P := (c.Ks.erase w.K_star).erase K
    c.need≤prefixCredit c.G c.D P+2 ∧ 6≤c.Bonus ∧
      prefixMass P+K.card/2+fitBdrySplitSlack c 10+8≤layerW c.F 11 := by
  classical
  intro P
  let R := c.Ks.erase w.K_star
  have sizes : c.Ks.length=R.length+1 := (List.perm_cons_erase w.hK).length_eq
  have sizes' : R.length=P.length+1 := (List.perm_cons_erase mem).length_eq
  have first : prefixMass c.Ks=w.w_star+prefixMass R := ((List.perm_cons_erase w.hK).map (fun J=>J.card/2)).sum_eq
  have second : prefixMass R=K.card/2+prefixMass P := ((List.perm_cons_erase mem).map (fun J=>J.card/2)).sum_eq
  have mass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have credit := four_per_component sub (.inr degree)
  have credits := four_per_component (List.Sublist.refl c.Ks) (.inr degree)
  change 4*c.Ks.length≤c.E_const at credits
  have bound := top.hneed_count 3 (fun J h => by have := (c.hK_bounds h).1;omega)
  have ends : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le ((Nat.le_add_right ..).trans c.hneed)
  have nbound : c.need≤3*(c.Ks.length-1) := by rcases bound with b|⟨b,_⟩ <;> omega
  have fund : c.need≤prefixCredit c.G c.D P+2 := by omega
  have bon : 6≤c.Bonus := by omega
  refine ⟨fund,bon,?_⟩
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ=>n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have vb : 3*v.b_star<c.D := (c.hK_bounds v.hK).1
  have wg : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  let I := Icc 2 c.D
  let g := fitBdrySplitSlack c
  have last : 11∈I := mem_Icc.mpr ⟨by decide,by omega⟩
  have pen : 10∈I.erase 11 := mem_erase.mpr ⟨by decide,mem_Icc.mpr ⟨by decide,by omega⟩⟩
  have early := single_le_sum (f:=g) (fun _ _=>Nat.zero_le _) pen
  have whole := sum_erase_add I g last
  have slack := fitBdry_split_slack (c:=c) (h:=11) (a:=0) (b:=10) rfl
  change _≤g 11 at slack
  have unpaid : c.Bonus+g 10+g 11+1<w.w_star := by
    by_contra! bad
    apply fail (fitBdry_double_split_budget top w v o p ?_)
    change _≤2*(c.Bonus+(∑ h∈I,g h)+1)
    omega
  change prefixMass P+K.card/2+g 10+8≤layerW c.F 11
  omega

end Erdos561
