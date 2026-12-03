module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenElevenBounds
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenElevenPure
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenElevenMixed
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenElevenAccounts
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSublist
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectivePair

public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private theorem eleven_cap_sum {c : CaseIICtx} {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) :
    (P.map (fun K => gap2Q (K.card/2) (bdryDef c.G c.D K) 2)).sum≤prefixMass P := by
  induction P with
  | nil => simp [prefixMass]
  | cons K P ih =>
    have bound := c.hK_bounds (sub.subset (List.mem_cons_self ..))
    have cost : gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤K.card/2 := by
      change (2*(K.card/2)+1+bdryDef c.G c.D K)/3≤K.card/2
      omega
    exact Nat.add_le_add cost (ih ((List.sublist_cons_self ..).trans sub))

private theorem eleven_gain {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (degree : c.D=11) (d : ℕ) :
    K.card/2-(2*(K.card/2)+4)/(d+1) ≤ K.card/2-gap2Q (K.card/2) (bdryDef c.G c.D K) d := by
  have bd := top.hbdry3 K mem
  unfold gap2Q
  exact Nat.sub_le_sub_left (Nat.div_le_div_right (by omega)) _

/-- The penultimate layer finances either the terminal component caps or a
partial extraction that leaves the two largest components in the graph. -/
theorem fitBdry_double_eleven_many {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 3≤c.Ks.length) (degree : c.D=11) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have len : c.Ks.length=R.length+1 := first.length_eq
  have ne : R≠[] := by intro e; simp [e] at len; omega
  obtain ⟨A,a,maxA⟩ := exists_max_mem R ne (fun K=>K.card/2)
  let P := R.erase A
  have second := List.perm_cons_erase a
  have lenP : R.length=P.length+1 := second.length_eq
  have dne : P≠[] := by intro e; simp [e] at lenP; omega
  obtain ⟨B,b,maxB⟩ := exists_max_mem P dne (fun K=>K.card/2)
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
  have a' := subR.subset a
  have b' := subP.subset b
  have maxw : A.card/2≤w.w_star := Nat.div_le_div_right (o.hK_max _ a')
  have mk := maxA B (List.mem_of_mem_erase b)
  have mass1 : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun K => K.card/2)).sum_eq
  have mass2 : prefixMass R=A.card/2+prefixMass P := (second.map (fun K => K.card/2)).sum_eq
  have all : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have third := List.perm_cons_erase b
  have mass3 : prefixMass P=B.card/2+prefixMass (P.erase B) := (third.map (fun K=>K.card/2)).sum_eq
  let cap (K : Finset (Fin c.N)) := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have csum : (P.map cap).sum=cap B+((P.erase B).map cap).sum := (third.map cap).sum_eq
  have tail := eleven_cap_sum (P:=P.erase B) ((List.erase_sublist ..).trans subP)
  change ((P.erase B).map cap).sum≤_ at tail
  obtain ⟨credit,_,budget⟩ := fitBdry_eleven_accounts top w v o p a many degree fail
  change c.need≤prefixCredit c.G c.D P+2 at credit
  change prefixMass P+A.card/2+fitBdrySplitSlack c 10+8≤layerW c.F 11 at budget
  by_cases pays : c.need+(P.map cap).sum+5≤prefixCredit c.G c.D P+prefixMass P
  · apply fail (fitBdry_double_sublist_mixed_close top w v o p subP dne maxB (by omega) many ?_)
    simpa only [cap,degree,show Nat.log 2 (11-1)=3 by decide,Nat.add_assoc] using pays
  have bcap : cap B≤(2*(B.card/2)+4)/3 := by
    have := top.hbdry3 B b'
    change (2*(B.card/2)+1+bdryDef c.G c.D B)/3≤_
    omega
  have narrow : B.card/2≤(2*(B.card/2)+4)/3+6 := by omega
  have rf {K} (h : K∈R) : K∈c.Ks.toFinset.erase w.K_star :=
    mem_erase.mpr ⟨fun eq => c.hnd.not_mem_erase (eq ▸ h),List.mem_toFinset.mpr (subR.subset h)⟩
  have fa := rf a
  have fb : B∈(c.Ks.toFinset.erase w.K_star).erase A :=
    mem_erase.mpr ⟨fun eq => (c.hnd.erase w.K_star).not_mem_erase (eq ▸ b),rf (List.mem_of_mem_erase b)⟩
  have arithmetic := fitBdry_eleven_arithmetic mk maxw (show B.card/2≤prefixMass P by omega) narrow budget
  have acap : cap A≤(2*(A.card/2)+4)/3 := by
    have := top.hbdry3 A a'
    change (2*(A.card/2)+1+bdryDef c.G c.D A)/3≤_
    omega
  have both : 2*((2*(A.card/2)+4)/3)≤layerW c.F 11 ∧
      (2*(A.card/2)+4)/3+prefixMass P+B.card/2≤layerW c.F 11 := by
    apply arithmetic
    obtain pure|⟨L,H,u,v,mem,hu,hv,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=10) (by decide)
    · exact Or.inl (fitBdry_eleven_pure top w fa fb degree pure)
    have mixed := fitBdry_eleven_mixed_pen top w o A B fa fb degree hu hv eq mem red blue width
    have gain (d : ℕ) := Nat.add_le_add (Nat.add_le_add (eleven_gain top w.hK degree d)
      (eleven_gain top a' degree d)) (eleven_gain top b' degree d)
    by_cases low : min u v=2
    · apply Or.inr ∘ Or.inl
      exact (gain 2).trans (by simpa only [if_pos low] using mixed)
    · apply Or.inr ∘ Or.inr
      exact (gain 3).trans (by simpa only [if_neg low] using mixed)
  apply fail (fitBdry_double_selective_tail top w v o p a maxB ?_ ?_)
  · change 2*cap A≤layerW c.F c.D
    rw [degree]
    omega
  · change cap A+prefixMass P+B.card/2≤layerW c.F c.D
    rw [degree]
    omega

end Erdos561
