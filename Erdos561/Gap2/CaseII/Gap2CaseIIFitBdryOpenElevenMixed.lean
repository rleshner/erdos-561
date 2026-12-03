module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHighMixed
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositeBudget
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

/-- At degree eleven, three component discounts bound the penultimate split
slack, apart from the smaller capacity of the crossing component. -/
theorem fitBdry_eleven_mixed_pen {c : CaseIICtx} {j u v : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (A B : Finset (Fin c.N)) (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (degree : c.D=11) (hu : 2≤u) (hv : 2≤v) (split : u+v=11)
    {L R : List ℕ} (src : (L,R)∈c.F) (red : 1≤countGe L u) (blue : 1≤countGe R v)
    (width : layerW c.F 10=countGe L u+countGe R v-1) :
    let d := if min u v=2 then 2 else 3
    let gain (K : Finset (Fin c.N)) := K.card/2-gap2Q (K.card/2) (bdryDef c.G c.D K) d
    gain w.K_star+gain A+gain B ≤ fitBdrySplitSlack c 10 +
      (2*w.w_star+4)/(if min u v=2 then 10 else 6) := by
  classical
  intro d gain
  let f := if min u v=2 then 10 else 6
  let e := (2*w.w_star+4)/f
  let num (K : Finset (Fin c.N)) := K.card+bdryDef c.G c.D K
  let cap (K : Finset (Fin c.N)) := max (num K/(u+1)) (num K/(v+1))
  have cols : d≤u ∧ d≤v := by dsimp only [d];split_ifs <;> omega
  have large : f≤u+1 ∨ f≤v+1 := by dsimp only [f];split_ifs <;> omega
  have ov K (mem : K∈c.Ks) : min (num K/(u+1)) (num K/(v+1)) ≤ e+1 := by
    have maxK := o.hK_max K mem
    have bd := top.hbdry3 K mem
    rw [w.hK_card] at maxK
    have size : num K≤2*w.w_star+4 := by dsimp only [num];omega
    have bound : num K/f≤e := Nat.div_le_div_right size
    have pos : 0<f := by dsimp only [f];split_ifs <;> decide
    rcases large with h|h
    · exact (min_le_left ..).trans ((Nat.div_le_div_left h pos).trans (Nat.le_succ_of_le bound))
    exact (min_le_right ..).trans ((Nat.div_le_div_left h pos).trans (Nat.le_succ_of_le bound))
  have raw := fitBdry_component_allocation hu hv src red blue width ov
  change layerW c.F 10+(∑ K∈c.Ks.toFinset,(K.card/2-cap K))≤c.Δ+tauAB c.H (u-1) (v-1)+e at raw
  have discount K (mem : K∈c.Ks.toFinset) : gain K≤K.card/2-cap K := by
    apply Nat.sub_le_sub_left
    have odd := c.hodd K (List.mem_toFinset.mp mem)
    change max (num K/(u+1)) (num K/(v+1)) ≤ (2*(K.card/2)+1+bdryDef c.G c.D K)/(d+1)
    rw [←odd]
    exact max_le (Nat.div_le_div_left (by omega) (by omega)) (Nat.div_le_div_left (by omega) (by omega))
  let S := c.Ks.toFinset
  have aa := mem_erase.mp a
  have bb := mem_erase.mp b
  have bx := mem_erase.mp bb.2
  have sub : {B,A,w.K_star}⊆S := insert_subset bx.2 (insert_subset aa.2 (singleton_subset_iff.mpr (List.mem_toFinset.mpr w.hK)))
  have lower := sum_le_sum_of_subset_of_nonneg (f:=gain) sub (fun _ _ _=>Nat.zero_le _)
  simp only [sum_insert (show B∉{A,w.K_star} by simp [bb.1,bx.1]),
    sum_insert (show A∉{w.K_star} by simpa using aa.1),sum_singleton] at lower
  have total := sum_le_sum (s:=S) discount
  have slack := fitBdry_split_slack (c:=c) (h:=10) (a:=u-1) (b:=v-1) (by omega)
  change _≤fitBdrySplitSlack c 10+e
  change _≤∑ K∈S,(K.card/2-cap K) at total
  change layerW c.F 10+(∑ K∈S,(K.card/2-cap K))≤_ at raw
  omega

end Erdos561
