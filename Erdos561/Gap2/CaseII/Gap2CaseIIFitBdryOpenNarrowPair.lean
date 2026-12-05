module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectiveLast
public section
namespace Erdos561
open Finset
open scoped Classical

/-- Let `B` be the larger boundary and `e` its credit. Parity gives `D=2e+B`.
An unpaid matching cut gives lower bounds for the last two rows. If the final
width is too small for two degree-two caps, the degree-three cap pays the fee. -/
private theorem pair_row_budget {B e k P T : ℕ} (lo : 7≤2*e+B) (hi : 2*e+B≤52)
    (bdry : B<e) (size : 2*e+B≤2*k) :
    let n := max 2 B
    let bonus := 2*e-n
    let excess := 2*B-2-k
    let q := (2*k+1+B)/3
    3*k+bonus+1 < 2*P+excess → k+bonus+1<T+excess →
    3*k≤2*P ∧ 2*q≤P ∧ 2*k+B+1<2*T ∧
      (T<2*q → 7+n+(2*k+1+B)/4 ≤ k+e) := by
  dsimp only
  intro pen last
  refine ⟨?_,?_,?_,?_⟩
  · clear last; omega
  · clear last; omega
  · clear pen; omega
  · clear pen; omega

private lemma narrow_local {c : CaseIICtx} {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    {A B : List ℕ} (src : (A,B)∈c.F) {U V : ℕ} (hu : 2≤U) (hv : 2≤V)
    (tall : 8≤U+V)
    (rpos : 1≤countGe A U) (bpos : 1≤countGe B V)
    (smallA : countGe A U≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (smallB : countGe B V≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (large : 2*(K.card/2)+bdryDef c.G c.D K+1 < 2*(countGe A U+countGe B V-1)) :
    countGe A U+countGe B V ≤ gap2Q (K.card/2) (bdryDef c.G c.D K) 3+1+
      tauAB (delIntEdges c.G K) (U-1) (V-1) := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have member : K∈[K] := List.mem_singleton_self _
  have defect := sum_degree_delIntEdgesList_le_bdryDef member (c.hcomp _ mem)
  obtain ⟨va,vb⟩ := c.hF_val _ src
  have payR (g : 3≤U) (hit : gap2Q k b U<countGe A U) := by
    have est := lemma43_q_obstruction va vb (c.hG _ src) member (Ks₁:=∅) (by simp)
      (X:=∅) defect hu (by omega : 1≤V) (by simpa using hit) (by simpa using bpos)
    simpa [delIntEdgesList,deleteVertsEdges_empty] using
      est.trans (Nat.add_le_add_right (Nat.add_le_add_right (gap2Q_anti k b g) 1) _)
  have payB (g : 3≤V) (hit : gap2Q k b V<countGe B V) := by
    have est := lemma43_q_obstruction_symm va vb (c.hG _ src) member (Ks₁:=∅) (by simp)
      (X:=∅) defect (by omega : 1≤U) hv (by simpa using hit) (by simpa using rpos)
    simpa [delIntEdgesList,deleteVertsEdges_empty,Nat.add_comm (countGe B V)] using
      est.trans (Nat.add_le_add_right (Nat.add_le_add_right (gap2Q_anti k b g) 1) _)
  change 2*k+b+1<_ at large
  change countGe A U≤gap2Q k b 2 at smallA
  change countGe B V≤gap2Q k b 2 at smallB
  by_cases u2 : U=2
  · apply payB (by omega)
    have high := gap2Q_anti k b (by omega : 6≤V)
    change countGe A U≤(2*k+1+b)/3 at smallA
    change gap2Q k b V≤(2*k+1+b)/7 at high
    omega
  by_cases v2 : V=2
  · apply payR (by omega)
    have high := gap2Q_anti k b (by omega : 6≤U)
    change countGe B V≤(2*k+1+b)/3 at smallB
    change gap2Q k b U≤(2*k+1+b)/7 at high
    omega
  by_cases enough : gap2Q k b U<countGe A U
  · exact payR (by omega) enough
  apply payB (by omega)
  have left := gap2Q_anti k b (by omega : 3≤U)
  have right := gap2Q_anti k b (by omega : 3≤V)
  change gap2Q k b U≤(2*k+1+b)/4 at left
  change gap2Q k b V≤(2*k+1+b)/4 at right
  omega

private theorem pair_inputs {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (lo : 7≤c.D) (hi : c.D≤52) (two : c.Ks.length=2)
    {K : Finset (Fin c.N)} (one : c.Ks.erase w.K_star=[K]) (fail : ¬c.Goal) :
    let k := K.card/2
    let b := bdryDef c.G c.D K
    2*k≤c.Δ ∧ 3*k≤2*layerW c.F (c.D-1) ∧ 2*gap2Q k b 2≤layerW c.F (c.D-1) ∧
    (2*k+b+1<2*layerW c.F c.D) ∧
    (layerW c.F c.D<2*gap2Q k b 2 →
      Nat.log 2 (c.D-1)+2+c.need+gap2Q k b 3≤k+(c.D-b)/2) := by
  intro k b
  have pair : c.Ks.Perm [w.K_star,K] := one ▸ List.perm_cons_erase w.hK
  have mem : K ∈ c.Ks := pair.mem_iff.mpr (by simp)
  let B := max w.b_star b
  let e := (c.D-B)/2
  have cap (Q) (h : Q ∈ c.Ks) : bdryDef c.G c.D Q ≤ B := by
    have member := pair.mem_iff.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl|rfl
    · exact le_max_left ..
    · exact le_max_right ..
  have bp : (c.D-B)%2=0 ∧ 3*B<c.D := by
    have Dpos := c.hD5
    have h₁ := (c.hcomp _ w.hK).hb_par
    have h₂ := (c.hcomp _ mem).hb_par
    have b₁ := top.hbdry3 _ w.hK
    have b₂ := top.hbdry3 _ mem
    dsimp [B, TrappedWitness.b_star, b]
    omega
  have de : c.D=2*e+B := by dsimp [e]; omega
  have need : c.need≤max 2 B := by
    rcases top.hneed_count (max 1 B) (fun Q h => max_le_max_left _ (cap Q h)) with few|⟨few,_⟩
    · omega
    · simp only [two, Nat.reduceSub, one_mul] at few
      omega
  have weight : c.Δ=w.w_star+k+c.X.card := by
    simpa [CaseIICtx.Δ, TrappedWitness.w_star, k] using
      congrArg (fun z : ℕ => z+c.X.card) (pair.map (fun Q=>Q.card/2)).sum_eq
  have credits : c.E_const=(c.D-w.b_star)/2+(c.D-b)/2 := by
    simpa [CaseIICtx.E_const, TrappedWitness.b_star, b] using
      (pair.map (fun Q=>(c.D-bdryDef c.G c.D Q)/2)).sum_eq
  have wb : w.b_star≤B := le_max_left ..
  have vb : v.b_star≤B := cap _ v.hK
  have bk : b≤B := le_max_right ..
  have funded : 2*e-max 2 B ≤ c.Bonus := by
    rw [CaseIICtx.Bonus,credits]
    dsimp [e]
    clear * - wb bk need
    omega
  have ks : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have same : v.w_star=w.w_star :=
    congrArg (fun z : ℕ=>z/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  let I := Icc 2 c.D
  let g h := c.Δ-layerW c.F h
  have dm : c.D∈I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have pm : c.D-1∈I.erase c.D := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have sums := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) pm
  have total := sum_erase_add I g dm
  have gap : c.Bonus+g (c.D-1)+g c.D+1<max w.w_star (2*B-2) := by
    by_contra! good
    apply fail (fitBdry_double_matching_budget top w v o p ?_)
    change _≤2*(c.Bonus+(∑h∈I,g h)+1)
    omega
  dsimp only [g] at gap
  have mon := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  have dk : c.D ≤ 2*k := (c.hK_bounds mem).2.2.2
  have rows := pair_row_budget (k:=k) (P:=layerW c.F (c.D-1)) (T:=layerW c.F c.D)
    (de ▸ lo) (de ▸ hi) (by omega : B<e) (de ▸ dk)
    (by clear * - gap ks funded weight mon; omega) (by clear * - gap ks funded weight; omega)
  have log := (Nat.log_mono_right (b:=2) (show c.D-1≤51 by omega)).trans (show Nat.log 2 51≤5 by decide)
  dsimp only [gap2Q, e] at rows ⊢
  clear * - rows log need bk ks weight
  omega

/-- At intermediate degrees, a mixed terminal cell either retains its whole
capped width or saves enough on the selected component to pay the peeling fee. -/
theorem fitBdry_double_pair_middle {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (two : c.Ks.length=2) (lo : 7≤c.D) (hi : c.D≤52) :
    c.Goal := by
  by_contra fail
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤c.D) with pure |
      ⟨A,B,U,V,src,hu,hv,eq,rx,by_,_,width⟩
  · exact fail (fitBdry_double_pair_close top w v o p two (Or.inl pure))
  have len : (c.Ks.erase w.K_star).length=1 := by rw [List.length_erase_of_mem w.hK,two]
  obtain ⟨K,one⟩ := List.length_eq_one_iff.mp len
  have mem : K∈c.Ks := List.mem_of_mem_erase (one ▸ List.mem_singleton_self _)
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have price := top.hneed_omit _ w.hK (by omega)
  rw [one] at price
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at price
  obtain ⟨mass,tall,mid,large,narrow⟩ := pair_inputs top w v o p lo hi two one fail
  by_cases hit : q<max (countGe A U) (countGe B V)
  · exact fail (fitBdry_pair_terminal_hit_close top w v o p K mem mass price tall mid src hu hv eq rx by_ width hit)
  have a : countGe A U≤q := by omega
  have y : countGe B V≤q := by omega
  have fund := narrow (by change _<2*q;omega)
  have localBound := narrow_local mem src hu hv (by omega) rx by_ a y (width ▸ large)
  obtain ⟨e,ep,lower⟩ := fitBdry_pair_prefix top w v o p K mem mass tall mid
  apply fail (fitBdry_pair_last_mixed_close top mem ep lower hu hv eq ?_)
  omega

end Erdos561
