module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalPair

/-! # Four terminal rows in degrees fourteen through eighteen -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds

@[expose] def rho14 : ℕ → ℕ
  | 0 => 231
  | 1 => 326
  | 2 => 405
  | _ => 475
@[expose] def fine14 : ℕ → ℕ
  | 0 => 17
  | 1 => 23
  | 2 => 34
  | _ => 39
@[expose] def p14 : ℕ → ℕ
  | 0 => 7
  | 1 => 11
  | 2 => 13
  | _ => 16
@[expose] def pure14 (r W Y b z s : ℕ) : Prop :=
    1000*(W+Y) ≤ 1000*s+rho14 r*(2*W+2*Y+2)+fine14 r*(b+z)
@[expose] def mixed14 (r W Y b z s : ℕ) : Prop :=
    (14-r)*(W+Y)+3*(14-r) ≤ 3*(14-r)*s+6*W+(14-r)*(b+z+2)+18
theorem rate14 {r k : ℕ} (hr : r≤3) (hk : k∈Icc 10 14) :
    1000*(p14 r*40^k+(40-p14 r)*∑ i∈range (r+1), k.choose i*((p14 r)^i*(40-p14 r)^(k-i)))
    ≤ (rho14 r+fine14 r*(14-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases r <;> interval_cases k <;> decide

private theorem partBound14 {r q w z : ℕ} (hr : r≤3) (bz : z≤5)
    (bound : 1000*q≤rho14 r*(2*w+1)+fine14 r*z) : q≤w := by
  interval_cases r <;> norm_num [rho14,fine14] at bound <;> omega
theorem pure_row_pair14 {c : CaseIICtx} {j h row : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 14≤c.D) (small : c.D≤18) (hr : row≤3) (enough : c.D≤(h-1)+(row+1))
    (endpoint : layerW c.F h≤tauAB c.G (h-1) 0) :
    pure14 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c h) := by
  exact pure_row_pair (p:=p14 row) (cap:=14) (low:=10)
    w L lm ne large (by omega) (by decide) (by decide) (by decide)
    (by interval_cases row <;> decide) (rate14 hr) (fun bz => partBound14 hr bz)
    enough endpoint

theorem mixed_row_pair14 {c : CaseIICtx} {j h u v row : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 14 ≤ c.D) (small : c.D≤18) (hr : row≤3) (high : c.D ≤ h+row) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    mixed14 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c h) :=
  mixed_row_pair (m:=14-row) w maximal L lm ne (by omega) (by omega)
    (by omega) (by omega) (by omega) eq hu hv mem red blue width


theorem four_paid14 {W Y b z D B U V X T : ℕ} (lo : 14≤D) (hi : D≤18)
    (wb : 3*b<D) (yb : 3*z<D) (_ws : D≤2*W) (ys : D≤2*Y) (_ord : Y≤W)
    (_bB : b≤B) (zB : z≤B) (bR : (D-b)/2≤B) (zR : (D-z)/2≤B)
    (top : W<Y+U)
    (row0 : pure14 0 W Y b z U ∨ mixed14 0 W Y b z U)
    (row1 : pure14 1 W Y b z V ∨ mixed14 1 W Y b z V)
    (row2 : pure14 2 W Y b z X ∨ mixed14 2 W Y b z X)
    (row3 : pure14 3 W Y b z T ∨ mixed14 3 W Y b z T)
    : W ≤ B+U+V+X+T+1 := by
  have b5 : b≤5 := by omega
  have z5 : z≤5 := by omega
  have y7 : 7≤Y := by omega
  have br : D≤2*B+b+1 := by omega
  have zr : D≤2*B+z+1 := by omega
  have tt : W+1≤Y+U := top
  norm_num [pure14,mixed14,rho14,fine14] at row0 row1 row2 row3
  rcases row0 with a|a <;> rcases row1 with e|e <;>
    rcases row2 with f|f <;> rcases row3 with i|i <;>
    linarith only [a,e,f,i,b5,z5,y7,br,zr,lo,hi,wb,yb,_ws,ys,_ord,_bB,zB,tt,
      Nat.zero_le U,Nat.zero_le V,Nat.zero_le X,Nat.zero_le T,Nat.zero_le W,Nat.zero_le Y,
      Nat.zero_le b,Nat.zero_le z,Nat.zero_le B]

theorem four_rows_with_complement {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (many : 2≤c.Ks.length)
    (large : 14≤c.D) (small : c.D≤18) (fail : ¬c.Goal) :
    max w.w_star (2*w.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 := by
  have paid := four_terminal_rows top w o many fail (fun L r => pure14 r w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-r)) ∨
      mixed14 r w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-r)))
    (a:=1) (b:=1) (fun L ls ne r hr => by
    let h:=c.D-r
    obtain endpoint|⟨A,B,U,V,mem,u,v,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=h) (by try dsimp [h]; omega)
    · exact .inl (pure_row_pair14 top w L ls ne large small hr (by omega) endpoint)
    · exact .inr (mixed_row_pair14 top w o.hK_max L ls ne large small hr (by omega) eq u v mem red blue width)) (fun L ls bs bl ws ys ord parityStar parityL wB yB reserveStar reserveL enough row => by
    have cost := four_paid14 large small bs bl (by omega) (by omega) (by omega) wB yB reserveStar
      reserveL enough
      (row 0 (by decide)) (row 1 (by decide)) (row 2 (by decide)) (row 3 (by decide))
    omega)
  have bd := (c.hK_bounds w.hK).1
  change 3*w.b_star<c.D at bd
  have card := (c.hK_bounds w.hK).2.2.2
  change c.D≤2*w.w_star at card
  omega

theorem multi_fourteen {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 2≤c.Ks.length) (large : 14≤c.D) (small : c.D≤18) : c.Goal := by
  by_contra fail
  have left:=four_rows_with_complement top w o many large small fail
  have right:=four_rows_with_complement top.swap v p many large small (fun win => fail ((c.swap_goal_iff).mp win))
  simp only [fitBdry_split_slack_swap] at right
  change max v.w_star (2*v.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 at right
  apply fail (fitBdry_double_split_budget top w v o p ?_)
  omega

end Erdos561.FitBdryDegreeBounds
