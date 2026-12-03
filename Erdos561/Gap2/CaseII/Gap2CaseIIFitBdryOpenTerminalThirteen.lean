module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalPair
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLatestCharge

/-! # Four terminal rows in degree thirteen -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds

@[expose] def rho13 : ℕ → ℕ
  | 0 => 243
  | 1 => 341
  | 2 => 424
  | _ => 500
@[expose] def fine13 : ℕ → ℕ
  | 0 => 20
  | 1 => 28
  | 2 => 37
  | _ => 43
@[expose] def p13 : ℕ → ℕ
  | 0 => 7
  | 1 => 11
  | 2 => 14
  | _ => 17
@[expose] def pure13 (r W Y b z s : ℕ) : Prop :=
    1000*(W+Y) ≤ 1000*s+rho13 r*(2*W+2*Y+2)+fine13 r*(b+z)
@[expose] def mixed13 (r W Y b z s : ℕ) : Prop :=
    (13-r)*(W+Y)+3*(13-r) ≤ 3*(13-r)*s+6*W+(13-r)*(b+z+2)+18
theorem rate13 {r k : ℕ} (hr : r≤2) (hk : k∈Icc 9 13) :
    1000*(p13 r*40^k+(40-p13 r)*∑ i∈range (r+1), k.choose i*((p13 r)^i*(40-p13 r)^(k-i)))
    ≤ (rho13 r+fine13 r*(13-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases r <;> interval_cases k <;> decide

private theorem partBound13 {r q w z : ℕ} (hr : r≤3) (bz : z≤5)
    (bound : 1000*q≤rho13 r*(2*w+1)+fine13 r*z) : q≤w := by
  interval_cases r <;> norm_num [rho13,fine13] at bound <;> omega
theorem pure_row_pair13 {c : CaseIICtx} {j h row : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 13≤c.D) (small : c.D≤13) (hr : row≤3) (enough : c.D≤(h-1)+(row+1))
    (endpoint : layerW c.F h≤tauAB c.G (h-1) 0) :
    pure13 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c h) := by
  by_cases full : row≤2
  swap
  · have e : row=3 := by omega
    rw [e]
    simp only [pure13,rho13,fine13]
    omega
  exact pure_row_pair (p:=p13 row) (cap:=13) (low:=9)
    w L lm ne large (by omega) (by decide) (by decide) (by decide)
    (by interval_cases row <;> decide) (rate13 full) (fun bz => partBound13 hr bz)
    enough endpoint

theorem mixed_row_pair13 {c : CaseIICtx} {j h u v row : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 13 ≤ c.D) (small : c.D≤13) (hr : row≤3) (high : c.D ≤ h+row) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    mixed13 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c h) :=
  mixed_row_pair (m:=13-row) w maximal L lm ne (by omega) (by omega)
    (by omega) (by omega) (by omega) eq hu hv mem red blue width


theorem four_paid13 {W Y b z D B U V X T : ℕ} (lo : 13≤D) (hi : D≤13)
    (wb : 3*b<D) (yb : 3*z<D) (_ws : D≤2*W) (ys : D≤2*Y) (_ord : Y≤W)
    (_bB : b≤B) (_zB : z≤B) (bR : (D-b)/2≤B) (zR : (D-z)/2≤B)
    (top : W<Y+U)
    (row0 : pure13 0 W Y b z U ∨ mixed13 0 W Y b z U)
    (row1 : pure13 1 W Y b z V ∨ mixed13 1 W Y b z V)
    (row2 : pure13 2 W Y b z X ∨ mixed13 2 W Y b z X)
    (row3 : pure13 3 W Y b z T ∨ mixed13 3 W Y b z T)
    : 15*W ≤ 16*(B+U+V+X+T)+15 := by
  have b5 : b≤4 := by omega
  have z5 : z≤4 := by omega
  have y7 : 7≤Y := by omega
  have br : D≤2*B+b+1 := by omega
  have zr : D≤2*B+z+1 := by omega
  have tt : W+1≤Y+U := top
  norm_num [pure13,mixed13,rho13,fine13] at row0 row1 row2 row3
  rcases row0 with a|a <;> rcases row1 with e|e <;>
    rcases row2 with f|f <;> rcases row3 with i|i <;>
    linarith only [a,e,f,i,b5,z5,y7,br,zr,lo,hi,wb,yb,_ws,ys,_ord,_bB,_zB,tt,
      Nat.zero_le U,Nat.zero_le V,Nat.zero_le X,Nat.zero_le T,Nat.zero_le W,Nat.zero_le Y,
      Nat.zero_le b,Nat.zero_le z,Nat.zero_le B]

theorem fixed_fee13 {W B r : ℕ} (larg : 2≤r) (small : r≤8)
    (cost : 15*W≤16*B+15) : Multiple.latestCharge W r≤B := by
  suffices total : 16*Multiple.latestCharge W r ≤ 15*W by omega
  interval_cases r
  · unfold Multiple.latestCharge
    rw [show Icc 2 (2-1) = (∅:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 2, Nat.zero_le W]
  · unfold Multiple.latestCharge
    rw [show Icc 2 (3-1) = ({2}:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 3, Nat.mul_div_le W 4, Nat.zero_le W]
  · unfold Multiple.latestCharge
    rw [show Icc 2 (4-1) = ({2,3}:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 4, Nat.mul_div_le W 6, Nat.zero_le W]
  · unfold Multiple.latestCharge
    rw [show Icc 2 (5-1) = ({2,3,4}:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 4, Nat.mul_div_le W 5, Nat.mul_div_le W 6, Nat.mul_div_le W 8, Nat.zero_le W]
  · unfold Multiple.latestCharge
    rw [show Icc 2 (6-1) = ({2,3,4,5}:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 4, Nat.mul_div_le W 6, Nat.mul_div_le W 8, Nat.mul_div_le W 10, Nat.zero_le W]
  · unfold Multiple.latestCharge
    rw [show Icc 2 (7-1) = ({2,3,4,5,6}:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 4, Nat.mul_div_le W 6, Nat.mul_div_le W 7, Nat.mul_div_le W 8, Nat.mul_div_le W 10, Nat.mul_div_le W 12, Nat.zero_le W]
  · unfold Multiple.latestCharge
    rw [show Icc 2 (8-1) = ({2,3,4,5,6,7}:Finset ℕ) by decide]
    simp; linarith only [Nat.mul_div_le W 4, Nat.mul_div_le W 6, Nat.mul_div_le W 8, Nat.mul_div_le W 10, Nat.mul_div_le W 12, Nat.mul_div_le W 14, Nat.zero_le W]

theorem four_rows_paid_13 {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (many : 2≤c.Ks.length)
    (large : 13≤c.D) (small : c.D≤13) (fail : ¬c.Goal) :
    15*w.w_star ≤ 16*(c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h))+15 := by
  have paid := four_terminal_rows top w o many fail (fun L r => pure13 r w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-r)) ∨
      mixed13 r w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-r)))
    (a:=15) (b:=16) (fun L ls ne r hr => by
    let h:=c.D-r
    obtain endpoint|⟨A,B,U,V,mem,u,v,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=h) (by try dsimp [h]; omega)
    · exact .inl (pure_row_pair13 top w L ls ne large small hr (by omega) endpoint)
    · exact .inr (mixed_row_pair13 top w o.hK_max L ls ne large small hr (by omega) eq u v mem red blue width)) (fun L ls bs bl ws ys ord parityStar parityL wB yB reserveStar reserveL enough row => by
    have cost := four_paid13 large small bs bl (by omega) (by omega) (by omega) wB yB reserveStar
      reserveL enough
      (row 0 (by decide)) (row 1 (by decide)) (row 2 (by decide)) (row 3 (by decide))
    omega)
  omega

theorem multi_13 {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 2≤c.Ks.length) (deg : c.D=13) : c.Goal := by
  by_contra fail
  have paid := four_rows_paid_13 top w o many (by omega) (by omega) fail
  apply fail (Multiple.double_latest_matching top w v o p (by omega) ?_)
  intro r hi
  have w3 := (c.hK_bounds w.hK).1
  have v3 := (c.hK_bounds v.hK).1
  change 3*w.b_star<c.D at w3
  change 3*v.b_star<c.D at v3
  have wp := (c.hcomp _ w.hK).hb_par
  have vp := (c.hcomp _ v.hK).hb_par
  change (c.D-w.b_star)%2=0 at wp
  change (c.D-v.b_star)%2=0 at vp
  obtain ⟨lo,high⟩ := mem_Icc.mp hi
  exact fixed_fee13 lo (by omega) paid

end Erdos561.FitBdryDegreeBounds
