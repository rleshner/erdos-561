module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalPair
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLatestCharge

/-! # Four terminal rows in degrees twelve and thirteen -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds

@[expose] def rho12 : ℕ → ℕ
  | 0 => 255
  | 1 => 360
  | 2 => 446
  | _ => 500
@[expose] def fine12 : ℕ → ℕ
  | 0 => 18
  | 1 => 26
  | 2 => 36
  | _ => 42
@[expose] def p12 : ℕ → ℕ
  | 0 => 8
  | 1 => 12
  | 2 => 15
  | _ => 18
@[expose] def pure12 (r W Y b z s : ℕ) : Prop :=
    1000*(W+Y) ≤ 1000*s+rho12 r*(2*W+2*Y+2)+fine12 r*(b+z)
theorem rate12 {r k : ℕ} (hr : r≤2) (hk : k∈Icc 9 12) :
    1000*(p12 r*40^k+(40-p12 r)*∑ i∈range (r+1), k.choose i*((p12 r)^i*(40-p12 r)^(k-i)))
    ≤ (rho12 r+fine12 r*(12-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases r <;> interval_cases k <;> decide

private theorem partBound12 {r q w z : ℕ} (hr : r≤3) (bz : z≤5)
    (bound : 1000*q≤rho12 r*(2*w+1)+fine12 r*z) : q≤w := by
  interval_cases r <;> norm_num [rho12,fine12] at bound <;> omega

private def mixedRow (D row W Y b z slack : ℕ) : Prop :=
  let h := D-row
  h*(W+Y)+3*h ≤ 3*h*slack+6*W+h*(b+z+2)+18

/-- Both degrees use the degree-twelve cover for pure rows. For a mixed row the
denominator is the actual height, including the extra unit in degree thirteen. -/
private theorem terminal_row {c : CaseIICtx} {j row : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (lo : 12≤c.D) (hi : c.D≤13) (hr : row≤3) :
    pure12 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-row)) ∨
    mixedRow c.D row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-row)) := by
  let h := c.D-row
  obtain endpoint | ⟨A,B,u,v,mem,hu,hv,eq,red,blue,_,width⟩ :=
    fitBdry_width_endpoint_or_interior top (h:=h) (by dsimp [h]; omega)
  · left
    by_cases full : row≤2
    · exact pure_row_pair (p:=p12 row) (cap:=12) (low:=9) w L lm ne lo (by omega)
        (by decide) (by decide) (by decide) (by interval_cases row <;> decide) (rate12 full)
        (fun bz => partBound12 hr bz) (by omega) endpoint
    · rw [show row=3 by omega]
      simp only [pure12,rho12,fine12]
      omega
  · right
    exact mixed_row_pair (m:=h) w o.hK_max L lm ne lo (by omega)
      (by dsimp [h]; omega) (by dsimp [h]; omega) le_rfl eq hu hv mem red blue width

/-- The largest normalized matching charge is 729/840 through height seven
and 774/840 through height eight. -/
private def feeWeight (D : ℕ) : ℕ := if D=12 then 729 else 774

private theorem four_rows_pay {W Y b z D B U V X T : ℕ} (lo : 12≤D) (hi : D≤13)
    (wb : 3*b<D) (yb : 3*z<D) (ys : D≤2*Y)
    (pb : (D-b)%2=0) (pz : (D-z)%2=0) (bR : (D-b)/2≤B) (zR : (D-z)/2≤B)
    (top : W<Y+U)
    (row0 : pure12 0 W Y b z U ∨ mixedRow D 0 W Y b z U)
    (row1 : pure12 1 W Y b z V ∨ mixedRow D 1 W Y b z V)
    (row2 : pure12 2 W Y b z X ∨ mixedRow D 2 W Y b z X)
    (row3 : pure12 3 W Y b z T ∨ mixedRow D 3 W Y b z T)
    : feeWeight D*W ≤ 840*(B+U+V+X+T)+feeWeight D := by
  have br : D≤2*B+b := by omega
  have zr : D≤2*B+z := by omega
  have tt : W+1≤Y+U := top
  interval_cases D
  all_goals
    have bnd : b≤3 := by omega
    have znd : z≤3 := by omega
    have y6 : 6≤Y := by omega
    norm_num [feeWeight,pure12,mixedRow,rho12,fine12] at row0 row1 row2 row3 ⊢
    rcases row0 with a|a <;> rcases row1 with e|e <;>
      rcases row2 with f|f <;> rcases row3 with i|i <;>
      linarith only [a,e,f,i,bnd,znd,y6,br,zr,wb,yb,ys,tt,
        Nat.zero_le U,Nat.zero_le V,Nat.zero_le X,Nat.zero_le T,Nat.zero_le W,Nat.zero_le Y,
        Nat.zero_le b,Nat.zero_le z,Nat.zero_le B]
private theorem latest_charge_scaled (W r : ℕ) (lo : 2≤r) (hi : r≤8) :
    840 * Multiple.latestCharge W r ≤ (840/r + ∑ h ∈ Icc 2 (r-1), 840/(2*h))*W := by
  have term (d : ℕ) (divides : d ∣ 840) : 840 * (W/d) ≤ (840/d)*W := by
    calc 840 * (W/d) = (840/d)*(d*(W/d)) := by rw [←Nat.mul_assoc, Nat.div_mul_cancel divides]
         _ ≤ (840/d)*W := Nat.mul_le_mul_left _ (Nat.mul_div_le W d)
  unfold Multiple.latestCharge
  rw [Nat.mul_add,Nat.add_mul,Finset.mul_sum,Finset.sum_mul]
  apply Nat.add_le_add (term r (by interval_cases r <;> decide))
  apply sum_le_sum
  intro h hh
  obtain ⟨lower,upper⟩ := mem_Icc.mp hh
  have bound : h≤7 := by omega
  exact term _ (by interval_cases h <;> decide)

private theorem fee_paid {W B D r : ℕ} (lo : 12≤D) (hi : D≤13) (lower : 2≤r) (upper : r≤D-5)
    (paid : feeWeight D*W ≤ 840*B+feeWeight D) : Multiple.latestCharge W r ≤ B := by
  have coeff : 840/r + ∑ h ∈ Icc 2 (r-1), 840/(2*h) ≤ feeWeight D := by
    interval_cases D <;> interval_cases r <;> decide
  have fee := (latest_charge_scaled W r lower (by omega)).trans (Nat.mul_le_mul_right W coeff)
  have : feeWeight D < 840 := by simp only [feeWeight]; split <;> decide
  omega

/-- In degrees twelve and thirteen, four terminal rows cover the matching cost
at every possible height of the last unpaid layer. -/
theorem multi_twelve_thirteen {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 2≤c.Ks.length) (lo : 12≤c.D) (hi : c.D≤13) : c.Goal := by
  by_contra fail
  have paid := four_terminal_rows top w o many fail _ (a:=feeWeight c.D) (b:=840)
    (fun L lm ne r hr => terminal_row top w o L lm ne lo hi hr)
    (fun L _ wb yb _ ys _ pb pz _ _ bR zR topRow rows =>
      four_rows_pay lo hi wb yb ys pb pz bR zR topRow
        (rows 0 (by decide)) (rows 1 (by decide)) (rows 2 (by decide)) (rows 3 (by decide)))
  apply fail (Multiple.double_latest_matching top w v o p (by omega) ?_)
  intro r hr
  have wb : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have vb : 3*v.b_star<c.D := (c.hK_bounds v.hK).1
  obtain ⟨lower,upper⟩ := mem_Icc.mp hr
  exact fee_paid lo hi lower (by omega) paid

end Erdos561.FitBdryDegreeBounds
