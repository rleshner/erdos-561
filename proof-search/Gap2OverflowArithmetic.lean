module

import Std

/-!
This example checks the numerical substitution in §§2 and 4 of `docs/history/PAPER_PROOF_GAP2.md`.
It constructs two actual lists of star degrees and computes all ten maximizing
widths. It checks the opposite fit, overflow, EB1, SI-B, MEGA-2, the displayed
MIRACLE with its overflow term, and failure of the proposed final sum bound.
The last guard records a source matching constraint that this isolated pair fails.
No graph, arrowing, shifted family, or FitBdryRemaining witness is assumed.
-/

namespace FitArithmetic

private def a : List Nat := 8 :: List.replicate 89 1
private def b : List Nat :=
  [4] ++ List.replicate 29 3 ++ List.replicate 72 2 ++ List.replicate 16 1

private def count (l : List Nat) (h : Nat) := (l.filter (fun n => h ≤ n)).length
private def heights (n : Nat) := (List.range n).map (· + 1)
private def w := 100
private def D := 10
private def bonus := 5
private def edges := 222
private def z := w - a.length
private def blueMax := 4
private def excess (l : List Nat) := l.sum - l.length

private def width (h : Nat) : Nat :=
  let uv := (heights 8).flatMap (fun u => (heights blueMax).map (fun v => (u,v)))
  (uv.filter (fun p => p.1 + p.2 = h + 1)).foldl
    (fun mx p => max mx (count a p.1 + count b p.2 - 1)) 0

private def widths := (heights D).map width
private def us := [1,1,1,4,5,6,7,8,8,8]
private def vs := [1,2,3,1,1,1,1,1,2,3]
private def mult (choices : List Nat) (k : Nat) := (choices.filter (· ≤ k)).length - k
private def ma := ((heights 8).map (mult us)).foldl max 0
private def mb := ((heights blueMax).map (mult vs)).foldl max 0
private def bad := ((heights blueMax).filter (fun j => mult vs j ≠ mb)).foldl
  (fun s j => s + (count b j - count b (j+1))) 0

#guard (heights 8).map (count a) = [90,1,1,1,1,1,1,1]
#guard (heights blueMax).map (count b) = [118,102,30,1]
#guard a.sum + a.length ≤ 2*w+1 ∧ w < b.length
#guard 3*count b 3 ≤ w ∧ count a 2 + 2 ≤ count b 3 ∧ w+2 ≤ count b 2
#guard widths = [207,191,119,118,118,118,118,118,102,30]
#guard us.length = D ∧ vs.length = D
#guard (us.zip vs).map (fun p => p.1+p.2) = (heights D).map (·+1)
#guard (us.zip vs).map (fun p => count a p.1 + count b p.2 - 1) = widths
#guard ma=2 ∧ mb=7 ∧ bad=89 ∧ ma+mb=D-1

-- EB1 and SI-B.
#guard a.sum+b.sum ≤ 2*w+1+edges
#guard b.sum ≤ edges+bonus+(blueMax-1)*(2*z+2-excess a)
-- MEGA-2, multiplied by two to keep integer arithmetic exact.
#guard 2*b.sum+(blueMax-2)*excess a+bonus ≤
  2*(edges+bonus)+2*(blueMax-1)*z+2*blueMax
-- MIRACLE, with the overflow term moved to the right side.
#guard widths.sum+(ma+1)*z+bad+D ≤ D*w+excess a+b.sum+mb*(b.length-w)
#guard mb*(b.length-w)=126 ∧ mb*(b.length-w)-bad=37
#guard widths.sum=1239 ∧ D*w+edges+bonus=1227 ∧ D*w+edges+bonus < widths.sum

-- The full Lean proof has independent source matching hypotheses.
-- This arithmetic example cannot be a singleton source for those bounds.
#guard ¬ (excess b < a.length ∨ 2*excess b+1 < b.length)

end FitArithmetic
