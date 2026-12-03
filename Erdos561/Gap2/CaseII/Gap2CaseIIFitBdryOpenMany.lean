module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenThreeLarge
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectiveRows
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

theorem fitBdry_blue_many_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2) (many : 2≤c.Ks.length)
    (regime : c.D≠5 ∨ c.Ks.length≠3 ∨ c.need≤2) : c.Goal := by
  let P := c.Ks.erase w.K_star
  have len := (List.perm_cons_erase w.hK).length_eq
  change c.Ks.length=P.length+1 at len
  have ne : P.toFinset.Nonempty := by
    have l : P ≠ [] := fun h => by simp only [h,List.length_nil] at len; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil P l
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨A,a,maximum⟩ := exists_max_image P.toFinset (fun K => K.card/2) ne
  have memA := List.mem_toFinset.mp a
  by_cases light : ∀ B∈P.erase A,B.card/2≤w.w_star/2+c.Bonus+1
  · exact fitBdry_blue_selective_rest_close top w o z hno j3 big pack x2 trigger memA light
      (top.hneed_omit _ w.hK many)
  push Not at light
  obtain ⟨B,bb,bigB⟩ := light
  have b := List.mem_of_mem_erase bb
  have bp := List.mem_toFinset.mpr b
  have bigA := bigB.trans_le (maximum B bp)
  have nd : P.Nodup := c.hnd.erase _
  have sub (K : Finset (Fin c.N)) (hk : K∈P) : K∈c.Ks.toFinset.erase w.K_star :=
    mem_erase.mpr ⟨fun eq => c.hnd.not_mem_erase (eq ▸ hk),List.mem_toFinset.mpr (List.mem_of_mem_erase hk)⟩
  have ba : B≠A := fun eq => nd.not_mem_erase (eq ▸ bb)
  by_cases large : 9≤c.D
  · exact fitBdry_blue_three_large top w o hno trigger (sub _ memA) (mem_erase.mpr ⟨ba,sub _ b⟩) bigA bigB large
  let R := P.erase A
  have lR : P.length=R.length+1 := (List.perm_cons_erase memA).length_eq
  have bR : B∈R := bb
  have notNil : R≠[] := fun eq => by simp only [eq,List.not_mem_nil] at bR
  have three : 3≤c.Ks.length := by have p := List.length_pos_iff.mpr notNil; omega
  apply fitBdry_blue_leave_two_close top w o hno trigger memA (by omega) notNil
  by_cases five : c.D=5 ∧ c.Ks.length=3
  · have small := regime.resolve_left (not_not_intro five.1) |>.resolve_left (not_not_intro five.2)
    have one : R.length=1 := by omega
    obtain ⟨L,eq⟩ := List.length_eq_one_iff.mp one
    have lb : L=B := by have be : B=L := List.mem_singleton.mp (eq ▸ bR); exact be.symm
    have bm : B∈c.Ks := List.mem_of_mem_erase b
    have bd := top.hbdry7 B bm (by omega)
    change c.need≤prefixCredit c.G c.D R
    simp only [eq,prefixCredit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,lb]
    omega
  · exact fitBdry_omit_two_small_degree top w.hK memA (by omega) three (by intro eq; omega)

end Erdos561
