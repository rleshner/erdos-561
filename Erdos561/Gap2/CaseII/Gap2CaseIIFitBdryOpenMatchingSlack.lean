module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSinglePay

public section

open Finset
open scoped Classical

namespace Erdos561

theorem fitBdry_matching_peel_with_debits (c : CaseIICtx) (gain cost : ℕ → ℕ)
    (point : ∀ h ∈ Icc 2 c.D, ∃ a b, a+b=h-1 ∧ layerW c.F h+gain h ≤ c.Δ+tauAB c.H a b+cost h)
    (pay : layerW c.F 1+(∑ h ∈ Icc 2 c.D, cost h) ≤
      c.Δ+matchingNum c.H+c.Bonus+∑ h ∈ Icc 2 c.D, gain h) : c.Goal := by
  let I := Icc 2 c.D
  let a := fun h => if hh : h∈I then (point h hh).choose else 0
  let b := fun h => if hh : h∈I then (point h hh).choose_spec.choose else 0
  have specs (h : ℕ) (hh : h ∈ I) :
      a h+b h=h-1 ∧ layerW c.F h+gain h ≤ c.Δ+tauAB c.H (a h) (b h)+cost h := by
    simpa only [a,b,dif_pos hh] using (point h hh).choose_spec.choose_spec
  have edge := simultaneous_nu_tauAB_peel c.H c.D a b (fun h hh => (specs h hh).1)
  have highSum := sum_le_sum (s := I) (fun h hh => (specs h hh).2)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at highSum
  have one : Icc 1 c.D = insert 1 I := by
    ext h; simp only [I,mem_insert,mem_Icc]; have := c.hD5; omega
  have d1 : I.card*c.Δ+c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul, show I.card.succ=c.D by dsimp only [I]; rw [Nat.card_Icc]; have := c.hD5; omega]
  have hbon : c.Bonus + c.need = c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  unfold CaseIICtx.Goal
  rw [one,sum_insert (by simp [I])]
  change matchingNum c.H + (∑ h∈I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard at edge
  linarith only [highSum,d1,he,hbon,edge,pay]

/-- The largest surplus among all degree splits at height h. -/
noncomputable def fitBdrySplitSlack (c : CaseIICtx) (h : ℕ) : ℕ :=
  (Icc 0 (h-1)).sup fun a => c.Δ+tauAB c.H a (h-1-a)-layerW c.F h

theorem fitBdry_split_slack_swap (c : CaseIICtx) (h : ℕ) :
    fitBdrySplitSlack c.swap h=fitBdrySplitSlack c h := by
  unfold fitBdrySplitSlack
  rw [swap_layerW_F]
  rfl

theorem fitBdry_split_slack {c : CaseIICtx} {h a b : ℕ} (pair : a+b=h-1) :
    c.Δ+tauAB c.H a b-layerW c.F h ≤ fitBdrySplitSlack c h := by
  have mem : a∈Icc 0 (h-1) := mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  simpa only [fitBdrySplitSlack,show h-1-a=b by omega] using
    (le_sup (f:=fun a => c.Δ+tauAB c.H a (h-1-a)-layerW c.F h) mem)

theorem fitBdry_positive_split_slack {c : CaseIICtx} {h : ℕ} (positive : fitBdrySplitSlack c h ≠ 0) :
    ∃ a b, a+b=h-1 ∧ layerW c.F h+fitBdrySplitSlack c h ≤ c.Δ+tauAB c.H a b := by
  obtain ⟨a,ha,eq⟩ := exists_mem_eq_sup (Icc 0 (h-1)) (nonempty_Icc.mpr (Nat.zero_le _))
    (fun a => c.Δ+tauAB c.H a (h-1-a)-layerW c.F h)
  change fitBdrySplitSlack c h = _ at eq
  have hi := (mem_Icc.mp ha).2
  exact ⟨a,h-1-a,by omega,by omega⟩

end Erdos561
