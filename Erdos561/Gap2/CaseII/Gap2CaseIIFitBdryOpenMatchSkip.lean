module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

public section

open Finset

namespace Erdos561

open scoped Classical

/-- Aggregate the actual higher-layer debits, using the endpoint at two and
leaving out layer three. Arbitrary degree splits are available above three. -/
theorem fitBdry_match_skip {c : CaseIICtx} (debit : ℕ → ℕ)
    (hhigh : ∀ h ∈ Icc 4 c.D, ∃ α β : ℕ, α+β=h-1 ∧
      layerW c.F h ≤ c.Δ+tauAB c.H α β+debit h)
    (hpay : layerW c.F 2+layerW c.F 3+(∑ h ∈ Icc 4 c.D,debit h) ≤
      2*c.Δ+tauAB c.H 0 1+c.Bonus) : c.Goal := by
  let I := Icc 4 c.D
  let α := fun h => if hh : h ∈ I then (hhigh h hh).choose else 0
  let β := fun h => if hh : h ∈ I then (hhigh h hh).choose_spec.choose else 1
  have h2 : 2 ∉ I := fun hh => (by decide : ¬ (4 ≤ 2)) (mem_Icc.mp hh).1
  have hspec (h) (hh : h ∈ I) : α h+β h=h-1 ∧ layerW c.F h ≤ c.Δ+tauAB c.H (α h) (β h)+debit h := by
    simpa only [α,β,dif_pos hh] using (hhigh h hh).choose_spec.choose_spec
  have h3D := (by decide : 3 ≤ 5).trans c.hD5
  have hdp := degree_peel_sum_skip_one (M := 1) (s := 3) le_rfl (by decide) h3D
    c.hn c.hm c.hS' c.hH_arr c.hIH c.hF'_lt α β (fun h hh => by
      have eqh : h=2 := le_antisymm (mem_Icc.mp hh).2 (mem_Icc.mp hh).1
      subst h
      simp only [α,β,dif_neg h2,Nat.zero_add,Nat.reduceSub,true_or,and_self])
    (fun h hh => (hspec h hh).1)
  change (∑ h ∈ Icc 1 1,layerW c.F' h)+(∑ h ∈ Icc 2 2,tauAB c.H (α h) (β h))+
    (∑ h ∈ I,tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard at hdp
  simp only [Icc_self,sum_singleton,α,β,dif_neg h2] at hdp
  have hsum := Finset.sum_le_sum (fun h (hh : h ∈ I) => (hspec h hh).2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hsum
  have hcard : I.card+3=c.D := by
    rw [show I=Icc 4 c.D from rfl,Nat.card_Icc]
    omega
  have hmul := congrArg (fun n => n*c.Δ) hcard
  rw [Nat.add_mul] at hmul
  have hsplit := sum_Icc_split_skip (layerW c.F) (M := 2) (s := 3) (by decide) (by decide) h3D
  rw [show Icc 1 2=({1,2}:Finset ℕ) from by decide,sum_insert (by decide),sum_singleton] at hsplit
  rw [show Icc (2+1) (3-1)=(∅ : Finset ℕ) from by decide,sum_empty,Nat.add_zero] at hsplit
  have he : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le (c.hneed.trans' (Nat.le_add_right ..))
  change (∑ h ∈ Icc 1 c.D,layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  rw [hsplit]
  change layerW c.F 2+layerW c.F 3+(∑ h ∈ I,debit h) ≤ _ at hpay
  simp only [α,β] at hsum
  have h1 : layerW c.F 1 ≤ c.Δ+layerW c.F' 1 := c.h1_untrapped
  have htotal : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  change layerW c.F 1+layerW c.F 2+layerW c.F 3+(∑ h ∈ I,layerW c.F h)+c.need ≤ _
  linarith only [hpay,hsum,hmul,hdp,htotal,h1,he]

end Erdos561
