module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

public section

open Finset

namespace Erdos561

private lemma wide_at {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    {g a b earn : ℕ} (hab : a+b=g-1) (gain : layerW c.F g+earn ≤ c.Δ+tauAB c.H a b)
    (h : ℕ) (hh : h ∈ Icc 2 c.D) : ∃ x y, x+y=h-1 ∧
    layerW c.F h+(if h=g then earn else 0) ≤ c.Δ+tauAB c.H x y+fitBdryMultiTailCost w h := by
  by_cases he : h=g
  · subst h
    exact ⟨a,b,hab,by rw [if_pos rfl]; exact gain.trans (Nat.le_add_right ..)⟩
  · obtain ⟨x,y,hs,ht⟩ := fitBdry_open_multi_tail_at w o top.hk0 hno hh
    exact ⟨x,y,hs,by rw [if_neg he,Nat.add_zero]; exact (Nat.le_add_right ..).trans ht⟩

/-- Retain the gain at one specified layer after the omitted layer. -/
theorem fitBdry_open_wide_skip_paid {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    {g a b earn : ℕ} (hg : g ∈ Icc (s+1) c.D) (hab : a+b=g-1)
    (gain : layerW c.F g+earn ≤ c.Δ+tauAB c.H a b)
    {S₂ S₃ C₃ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1 + C₃)
    (hpay : layerW c.F s + C₃ + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + S₂ + S₃ + earn) : c.Goal := by
  classical
  let hp := fun h (hh : h ∈ Icc (s+1) c.D) => wide_at w top o hno hab gain h
    (mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ s+1) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩)
  let α := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose else 0
  let β := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose_spec.choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose_spec.choose else h - 1
  have hi (h : ℕ) (hh : h ∈ Icc (s+1) c.D) : α h + β h = h-1 ∧
      layerW c.F h + (if h=g then earn else 0) ≤ c.Δ + tauAB c.H (α h) (β h) + fitBdryMultiTailCost w h := by
    simpa only [α,β,dif_pos hh] using (hp h hh).choose_spec.choose_spec
  have mid (h : ℕ) (hh : h ∈ Icc 4 (s-1)) : α h + β h = h-1 ∧
      (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) ∧ layerW c.F h ≤ c.Δ + tauAB c.H (α h) (β h) := by
    have hn : h ∉ Icc (s+1) c.D := fun hm => by
      have h1 := (mem_Icc.mp hh).2
      have h2 := (mem_Icc.mp hm).1
      omega
    simpa only [α,β,dif_neg hn,dif_pos hh] using (hmid h hh).choose_spec.choose_spec
  have hdp := degree_peel_sum_M1_plus_tau11_skip (D := c.D) (α₂ := 0) (β₂ := 1) hs4 hsD rfl
    c.hn c.hm c.hS' c.hH_arr α β (fun h hh => ⟨(mid h hh).1,(mid h hh).2.1⟩) (fun h hh => (hi h hh).1)
  change layerW c.F' 1 + tauAB c.H 0 1 + tauAB c.H 1 1 + (∑ h ∈ Icc 4 (s-1), tauAB c.H (α h) (β h)) +
    (∑ h ∈ Icc (s+1) c.D, tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard + 1 at hdp
  have hsum := sum_le_sum (fun h hh => (hi h hh).2)
  have hsum_mid := sum_le_sum (fun h hh => (mid h hh).2.2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hsum hsum_mid
  rw [sum_ite_eq',if_pos hg] at hsum
  have hcard : (c.D+1-(s+1))+(s-1+1-4)+4 = c.D := by omega
  have hmul := congrArg (fun n => n*c.Δ) hcard
  simp only [Nat.add_mul] at hmul
  have hsplit := sum_Icc_split_skip (layerW c.F) (M := 3) (by decide) hs4 hsD
  have hI : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsplit
  have he : c.need + c.Bonus = c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  have h1 : layerW c.F 1 ≤ c.Δ + layerW c.F' 1 := c.h1_untrapped
  have htotal : c.D*c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  change (∑ h ∈ Icc 1 c.D, layerW c.F h) + c.need ≤ c.G.edgeSet.ncard
  rw [hsplit]
  linarith only [h2,h3,hpay,hdp,hsum,hsum_mid,hmul,he,htotal,h1]

/-- Skip the third layer after peeling a two-layer blue prefix, retaining the
gain at one specified higher layer. -/
theorem fitBdry_open_wide_blue_paid {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    {g a b earn p : ℕ} (hg : g ∈ Icc 4 c.D) (hab : a+b=g-1)
    (gain : layerW c.F g+earn ≤ c.Δ+tauAB c.H a b)
    (h2 : layerW c.F 2+p ≤ c.Δ+layerW (c.F_blue w.K_star) 2)
    (hpay : layerW c.F 3+(∑ h ∈ Icc 4 c.D, fitBdryMultiTailCost w h) ≤ c.Δ+c.Bonus+p+earn) : c.Goal := by
  classical
  have hp (h : ℕ) (hh : h ∈ Icc 4 c.D) := wide_at w top o hno hab gain h
    (mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 4) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩)
  let A := fun h => if hh : h ∈ Icc 4 c.D then (hp h hh).choose else 0
  let B := fun h => if hh : h ∈ Icc 4 c.D then (hp h hh).choose_spec.choose else 0
  have high (h : ℕ) (hh : h ∈ Icc 4 c.D) : A h+B h=h-1 ∧
      layerW c.F h+(if h=g then earn else 0) ≤ c.Δ+tauAB c.H (A h) (B h)+fitBdryMultiTailCost w h := by
    simpa only [A,B,dif_pos hh] using (hp h hh).choose_spec.choose_spec
  obtain ⟨_,_,_,_,active,h1⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  apply c.close_by_dpAB_remBlue_ctx w.hK active (M := 2) (by decide) (le_trans (by decide) c.hD5) A B (fun h hh => (high h hh).1)
  have hsum := sum_le_sum (fun h hh => (high h hh).2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hg,Nat.card_Icc] at hsum
  have hc : (c.D+1-4)+3=c.D := by have := c.hD5; omega
  have hm := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul] at hm
  rw [sum_Icc_split_M_M1 _ (by decide : 1 ≤ 2) (le_trans (by decide) c.hD5)]
  have ilo : Icc 1 2=({1,2}:Finset ℕ) := by decide
  simp only [ilo,sum_insert (by decide : 1 ∉ ({2}:Finset ℕ)),sum_singleton,Nat.reduceAdd]
  have he : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  linarith only [h1,h2,hpay,hsum,he,hm]

end Erdos561
