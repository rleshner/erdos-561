module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudget

public section

open Finset

namespace Erdos561

private lemma budget_nine_cost {u c E cap w b : ℕ}
    (h1 : u ≤ c-E) (h2 : u ≤ cap-c) (hcap : 5*cap ≤ w+1+c+b) :
    9*u ≤ w+1+b := by
  by_cases hc : c ≤ cap
  · have huc := le_trans h1 (Nat.sub_le c E)
    linarith only [huc, h2, hcap, Nat.sub_add_cancel hc]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc)] at h2
    rw [Nat.eq_zero_of_le_zero h2, Nat.mul_zero]
    exact Nat.zero_le _

theorem fitBdry_open_budget_single_charge {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (_hs : w.a'.length ≤ w.w_star) {h : ℕ} (hh : 4 ≤ h) :
    fitBdry_open_budget_cost w h ≤ w.w_star - gap2Q w.w_star w.b_star 2 := by
  set c := w.w_star+1-w.a'.length
  set n := w.w_star+1+c
  set cap := n/(h+1)
  have h5 := Nat.mul_le_mul_right cap (Nat.succ_le_succ hh)
  have hcap₀ : (h+1)*cap ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self ..
  set u := fitBdry_open_budget_cost w h
  have hdef : u = min (c-excessSum w.a') (min (cap-c) (countGe w.b' h-c)) := rfl
  have hfirst : u ≤ c-excessSum w.a' := hdef ▸ min_le_left ..
  have hsecond : u ≤ cap-c := hdef ▸ le_trans (min_le_right ..) (min_le_left ..)
  have h9 := budget_nine_cost (b := 0) hfirst hsecond
    (by simpa only [Nat.add_zero] using le_trans h5 hcap₀)
  have hq := gap2Q_mul_le w.w_star w.b_star 2
  have hbd := htop.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ ctx.D-1 at hbd
  have hd := (ctx.hcomp w.K_star w.hK).hge
  have hb : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbd, hd, w.hK_card, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) ctx.hD5)]
  have hqle : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by
    linarith only [hq, hb]
  change u ≤ w.w_star-gap2Q w.w_star w.b_star 2
  by_contra hn
  have hlarge := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
  linarith only [hlarge, h9, hb, hq, Nat.sub_add_cancel hqle]

theorem fitBdry_open_budget_one_pay {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hcard : T.card = 1) :
    (∑ h ∈ T, fitBdry_open_budget_cost w h) + 1 ≤
      (w.w_star - gap2Q w.w_star w.b_star 2) + (w.w_star - gap2Q w.w_star w.b_star 2) + ctx.Bonus := by
  obtain ⟨h,rfl⟩ := Finset.card_eq_one.mp hcard
  rw [Finset.sum_singleton]
  have hh := (Finset.mem_Icc.mp (hsub (Finset.mem_singleton_self h))).1
  linarith only [fitBdry_open_budget_single_charge htop w hs hh, ctx.hBonus_pos]

theorem fitBdry_open_budget_count_pay {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) {S₂ : ℕ}
    (hsmall : T.card ≤ 1 ∨ (T.card ≤ 2 ∧ w.w_star - gap2Q w.w_star w.b_star 2 ≤ S₂)) :
    (∑ h ∈ T, fitBdry_open_budget_cost w h) + 1 ≤
      S₂ + (w.w_star - gap2Q w.w_star w.b_star 2) + ctx.Bonus := by
  let p := w.w_star - gap2Q w.w_star w.b_star 2
  have hsum : (∑ h ∈ T, fitBdry_open_budget_cost w h) ≤ T.card * p := by
    calc (∑ h ∈ T, fitBdry_open_budget_cost w h) ≤ ∑ _h ∈ T, p :=
      Finset.sum_le_sum (fun h hh => fitBdry_open_budget_single_charge htop w hs
        (Finset.mem_Icc.mp (hsub hh)).1)
      _ = T.card*p := by rw [Finset.sum_const, smul_eq_mul]
  change (∑ h ∈ T, fitBdry_open_budget_cost w h) + 1 ≤ S₂ + p + ctx.Bonus
  rcases hsmall with h1 | ⟨h2,hsur⟩
  · have hm := Nat.mul_le_mul_right p h1
    rw [Nat.one_mul] at hm
    linarith only [hm,hsum,ctx.hBonus_pos,Nat.zero_le S₂]
  · have hm := Nat.mul_le_mul_right p h2
    change p ≤ S₂ at hsur
    linarith only [hm,hsum,hsur,ctx.hBonus_pos]

theorem fitBdry_open_budget_total_cost {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (hE : excessSum w.a' ≤ w.w_star+1-w.a'.length)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hne : T.Nonempty)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (T.min' hne-1)*countGe w.b' (T.min' hne) + T.card*excessSum w.a' +
      2*(∑ h ∈ T, fitBdry_open_budget_cost w h) ≤ w.w_star := by
  let c := w.w_star+1-w.a'.length
  have hc : c+w.a'.length = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hper (h : ℕ) (hh : h ∈ T) : excessSum w.a'+2*fitBdry_open_budget_cost w h ≤ countGe w.b' h := by
    have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn _ hh ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hs1 := isValidSeq_length_pos w.ha'
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hy : c ≤ countGe w.b' h := by linarith only [hss h hh,hpos,hsy,hc]
    set u := fitBdry_open_budget_cost w h
    have h1 : u ≤ c-excessSum w.a' := min_le_left ..
    have h2 : u ≤ countGe w.b' h-c := le_trans (min_le_right ..) (min_le_right ..)
    change excessSum w.a' ≤ c at hE
    linarith only [h1,h2,Nat.sub_add_cancel hE,Nat.sub_add_cancel hy]
  have hcost := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hcost
  have hsum := fitBdry_open_budget_sum htop w hs T hsub hne hn hss
  linarith only [hcost,hsum]

end Erdos561
