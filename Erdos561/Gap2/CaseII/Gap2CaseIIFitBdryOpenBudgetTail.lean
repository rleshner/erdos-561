module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetPack

public section

open Finset

namespace Erdos561

open scoped Classical

private lemma countGe_cons_budget (x : ℕ) (l : List ℕ) (h : ℕ) :
    countGe (x::l) h = (if h ≤ x then 1 else 0) + countGe l h := by
  by_cases hx : h ≤ x
  · simp only [countGe, List.filter_cons, decide_eq_true hx, reduceIte, List.length_cons, if_pos hx,
      Nat.add_comm 1]
  · simp only [countGe, List.filter_cons, decide_eq_false hx, Bool.false_eq_true, if_false,
      if_neg hx, Nat.zero_add]

lemma fitBdry_open_tail_degrees {k : ℕ} (hk : 1 ≤ k) (T : Finset ℕ) (hlow : ∀ j ∈ T, k ≤ j)
    (l : List ℕ) : (k-1)*countGe l k + (∑ j ∈ T, countGe l j) ≤
    (l.filter (fun x => decide (k ≤ x))).sum := by
  induction l with
  | nil => simp only [countGe, List.filter_nil, List.length_nil, Nat.mul_zero, Finset.sum_const_zero,
      Nat.add_zero, List.sum_nil, le_rfl]
  | cons x l ih =>
    rw [countGe_cons_budget]
    simp_rw [countGe_cons_budget x l]
    rw [Finset.sum_add_distrib, Nat.mul_add]
    have hones : (∑ j ∈ T, (if j ≤ x then 1 else 0 : ℕ)) = (T.filter (· ≤ x)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rw [hones]
    by_cases hx : k ≤ x
    · have hsub : T.filter (· ≤ x) ⊆ Icc k x := by
        intro y hy
        obtain ⟨ht,hyx⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_Icc.mpr ⟨hlow y ht, hyx⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      simp only [hx, if_true, Nat.mul_one, List.filter_cons_of_pos, decide_eq_true, List.sum_cons]
      have h : k-1+(T.filter (· ≤ x)).card ≤ x := by
        linarith only [hcard, Nat.sub_add_cancel hk,
          Nat.sub_add_cancel (le_trans hx (Nat.le_succ x))]
      linarith only [h, ih]
    · have hz : T.filter (· ≤ x) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun y ht hy => hx (le_trans (hlow y ht) hy))
      simp only [hx, if_false, Nat.mul_zero, Nat.zero_add, hz, Finset.card_empty,
        List.filter_cons_of_neg, decide_eq_false, Bool.false_eq_true, not_false_eq_true]
      exact ih

theorem fitBdry_open_budget_sum {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hne : T.Nonempty)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (T.min' hne-1)*countGe w.b' (T.min' hne) + (∑ h ∈ T, countGe w.b' h) ≤ w.w_star := by
  have hm := T.min'_mem hne
  have hm4 := (Finset.mem_Icc.mp (hsub hm)).1
  exact (fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 4) hm4) T (Finset.min'_le T) w.b').trans
    (fitBdry_open_budget_pack htop w hs hm4 (hn _ hm) (hss _ hm))

theorem fitBdry_open_budget_population {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hne : T.Nonempty)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (T.card+3)*((w.w_star+1-w.a'.length)+1) ≤ w.w_star := by
  set c := w.w_star+1-w.a'.length
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hp (h : ℕ) (hh : h ∈ T) : c+1 ≤ countGe w.b' h := by
    have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn _ hh ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hs1 := isValidSeq_length_pos w.ha'
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    linarith only [hss h hh, hpos, hsy, hc]
  have hsum := Finset.sum_le_sum hp
  rw [Finset.sum_const, smul_eq_mul] at hsum
  have hk := T.min'_mem hne
  have hk4 := (Finset.mem_Icc.mp (hsub hk)).1
  have hm3 : 3 ≤ T.min' hne - 1 := by omega
  have hm := Nat.mul_le_mul hm3 (hp _ hk)
  have hall := fitBdry_open_budget_sum htop w hs T hsub hne hn hss
  rw [Nat.add_mul]
  linarith only [hm,hsum,hall]

theorem fitBdry_open_budget_smart {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star) {h : ℕ} (hh : 2 ≤ h) :
    countGe w.b' h ≤ (w.K_star.card-(w.a'.length-1)+(w.b_star-(w.a'.length-1)))/(h+1) +
      tauAB ctx.H 0 (h-1) := by
  set s := w.a'.length
  let n := w.K_star.card-(s-1)+(w.b_star-(s-1))
  let cap := starPackCapGe w.b' h n
  have hquot : cap ≤ n/(h+1) := starPackCapGe_le_div ..
  by_cases hcap : countGe w.b' h ≤ cap
  · exact le_trans hcap (le_trans hquot (Nat.le_add_right ..))
  · have hn : noTrigBCap w.b_star 1 h = w.b_star := by
      have hne : 1 ≠ h := Nat.ne_of_lt hh
      simp only [noTrigBCap, if_neg hne]
    have hs1 : 1 ≤ s := isValidSeq_length_pos w.ha'
    have htK : s-1 ≤ w.K_star.card := by linarith only [Nat.sub_le s 1, hs,w.hK_card]
    have hτ := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg le_rfl hh htK
      (by rw [hn]; exact Nat.lt_of_not_ge hcap)
      (by change s-1 < countGe w.a' 1; rw [countGe_one_eq_length w.ha'];
          exact Nat.sub_lt hs1 (by decide : 0 < 1))
    change countGe w.a' 1 + countGe w.b' h ≤
      starPackCapGe w.b' h (w.K_star.card-(s-1)+(noTrigBCap w.b_star 1 h-(s-1))) +
      (s-1)+1+tauAB ctx.H 0 (h-1) at hτ
    rw [hn, countGe_one_eq_length w.ha'] at hτ
    change s+countGe w.b' h ≤ cap+(s-1)+1+tauAB ctx.H 0 (h-1) at hτ
    change countGe w.b' h ≤ n/(h+1) + tauAB ctx.H 0 (h-1)
    linarith only [hτ, hquot, Nat.sub_add_cancel hs1]

theorem fitBdry_open_budget_smart_high {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    countGe w.b' h ≤ (w.w_star+1+(w.w_star+1-w.a'.length))/(h+1) + tauAB ctx.H 0 (h-1) := by
  have hpack := (fitBdry_open_filtered_mul w.b' h).trans (fitBdry_open_budget_pack htop w hs hh hn hss)
  have hy4 := (Nat.mul_le_mul_right (countGe w.b' h) hh).trans hpack
  have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
  have hs1 := isValidSeq_length_pos w.ha'
  have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hd := (ctx.hcomp w.K_star w.hK).hge
  have hbd := htop.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ ctx.D-1 at hbd
  have hb : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbd, hd, w.hK_card, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) ctx.hD5)]
  have hbs : w.b_star ≤ w.a'.length-1 := by
    linarith only [hss,hpos,hsy,hy4,hb,Nat.sub_add_cancel hs1]
  have hK : w.a'.length-1 ≤ w.K_star.card := by linarith only [Nat.sub_le w.a'.length 1,hs,w.hK_card]
  have he : w.K_star.card-(w.a'.length-1) = w.w_star+1+(w.w_star+1-w.a'.length) := by
    linarith only [Nat.sub_add_cancel hK,Nat.sub_add_cancel hs1,
      Nat.sub_add_cancel (Nat.le_succ_of_le hs),w.hK_card]
  have hcap := fitBdry_open_budget_smart w hs (le_trans (by decide : 2 ≤ 4) hh)
  simpa only [Nat.sub_eq_zero_of_le hbs, Nat.add_zero, he] using hcap

end Erdos561
