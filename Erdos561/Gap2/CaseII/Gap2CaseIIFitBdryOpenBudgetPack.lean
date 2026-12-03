module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtMain

public section

open Finset

namespace Erdos561

open scoped Classical

private lemma pack_single {W Δ s y w : ℕ} (hW : Δ < W) (hs : 1 ≤ s)
    (hsw : s ≤ w) (hss : W+w ≤ Δ+(s+y-1)) :
    w+2 ≤ s+y ∧ W ≤ Δ+(y-(w+1-s)) := by
  have hsy : 1 ≤ s+y := le_trans hs (Nat.le_add_right ..)
  have hs' := Nat.sub_add_cancel hsy
  set c := w+1-s
  have hc : c+s=w+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsw)
  have hsy' : y ≤ y-c+c := by omega
  constructor <;> linarith only [hW, hss, hs', hc, hsy']

private lemma pack_tau {W Δ w s y t p τ : ℕ} (hs : 1 ≤ s)
    (hc : t+y=w+1) (hp : p < y) (hss : W+w ≤ Δ+(s+y-1))
    (hτ : s+y ≤ p+t+1+τ) : W ≤ Δ+τ := by
  have hsy : 1 ≤ s+y := le_trans hs (Nat.le_add_right ..)
  linarith only [hc, hp, hss, hτ, Nat.sub_add_cancel hsy]

private lemma pack_weight {w b t y M : ℕ} (ht : t+y=w+1) (hb : 3*b+1 ≤ 2*w)
    (h4 : 3*y ≤ M) (hle : M ≤ w+(b-t)) : M ≤ w := by
  by_cases hbt : b ≤ t
  · simpa only [Nat.sub_eq_zero_of_le hbt, Nat.add_zero] using hle
  · have ht' : t ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hbt)
    linarith only [ht, hb, h4, hle, ht', Nat.sub_add_cancel ht']

/-- At a non-ZO high layer dominated by the left endpoint, all blue stars of
height at least that layer have total degree at most half the maximal component. -/
theorem fitBdry_open_budget_reserve {ctx : CaseIICtx}
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh2 : 2 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (w.b'.filter (fun x => decide (h ≤ x))).sum ≤
      w.w_star+(w.b_star-(w.w_star+1-countGe w.b' h)) := by
  let y := countGe w.b' h
  let t := w.w_star+1-y
  have hpos : ctx.Δ < layerW ctx.F h := by
    apply Nat.lt_of_not_ge
    intro hle
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩
  obtain ⟨hsy, hdom⟩ := pack_single hpos (isValidSeq_length_pos w.ha') hs hss
  have hy : y ≤ w.w_star := fitBdry_countGe_le_wstar_of_not_ZO w hh2 hn hdom
  have hty : t+y=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hy)
  have hts : t<w.a'.length := by linarith only [hsy, hty]
  have htK : t ≤ w.K_star.card := by linarith only [hts, hs, w.hK_card]
  set n := w.K_star.card-t+(noTrigBCap w.b_star 1 h-t)
  have hpack : starPackCapGe w.b' h n = y := by
    apply le_antisymm (starPackCapGe_le_countGe ..)
    apply Nat.le_of_not_gt
    intro hp
    have hτ := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg (by decide : 1 ≤ 1) hh2 htK hp
      (by change t < countGe w.a' 1; rwa [countGe_one_eq_length w.ha'])
    change countGe w.a' 1 + y ≤ starPackCapGe w.b' h n + t + 1 + tauAB ctx.H 0 (h-1) at hτ
    rw [countGe_one_eq_length w.ha'] at hτ
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,pack_tau (isValidSeq_length_pos w.ha') hty hp hss hτ⟩
  let l := w.b'.filter (fun x => decide (h ≤ x))
  have hlen : l.length = y := rfl
  change starPackCap l n = y at hpack
  have hwgt := (starPackCap_mem_spec l n).2
  rw [hpack, hlen, Nat.sub_self, List.drop_zero] at hwgt
  have hne : (1 : ℕ) ≠ h := fun he =>
    (by decide : ¬ (2 ≤ 1)) (he ▸ hh2)
  have he := Nat.sub_add_cancel htK
  dsimp only [n, noTrigBCap] at hwgt
  rw [if_neg hne] at hwgt
  change l.sum ≤ w.w_star + (w.b_star-t)
  linarith only [hwgt, he, hty, w.hK_card]

theorem fitBdry_open_filtered_mul (l : List ℕ) (h : ℕ) :
    h * countGe l h ≤ (l.filter (fun x => decide (h ≤ x))).sum := by
  let fl := l.filter (fun x => decide (h ≤ x))
  have hsum : ∀ l' : List ℕ, (∀ x ∈ l', h ≤ x) → h*l'.length ≤ l'.sum := by
    intro l'
    induction l' with
    | nil => intros; exact Nat.zero_le _
    | cons v vs ih =>
      intro hl
      have hv := hl v (List.mem_cons_self ..)
      have hvs := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
      linarith only [hv, hvs]
  exact hsum fl (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem fitBdry_open_budget_pack_three {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh : 3 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (w.b'.filter (fun x => decide (h ≤ x))).sum ≤ w.w_star := by
  have hres := fitBdry_open_budget_reserve w hs (le_trans (by decide : 2 ≤ 3) hh) hn hss
  have h3 := (Nat.mul_le_mul_right (countGe w.b' _) hh).trans (fitBdry_open_filtered_mul ..)
  have hd := (ctx.hcomp w.K_star w.hK).hge
  have hbd := htop.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ ctx.D-1 at hbd
  have hb : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbd, hd, w.hK_card, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) ctx.hD5)]
  have hty : w.w_star+1-countGe w.b' h+countGe w.b' h=w.w_star+1 := by
    apply Nat.sub_add_cancel
    have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn ⟨0,_ ,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hh2 := le_trans (by decide : 2 ≤ 3) hh
    have hdom := (pack_single hpos (isValidSeq_length_pos w.ha') hs hss).2
    exact Nat.le_succ_of_le (fitBdry_countGe_le_wstar_of_not_ZO w hh2 hn hdom)
  exact pack_weight hty hb h3 hres

theorem fitBdry_open_budget_pack {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (w.b'.filter (fun x => decide (h ≤ x))).sum ≤ w.w_star :=
  fitBdry_open_budget_pack_three htop w hs (le_trans (by decide) hh) hn hss

theorem fitBdry_open_budget_two {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star) (hn : ¬ IsZOCovered ctx 2)
    (hss : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1)) :
    2*countGe w.b' 2 ≤ w.w_star ∨ countGe w.b' 2+1 ≤ w.b_star := by
  set y := countGe w.b' 2
  have h := (fitBdry_open_filtered_mul w.b' 2).trans (fitBdry_open_budget_reserve w hs le_rfl hn hss)
  change 2*y ≤ w.w_star+(w.b_star-(w.w_star+1-y)) at h
  let t := w.w_star+1-y
  change 2*y ≤ w.w_star+(w.b_star-t) at h
  by_cases hb : w.b_star ≤ t
  · exact Or.inl (by simpa only [Nat.sub_eq_zero_of_le hb, Nat.add_zero] using h)
  · have hpos : ctx.Δ < layerW ctx.F 2 := Nat.lt_of_not_ge (fun hle =>
      hn ⟨0,1,rfl,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hy := fitBdry_countGe_le_wstar_of_not_ZO w le_rfl hn
      (pack_single hpos (isValidSeq_length_pos w.ha') hs hss).2
    have ht : t+y = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hy)
    exact Or.inr (by linarith only [h, ht, Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge hb))])

end Erdos561
