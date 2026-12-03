module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenAnchor

public section

open Finset

namespace Erdos561

private lemma anchor_single_le {W d w s y : ℕ} (hs : s ≤ w) (hs1 : 1 ≤ s)
    (hle : W + w ≤ d + (s + y - 1)) : W ≤ d + (y - (w + 1 - s)) := by
  let c := w + 1 - s
  have hc : c + s = w + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he := Nat.sub_add_cancel (show 1 ≤ s + y from le_trans hs1 (Nat.le_add_right ..))
  have hlin : W + c ≤ d + y := by linarith only [hle, he, hc]
  change W ≤ d + (y - c)
  by_cases hy : c ≤ y
  · linarith only [hlin, Nat.sub_add_cancel hy]
  · linarith only [hlin, Nat.lt_of_not_ge hy, Nat.zero_le (y - c)]

private lemma anchor_mixed_size {W d w x y : ℕ}
    (hp : d < W) (hle : W + w ≤ d + (x + y - 1)) : w + 2 ≤ x + y := by omega

/-- A higher-only blue trigger and a sharp trapped anchor leave only the slices (2,V)
below the anchor, or the slice (3,2) at height four. Every V at least three triggers. -/
theorem fitBdry_open_higher_anchor_slice_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : 9 * countGe w.b' 2 ≤ 8*w.w_star+2)
    (h3 : 3 ≤ h₀) (ha : h₀ * countGe w.b' h₀ ≤ w.w_star)
    {h : ℕ} (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
    (hgt : c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW c.F h) :
    h₀ ≤ 8 ∧ h ≤ 8 ∧ ∃ U V, 2 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      (U = 2 ∨ U = 3 ∧ V = 2 ∧ h₀ ≤ 4) ∧ V < h₀ ∧
      (V = 2 ∨ gap2Q w.w_star w.b_star V < countGe w.b' V) ∧
      w.w_star + 2 ≤ countGe w.a' U + countGe w.b' V ∧
      layerW c.F h + w.w_star ≤ c.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [S.hfitA, w.hK_card]
  have hsE : w.a'.length + excessSum w.a' ≤ w.w_star := by
    have ht := fitBdry_Ea_lt_c w S.hu1 S.hfitA S.hnotZO
    linarith only [ht, Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
  have hv : w.v = h₀ := by linarith only [w.huv, S.hu1]
  have hanc : layerW c.F' h₀ + w.w_star < countGe w.a' w.u + countGe w.b' w.v - 1 := w.hW'_lt
  rw [S.hu1, hv, countGe_one_eq_length w.ha'] at hanc
  have hs1 := isValidSeq_length_pos w.ha'
  have hsl := Nat.sub_add_cancel (show 1 ≤ w.a'.length + countGe w.b' h₀ from le_trans hs1 (Nat.le_add_right ..))
  have hEY : excessSum w.a' + 2 ≤ countGe w.b' h₀ := by linarith only [hanc, hsl, hsE]
  have hbd := top.hbdry3 w.K_star w.hK
  change 3 * w.b_star ≤ c.D - 1 at hbd
  have hbc : 3 * w.b_star + 1 ≤ 2 * w.w_star := by
    linarith only [hbd, (c.hcomp w.K_star w.hK).hge, w.hK_card,
      Nat.sub_add_cancel (show 1 ≤ c.D from le_trans (by decide) c.hD5)]
  have h9y := hy2
  obtain ⟨U,V,hU,hV,hUV,hW⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh hn
  have hU2 : 2 ≤ U := by
    by_contra hlt
    have hu : U = 1 := by omega
    have hv : V = h := by linarith only [hUV, hu]
    rw [hu, hv, countGe_one_eq_length w.ha'] at hW
    exact (Nat.not_lt.mpr (anchor_single_le hs hs1 hW)) hgt
  have hp : c.Δ < layerW c.F h :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hgt
  have hxy := anchor_mixed_size hp hW
  have hyv := countGe_antitone_nat w.b' hV
  have hx9 : w.w_star + 16 ≤ 9 * countGe w.a' U := by linarith only [hxy, hyv, h9y]
  have hxe := mul_countGe_le_excessSum w.ha' hU2
  have hx (k : ℕ) (hk : k+1 ≤ U) : k * countGe w.a' U ≤ excessSum w.a' :=
    (Nat.mul_le_mul_right _ (show k ≤ U-1 by omega)).trans hxe
  have hy (k : ℕ) (hk : k ≤ h₀) : k * countGe w.b' h₀ ≤ w.w_star :=
    (Nat.mul_le_mul_right _ hk).trans ha
  have hx1 : countGe w.a' U ≤ excessSum w.a' := by simpa only [one_mul] using hx 1 hU2
  have h3y := hy 3 h3
  have hsmall : h₀ ≤ 8 := by
    by_contra hbig
    have hh9 := hy 9 (Nat.lt_of_not_ge hbig)
    linarith only [hh9, hx1, hx9, hEY]
  have hlow : V < h₀ := by
    by_contra hlarge
    have hmono := countGe_antitone_nat w.b' (Nat.le_of_not_gt hlarge)
    linarith only [hmono, h3y, hEY, hx1, hxy]
  have htrig : V = 2 ∨ gap2Q w.w_star w.b_star V < countGe w.b' V := by
    by_cases he : V = 2
    · exact Or.inl he
    right
    by_contra hq
    have hm := (Nat.mul_le_mul_left (V+1) (Nat.le_of_not_gt hq)).trans (gap2Q_mul_le ..)
    have h4 := Nat.mul_le_mul_right (countGe w.b' V) (show 4 ≤ V+1 by omega)
    linarith only [h4, hm, hbc, h3y, hx1, hEY, hxy]
  have hur : U = 2 ∨ U = 3 ∧ V = 2 ∧ h₀ ≤ 4 := by
    by_cases he : U = 2
    · exact Or.inl he
    right
    have hu3 : 3 ≤ U := by omega
    have hule : U ≤ 3 := by
      by_contra hlarge
      have hxu := hx 3 (Nat.lt_of_not_ge hlarge)
      linarith only [h3y, hx9, hxu, hEY]
    have hue := Nat.le_antisymm hule hu3
    have h04 : h₀ ≤ 4 := by
      by_contra hlarge
      have h5 := hy 5 (Nat.lt_of_not_ge hlarge)
      linarith only [h5, hx 2 hu3, hx9, hEY]
    refine ⟨hue, ?_, h04⟩
    by_contra hvn
    have hve : V = 3 := by omega
    have hxpos : 1 ≤ countGe w.a' U := by linarith only [hx9]
    have ht := fitBdry_tau_uv_dominates_ge5 top w hsE hU2 hV
      (show 5 ≤ U+V by linarith only [hu3, hV]) hxpos
    have htlin := Nat.sub_le_iff_le_add.mp ht
    rw [hue, hve] at hUV hW htlin
    refine hn ⟨2, 2, by omega, Or.inr (Or.inr ⟨by decide, by decide⟩), ?_⟩
    change countGe w.a' 3 + countGe w.b' 3 - 1 ≤ tauAB c.H 2 2 + w.w_star at htlin
    linarith only [htlin, hW]
  have hh8 : h ≤ 8 := by rcases hur with he | ⟨hu, hv, _⟩ <;> omega
  exact ⟨hsmall, hh8, U, V, hU2, hV, hUV, hur, hlow, htrig, hxy, hW⟩

private lemma anchor_dom_of_le {W d w s y : ℕ} (hp : d < W) (hs : s ≤ w) (hs1 : 1 ≤ s)
    (h : W ≤ d + (y - (w + 1 - s))) : W + w ≤ d + (s + y - 1) := by
  let c := w+1-s
  have hcs : c+s = w+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  change W ≤ d + (y-c) at h
  have hy : c ≤ y := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn)),Nat.add_zero] at h
    exact (Nat.not_lt_of_ge h) hp
  have hsy : 1 ≤ s+y := le_trans hs1 (Nat.le_add_right ..)
  linarith only [h, hcs, Nat.sub_add_cancel hy, Nat.sub_add_cancel hsy]

/-- Every violating non-covered layer follows its blue slice index. -/
abbrev FitBdryMixedSuccessors {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  ∀ h ∈ Icc 2 c.D, ¬ IsZOCovered c h →
    c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW c.F h →
    ∃ V, 2 ≤ V ∧ h = V+1 ∧ h < h₀ ∧
      (V = 2 ∨ gap2Q w.w_star w.b_star V < countGe w.b' V) ∧
      w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' V ∧
      layerW c.F h + w.w_star ≤ c.Δ + (countGe w.a' 2 + countGe w.b' V - 1)

/-- The large layer-two count restricts every non-ZO layer to 2 through 8.
A violating layer is strictly below the anchor and has the exact successor slice (2,h-1). -/
abbrev FitBdryHigherLargeWindow {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  4 ≤ h₀ ∧ h₀ ≤ 8 ∧ (∀ h ∈ Icc 9 c.D, IsZOCovered c h) ∧
  FitBdryMixedSuccessors w

theorem fitBdry_open_higher_large_window_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : 9 * countGe w.b' 2 ≤ 8*w.w_star+2)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    (htrig : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 c.D) (hn₁ : ¬ IsZOCovered c h₁)
    (hgt₁ : c.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW c.F h₁) :
    FitBdryHigherLargeWindow w := by
  obtain ⟨h3, hanchor, _, htrAbove⟩ := fitBdry_open_anchor_large top w S hlarge
  obtain ⟨j, hj, htr⟩ := htrig
  have hj3 := (mem_Icc.mp hj).1
  have hjlo : j < h₀ := Nat.lt_of_not_ge (fun htoo => (Nat.not_lt.mpr (htrAbove j htoo)) htr)
  have h4 : 4 ≤ h₀ := by linarith only [hjlo,hj3]
  have hc := fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh₁ hn₁ hgt₁
  have hsx := (fitBdry_open_higher_counts w S.hu1 S.hfitA S.hnotZO).1
  have hs : w.a'.length ≤ w.w_star := by linarith only [hsx]
  have hs1 := isValidSeq_length_pos w.ha'
  have hv : w.v = h₀ := by linarith only [w.huv,S.hu1]
  have hanchW : layerW c.F h₀ = w.W₁ + w.W₂ + c.X.card +
      (countGe w.a' w.u + countGe w.b' w.v - 1) := w.hWh
  rw [hv,S.hu1,countGe_one_eq_length w.ha'] at hanchW
  have hde : w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ := w.hsumΔ
  have hsafe : layerW c.F h₀ ≤ c.Δ + (countGe w.b' h₀ - (w.w_star+1-w.a'.length)) :=
    anchor_single_le hs hs1 (by linarith only [hanchW,hde])
  obtain ⟨_, _, ⟨U,V,hU,hV,_,_,_,_,hxy,_⟩⟩ := hc
  have hxy2 : w.w_star+2 ≤ countGe w.a' 2 + countGe w.b' 2 :=
    le_trans hxy (Nat.add_le_add (countGe_antitone_nat _ hU) (countGe_antitone_nat _ hV))
  have hbd := top.hbdry3 w.K_star w.hK
  change 3 * w.b_star ≤ c.D - 1 at hbd
  have hbc : 3 * w.b_star + 1 ≤ 2 * w.w_star := by
    linarith only [hbd, (c.hcomp w.K_star w.hK).hge, w.hK_card,
      Nat.sub_add_cancel (show 1 ≤ c.D from le_trans (by decide) c.hD5)]
  have h9y := hy2
  have h8 := (fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh₁ hn₁ hgt₁).1
  refine ⟨h4,h8,?_,?_⟩
  · intro h hh
    obtain ⟨hh9,hd⟩ := mem_Icc.mp hh
    have hh2 : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by decide) hh9, hd⟩
    by_contra hn
    have hss : layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star+1-w.a'.length)) := by
      by_contra hbad
      have h8h := (fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh2 hn
        (Nat.lt_of_not_ge hbad)).2.1
      linarith only [h8h,hh9]
    have hpos : c.Δ < layerW c.F h := by
      by_contra hle
      exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans (Nat.le_of_not_gt hle) (Nat.le_add_right ..)⟩
    have hdom := anchor_dom_of_le hpos hs hs1 hss
    have hwt := (fitBdry_open_filtered_mul w.b' h).trans
      (fitBdry_open_budget_pack top w hs (le_trans (by decide) hh9) hn hdom)
    have h9m := (Nat.mul_le_mul_right (countGe w.b' h) hh9).trans hwt
    linarith only [h9y,h9m,hsx,hxy2,anchor_mixed_size hpos hdom]
  · intro h hh hn hgt
    obtain ⟨_,_,U,V,hU,hV,hUV,hcases,hVlt,ht,hxy,hW⟩ :=
      fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh hn hgt
    have hne : h ≠ h₀ := fun he => (Nat.not_lt.mpr hsafe) (he ▸ hgt)
    rcases hcases with rfl | ⟨rfl,rfl,h04⟩
    · have he : h = V+1 := by linarith only [hUV]
      have hhlo : h < h₀ := lt_of_le_of_ne (by linarith only [he,hVlt]) hne
      exact ⟨V,hV,he,hhlo,ht,hxy,hW⟩
    · exact False.elim (hne (by linarith only [hUV,h4,h04]))

/-- With a higher-only blue trigger, the sole possible violating layer is the
successor of the greatest triggering blue index. -/
abbrev FitBdryHigherUnique {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) (J : ℕ) : Prop :=
  J ∈ Icc 3 c.D ∧ J + 1 < h₀ ∧ gap2Q w.w_star w.b_star J < countGe w.b' J ∧
  (∀ j ∈ Icc 2 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j → j ≤ J) ∧
  ¬ IsZOCovered c (J+1) ∧
  c.Δ + (countGe w.b' (J+1) - (w.w_star + 1 - w.a'.length)) < layerW c.F (J+1) ∧
  w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' J ∧
  layerW c.F (J+1) + w.w_star ≤ c.Δ + (countGe w.a' 2 + countGe w.b' J - 1) ∧
  (∀ h ∈ Icc 2 c.D, ¬ IsZOCovered c h → h ≠ J+1 →
    layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1))

theorem fitBdry_open_higher_unique_of_successors {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hyw : countGe w.b' 2 ≤ w.w_star+1)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    (htrig : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j)
    (hclass : FitBdryMixedSuccessors w)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 c.D) (hn₁ : ¬ IsZOCovered c h₁)
    (hgt₁ : c.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW c.F h₁) :
    ∃ J, FitBdryHigherUnique w J ∧ h₁ = J+1 := by
  classical
  have ⟨_, hanchor, hx2, hstop⟩ := fitBdry_open_anchor_large top w S hlarge
  have hs : w.a'.length ≤ w.w_star := by linarith only [S.hfitA,w.hK_card]
  have hv : w.v = h₀ := by linarith only [w.huv,S.hu1]
  have hanc : layerW c.F' h₀ + w.w_star < countGe w.a' w.u + countGe w.b' w.v - 1 := w.hW'_lt
  rw [S.hu1, hv, countGe_one_eq_length w.ha'] at hanc
  have hs1 := isValidSeq_length_pos w.ha'
  have hsl := Nat.sub_add_cancel (show 1 ≤ w.a'.length + countGe w.b' h₀ from le_trans hs1 (Nat.le_add_right ..))
  have hsy : w.w_star + 2 ≤ w.a'.length + countGe w.b' h₀ := by linarith only [hanc,hsl]
  have key {j : ℕ} (ht : gap2Q w.w_star w.b_star j < countGe w.b' j) :
      2*countGe w.b' h₀ < countGe w.b' j := by
    have hj : j < h₀ := Nat.lt_of_not_ge (fun hle => (Nat.not_lt.mpr (hstop j hle)) ht)
    have hbig : 2*w.w_star+1+w.b_star < countGe w.b' j * (j+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp ht
    by_contra hle
    have hmul := Nat.mul_le_mul (Nat.le_of_not_gt hle) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_assoc, Nat.mul_comm (countGe w.b' h₀) h₀] at hmul
    linarith only [hmul,hbig,hanchor]
  have above {h : ℕ} (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
      (hgt : c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW c.F h)
      {j : ℕ} (ht : gap2Q w.w_star w.b_star j < countGe w.b' j) : j < h := by
    obtain ⟨V,hV,_,_,_,_,hdom⟩ := hclass h hh hn hgt
    by_contra hle
    have hjh := countGe_antitone_nat w.b' (Nat.le_of_not_gt hle)
    have hyv := countGe_antitone_nat w.b' hV
    have he : countGe w.a' 2 + countGe w.b' V ≤ w.a'.length + countGe w.b' h := by
      linarith only [key ht,hsy,hx2,hyw,hyv,hjh]
    have hss := le_trans hdom (Nat.add_le_add_left (Nat.sub_le_sub_right he 1) c.Δ)
    exact (Nat.not_lt.mpr (anchor_single_le hs hs1 hss)) hgt
  obtain ⟨J,hJ,e,hJ₀,hJtr,hsize,hdom⟩ := hclass h₁ hh₁ hn₁ hgt₁
  obtain ⟨j,hj,htr⟩ := htrig
  have hj3 := (mem_Icc.mp hj).1
  have hpre := above hh₁ hn₁ hgt₁ htr
  have hJ3 : 3 ≤ J := by linarith only [e,hj3,hpre]
  have htJ := hJtr.resolve_left (show J ≠ 2 by linarith only [hJ3])
  have hJD : J ≤ c.D := by linarith only [(mem_Icc.mp hh₁).2,e]
  have hmax (k : ℕ) (_ : k ∈ Icc 2 c.D) (htr : gap2Q w.w_star w.b_star k < countGe w.b' k) : k ≤ J := by
    linarith only [above hh₁ hn₁ hgt₁ htr,e]
  refine ⟨J, ⟨mem_Icc.mpr ⟨hJ3,hJD⟩, e ▸ hJ₀, htJ, hmax, e ▸ hn₁, e ▸ hgt₁, hsize, e ▸ hdom, ?_⟩, e⟩
  intro h hh hn hne
  have hp : c.Δ < layerW c.F h := by
    by_contra hle
    exact hn ⟨0,_ ,Nat.zero_add _,Or.inl rfl,le_trans (Nat.le_of_not_gt hle) (Nat.le_add_right ..)⟩
  apply anchor_dom_of_le hp hs hs1
  by_contra hbad
  have hgt := Nat.lt_of_not_ge hbad
  obtain ⟨V,hV,hve,_,hor,_,_⟩ := hclass _ hh hn hgt
  have habove := above hh hn hgt htJ
  have hV3 : 3 ≤ V := by linarith only [hve,habove,hJ3]
  have hVtr := hor.resolve_left (show V ≠ 2 by linarith only [hV3])
  have hVD : V ≤ c.D := by linarith only [(mem_Icc.mp hh).2,hve]
  have hVJ := hmax V (mem_Icc.mpr ⟨hV,hVD⟩) hVtr
  exact hne (by linarith only [hVJ,hve,habove])

theorem fitBdry_open_higher_unique_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : 9 * countGe w.b' 2 ≤ 8*w.w_star+2)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    (htrig : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 c.D) (hn₁ : ¬ IsZOCovered c h₁)
    (hgt₁ : c.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW c.F h₁) :
    ∃ J, FitBdryHigherUnique w J ∧ h₁ = J+1 := by
  have cl := (fitBdry_open_higher_large_window_of_cap top w S hno hy2 hlarge htrig hh₁ hn₁ hgt₁).2.2.2
  exact fitBdry_open_higher_unique_of_successors top w S (by linarith only [hy2]) hlarge htrig cl hh₁ hn₁ hgt₁

/-- Between layer three and the last trigger, every blue index triggers.
All layers from two through this index are zero-offset covered. -/
theorem fitBdry_open_higher_before {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    {J : ℕ} (H : FitBdryHigherUnique w J) :
    (∀ h ∈ Icc 3 J, gap2Q w.w_star w.b_star h < countGe w.b' h) ∧
    (∀ h ∈ Icc 2 J, IsZOCovered c h) := by
  obtain ⟨hJ,hJ0,_,_,_,_,hbig,_,hother⟩ := H
  obtain ⟨_,hp,hx,_⟩ := fitBdry_open_anchor_large top w S hlarge
  have hJ3 := (mem_Icc.mp hJ).1
  have h3 := (Nat.mul_le_mul_right (countGe w.b' h₀) (show 3 ≤ h₀ by linarith only [hJ3,hJ0])).trans hp
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,(c.hcomp w.K_star w.hK).hge, w.hK_card,
      Nat.sub_add_cancel (show 1 ≤ c.D from le_trans (by decide) c.hD5)]
  have htr (h : ℕ) (hh : h ∈ Icc 3 J) : gap2Q w.w_star w.b_star h < countGe w.b' h := by
    obtain ⟨h3h, hJup⟩ := mem_Icc.mp hh
    by_contra hn
    have h4 := Nat.mul_le_mul_right (countGe w.b' h) (show 4 ≤ h+1 by linarith only [h3h])
    have hm := (Nat.mul_le_mul_left (h+1) (Nat.le_of_not_gt hn)).trans (gap2Q_mul_le ..)
    have hmono := countGe_antitone_nat w.b' hJup
    linarith only [h3,hx,hbig,h4,hm,hmono,hbc]
  refine ⟨htr,?_⟩
  intro h hh
  obtain ⟨h2h,hJup⟩ := mem_Icc.mp hh
  by_contra hn
  have hss := hother h (mem_Icc.mpr ⟨h2h,le_trans hJup (mem_Icc.mp hJ).2⟩) hn (by linarith only [hJup])
  by_cases he : h = 2
  · subst h
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,S.hfitA]
    rcases fitBdry_open_budget_two w hs hn hss with h | h <;> linarith only [hlarge,h,hbc]
  · have hh3 := lt_of_le_of_ne h2h (Ne.symm he)
    exact hn (fitBdry_blue_trig_single_slice_ZO top w h2h (htr h (mem_Icc.mpr ⟨hh3,hJup⟩)) hss).2

theorem fitBdry_open_nine_le {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (hy2 : countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2) :
    9*countGe w.b' 2 ≤ 8*w.w_star+2 := by
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  linarith only [hb, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
    (c.hcomp w.K_star w.hK).hge, w.hK_card,hy2,gap2Q_mul_le w.w_star w.b_star 2]

end Erdos561
