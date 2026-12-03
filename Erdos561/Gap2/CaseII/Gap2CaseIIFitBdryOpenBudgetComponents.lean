module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetOne

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma fitBdry_budget_q_other {ctx : CaseIICtx} {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    (K.card+bdryDef ctx.G ctx.D K)/3 ≤ K.card/2 := by
  obtain ⟨hb,_,_,hd⟩ := ctx.hK_bounds hK
  have hm := Nat.mul_div_le (K.card+bdryDef ctx.G ctx.D K) 3
  have ho := ctx.hodd K hK
  by_contra hn
  have hp := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
  linarith only [hp,hb,hd,hm,ho]

@[expose] noncomputable def fitBdry_budget_other_credit {ctx : CaseIICtx} {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) : ℕ :=
  ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card/2 - (K.card + bdryDef ctx.G ctx.D K)/3)

/-- At the (2,2) slice, every other component saves the difference between its
matching capacity and its capacity for stars of size at least two. -/
@[expose] noncomputable def fitBdry_budget_component_credit {ctx : CaseIICtx} {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) : ℕ :=
  w.w_star - (w.K_star.card + w.b_star/2)/3 +
    ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card/2 - (K.card + bdryDef ctx.G ctx.D K)/3)

theorem fitBdry_budget_component_surplus {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hx : 1 ≤ countGe w.a' 2)
    (hf : layerW ctx.F 3+w.w_star ≤ ctx.Δ+(countGe w.a' 2+countGe w.b' 2-1)) :
    layerW ctx.F 3 + fitBdry_budget_component_credit w ≤ ctx.Δ+tauAB ctx.H 1 1 := by
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/3
  let rest := ctx.Ks.toFinset.erase w.K_star
  let B := rest \ w.Ks₁
  let p := (w.K_star.card + w.b_star/2)/3
  let m := starPackCapGe (w.b.drop ctx.X.card) 2 (w.K_star.card + w.b_star/2)
  have hm : m ≤ p := starPackCapGe_le_div ..
  let R := ∑ K ∈ w.Ks₁, q K
  let Q := ∑ K ∈ B, q K
  have Rle : R ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))))
  have Qle : Q ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)))
  have hsum : (∑ K ∈ rest, (K.card/2 - q K))+R+Q = w.W₁+w.W₂ := by
    have hparts := Finset.sum_sdiff (f := q) w.hKs₁
    have hparts' := Finset.sum_sdiff (f := fun K => K.card/2) w.hKs₁
    change Q+R = ∑ K ∈ rest, q K at hparts
    change w.W₂+w.W₁ = ∑ K ∈ rest, K.card/2 at hparts'
    rw [Nat.add_assoc, Nat.add_comm R Q, hparts, ← Finset.sum_add_distrib]
    calc ∑ K ∈ rest, (K.card/2-q K+q K) = ∑ K ∈ rest, K.card/2 :=
      Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel
        (fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))))
      _ = w.W₁+w.W₂ := by rw [← hparts', Nat.add_comm]
  have hqfull : p ≤ gap2Q w.w_star w.b_star 2 := by
    change (w.K_star.card+w.b_star/2)/3 ≤ (2*w.w_star+1+w.b_star)/3
    rw [w.hK_card]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.div_le_self ..) _)
  have hw : p ≤ w.w_star := by
    have hq := gap2Q_mul_le w.w_star w.b_star 2
    have hb := fitBdry_bstar_lt_wstar htop w
    linarith only [hqfull,hq,hb]
  have hca : countGe w.a 2 = w.W₁ + countGe w.a' 2 := by
    have hd := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    change countGe w.a' 2 = countGe w.a 2-w.W₁ at hd
    have hp : w.W₁ ≤ countGe w.a 2 := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hx,hd]
    linarith only [hd,Nat.sub_add_cancel hp]
  have hcb : countGe (w.b.drop ctx.X.card) 2 = w.W₂ + countGe w.b' 2 := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) 2
    change countGe w.b' 2 = countGe w.b 2-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b 2 := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hy,hd,Nat.zero_le (gap2Q w.w_star w.b_star 2)]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card 2]
    have hpX : ctx.X.card ≤ countGe w.b 2 := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hK => sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  have hB : m+Q < countGe (w.b.drop ctx.X.card) 2 := by linarith only [hm,hqfull,hy,hcb,Qle]
  have hA : R < countGe w.a 2 := by linarith only [Rle,hca,hx]
  have hτ := lemma43_multi_smart_symm w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁
    (X := ctx.X) hbf (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (Nat.zero_le w.K_star.card)
    (by simpa only [Nat.sub_zero, noTrigBCap, if_true, m, Q, q, B, rest, TrappedWitness.b_star, Nat.reduceAdd] using hB)
    (by simpa only [Nat.add_zero] using hA)
  change countGe w.a 2 + countGe (w.b.drop ctx.X.card) 2 ≤ m+R+Q+0+1+tauAB ctx.H 1 1 at hτ
  change layerW ctx.F 3 + (w.w_star - p + ∑ K ∈ rest, (K.card/2-q K)) ≤ ctx.Δ + tauAB ctx.H 1 1
  have hxy : 1 ≤ countGe w.a' 2 + countGe w.b' 2 := le_trans hx (Nat.le_add_right ..)
  linarith only [hτ,hf,hca,hcb,hsum,hm,Nat.sub_add_cancel hw,Nat.sub_add_cancel hxy]

theorem fitBdry_budget_component_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.w_star-gap2Q w.w_star w.b_star 2 ≤ fitBdry_budget_component_credit w := by
  have hp : (w.K_star.card+w.b_star/2)/3 ≤ gap2Q w.w_star w.b_star 2 := by
    rw [w.hK_card]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.div_le_self ..) _)
  exact le_trans (Nat.sub_le_sub_left hp _) (Nat.le_add_right ..)

/-- Recoloring all other components blue makes their gains available also at layer two. -/
theorem fitBdry_budget_all_blue_surplus {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hy : 1 ≤ countGe w.b' 2)
    (hf : layerW ctx.F 2+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' 2-1))
    (htrigger : starPackCapGe (w.b.drop ctx.X.card) 2 (w.K_star.card+w.b_star) +
        (∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card+bdryDef ctx.G ctx.D K)/3) <
          countGe (w.b.drop ctx.X.card) 2) :
    layerW ctx.F 2 + (w.w_star-gap2Q w.w_star w.b_star 2 + fitBdry_budget_other_credit w) ≤
      ctx.Δ+tauAB ctx.H 0 1 := by
  let m := starPackCapGe (w.b.drop ctx.X.card) 2 (w.K_star.card+w.b_star)
  let rest := ctx.Ks.toFinset.erase w.K_star
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/3
  let Q := ∑ K ∈ rest, q K
  have hqle : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by
    have hb := (ctx.hK_bounds w.hK).1
    have hd := (ctx.hK_bounds w.hK).2.2.2
    change 3*w.b_star < ctx.D at hb
    change ctx.D ≤ 2*w.w_star at hd
    have hq := gap2Q_mul_le w.w_star w.b_star 2
    linarith only [hb,hd,hq]
  have hm : m ≤ gap2Q w.w_star w.b_star 2 := by
    have hl := starPackCapGe_le_div (w.b.drop ctx.X.card) 2 (w.K_star.card+w.b_star)
    change starPackCapGe (w.b.drop ctx.X.card) 2 (w.K_star.card+w.b_star) ≤ _
    simpa only [w.hK_card, gap2Q] using hl
  have hsum : fitBdry_budget_other_credit w+Q=w.W₁+w.W₂ := by
    change (∑ K ∈ rest, (K.card/2-q K))+(∑ K ∈ rest, q K)=w.W₁+w.W₂
    rw [← Finset.sum_add_distrib]
    have hparts := Finset.sum_sdiff (f := fun K => K.card/2) w.hKs₁
    change w.W₂+w.W₁ = ∑ K ∈ rest, K.card/2 at hparts
    calc (∑ K ∈ rest, (K.card/2-q K+q K)) = ∑ K ∈ rest, K.card/2 :=
           Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel
             (fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))))
      _ = w.W₁+w.W₂ := by rw [← hparts, Nat.add_comm]
  have hs := isValidSeq_length_pos w.ha'
  have hca : countGe w.a 1 = w.W₁ + w.a'.length := by
    rw [countGe_one_eq_length w.ha]
    have hd : w.a'.length = w.a.length - w.W₁ := List.length_drop
    have hp : w.W₁ ≤ w.a.length := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
      linarith only [hd,hs]
    linarith only [hd,Nat.sub_add_cancel hp]
  have hcb : countGe (w.b.drop ctx.X.card) 2 = w.W₂ + countGe w.b' 2 := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) 2
    change countGe w.b' 2 = countGe w.b 2-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b 2 := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
      linarith only [hy,hd]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card 2]
    have hpX : ctx.X.card ≤ countGe w.b 2 := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hK => sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  have hτ := lemma43_multi_smart_symm w.ha w.hb w.hArr ctx.hdisj w.hK (Finset.empty_subset _)
    (X := ctx.X) hbf (by decide : 1 ≤ 1) (by decide : 2 ≤ 2) (Nat.zero_le w.K_star.card)
    (by simpa only [Nat.sub_zero, noTrigBCap, show (1 : ℕ) ≠ 2 by decide, if_false, Finset.sdiff_empty,
      Nat.reduceAdd, TrappedWitness.b_star] using htrigger)
    (by simp only [Finset.sum_empty, Nat.add_zero]; linarith only [hca,hs,Nat.zero_le w.W₁])
  simp only [Finset.sum_empty, Nat.add_zero, Finset.sdiff_empty, Nat.sub_zero, noTrigBCap,
    show (1 : ℕ) ≠ 2 by decide, if_false, Nat.reduceAdd] at hτ
  change countGe w.a 1 + countGe (w.b.drop ctx.X.card) 2 ≤ m+Q+1+tauAB ctx.H 0 1 at hτ
  have hxy : 1 ≤ w.a'.length + countGe w.b' 2 := le_trans hs (Nat.le_add_right ..)
  linarith only [hτ,hf,hca,hcb,hsum,hm,Nat.sub_add_cancel hqle,Nat.sub_add_cancel hxy]

private lemma budget_add_sub (n p : ℕ) : n ≤ n-p+p := by
  by_cases hp : p ≤ n
  · rw [Nat.sub_add_cancel hp]
  · exact le_trans (le_of_not_ge hp) (Nat.le_add_left ..)

theorem fitBdry_budget_other_gain {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.b_star ≤ 6*fitBdry_budget_other_credit w+1 := by
  by_cases hb : 1 ≤ w.b_star
  swap
  · exact le_trans (le_of_not_ge hb) (Nat.le_add_left ..)
  have hm : w.b_star ∈ ctx.Ks.map (bdryDef ctx.G ctx.D) := List.mem_map.mpr ⟨_,w.hK,rfl⟩
  have hKs := htop.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem hm))
  let rest := ctx.Ks.toFinset.erase w.K_star
  have hcard : 1 ≤ rest.card := by
    have he := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup ctx.hnd] at he
    change (ctx.Ks.toFinset.erase w.K_star).card+1 = _ at he
    change 1 ≤ (ctx.Ks.toFinset.erase w.K_star).card
    linarith only [he,hKs]
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hcard
  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)
  have hKb := ctx.hK_bounds hKm
  let g := fun A : Finset (Fin ctx.N) => A.card/2-(A.card+bdryDef ctx.G ctx.D A)/3
  have hgain : w.b_star ≤ 6*g K+1 := by
    change w.b_star ≤ 6*(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)+1
    nth_rw 2 [ctx.hodd K hKm]
    exact (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds w.hK).1 hKb.2.2.2 hKb.1).2
  have hle := Finset.single_le_sum (f := g) (fun A _ => Nat.zero_le (g A)) hK
  change w.b_star ≤ 6*(∑ A ∈ rest, g A)+1
  linarith only [hgain,hle]

theorem fitBdry_budget_third {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.w_star ≤ 3*fitBdry_budget_component_credit w+1 := by
  let p := (w.K_star.card+w.b_star/2)/3
  have hp : 3*p ≤ 2*w.w_star+1+w.b_star/2 := by
    have hb := Nat.mul_div_le (w.K_star.card+w.b_star/2) 3
    rwa [← w.hK_card]
  have hmain : 2*w.w_star ≤ 6*(w.w_star-p+fitBdry_budget_other_credit w)+3 := by
    linarith only [hp,fitBdry_budget_other_gain htop w,budget_add_sub w.w_star p,Nat.mul_div_le w.b_star 2]
  change w.w_star ≤ 3*(w.w_star-p+fitBdry_budget_other_credit w)+1
  by_contra hn
  linarith only [Nat.succ_le_of_lt (Nat.lt_of_not_ge hn),hmain]

private theorem budget_two_other_gains {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hm : 3 ≤ ctx.Ks.length) : 2*w.b_star ≤ 6*fitBdry_budget_other_credit w+2 := by
  let rest := ctx.Ks.toFinset.erase w.K_star
  let g := fun K : Finset (Fin ctx.N) => K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3
  have hcard : 2 ≤ rest.card := by
    change 2 ≤ (ctx.Ks.toFinset.erase w.K_star).card
    have he := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup ctx.hnd] at he
    linarith only [he,hm]
  have hrest : rest.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcard)
  obtain ⟨K,hK⟩ := hrest
  have hed := Finset.card_erase_add_one hK
  have hepos : 0 < (rest.erase K).card := by linarith only [hed,hcard]
  obtain ⟨L,hL⟩ := Finset.card_pos.mp hepos
  have hg (A : Finset (Fin ctx.N)) (hA : A ∈ rest) : w.b_star ≤ 6*g A+1 := by
    have hAm := List.mem_toFinset.mp (Finset.mem_of_mem_erase hA)
    have hAb := ctx.hK_bounds hAm
    have hx := (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds w.hK).1 hAb.2.2.2 hAb.1).2
    change w.b_star ≤ 6*(A.card/2-(A.card+bdryDef ctx.G ctx.D A)/3)+1
    nth_rw 2 [ctx.hodd A hAm]
    exact hx
  have he1 := Finset.add_sum_erase rest g hK
  have he2 := Finset.add_sum_erase (rest.erase K) g hL
  change 2*w.b_star ≤ 6*(∑ A ∈ rest, g A)+2
  linarith only [hg K hK,hg L (Finset.mem_of_mem_erase hL),he1,he2,
    Nat.zero_le (∑ A ∈ (rest.erase K).erase L, g A)]

/-- The prefix packing pays the entire high-layer cost once the two credits
cover half of the available degree sum, with the mandatory first three tiers removed. -/
theorem fitBdry_budget_component_pay {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1))
    {S₂ : ℕ}
    (hpay : w.w_star+w.b_star ≤ 6*(S₂+fitBdry_budget_other_credit w)+7) :
    (∑ h ∈ T, fitBdry_open_budget_cost w h)+1 ≤ S₂+fitBdry_budget_component_credit w+ctx.Bonus := by
  by_cases hne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.zero_add]
    exact le_trans ctx.hBonus_pos (Nat.le_add_left ..)
  by_cases hE : excessSum w.a' ≤ w.w_star+1-w.a'.length
  swap
  · have hzero : ∀ h ∈ T, fitBdry_open_budget_cost w h=0 := fun h _ => by
      dsimp only [fitBdry_open_budget_cost]
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hE), Nat.zero_min]
    rw [Finset.sum_eq_zero hzero,Nat.zero_add]
    exact le_trans ctx.hBonus_pos (Nat.le_add_left ..)
  let r := T.min' hne
  have hrm := T.min'_mem hne
  have hr : 4 ≤ r := (Finset.mem_Icc.mp (hsub hrm)).1
  have hypos : 1 ≤ countGe w.b' r := by
    by_contra hy
    have hz : countGe w.b' r = 0 := Nat.eq_zero_of_not_pos hy
    have hf := hss _ hrm
    change layerW ctx.F r+w.w_star ≤ _ at hf
    rw [hz, Nat.add_zero] at hf
    have hle : layerW ctx.F r ≤ ctx.Δ := by linarith only [hf,hs,Nat.sub_le w.a'.length 1]
    exact hn _ hrm ⟨0,r-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩
  have hrsub : 3 ≤ r-1 := (Nat.le_sub_one_iff_lt (lt_of_lt_of_le (by decide : 0 < 4) hr)).mpr hr
  have h3 : 3 ≤ (r-1)*countGe w.b' r := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul hrsub hypos
  have hsum := fitBdry_open_budget_total_cost htop w hs hE T hsub hne hn hss
  let p := (w.K_star.card+w.b_star/2)/3
  have hp : 3*p ≤ 2*w.w_star+1+w.b_star/2 := by
    have hb := Nat.mul_div_le (w.K_star.card+w.b_star/2) 3
    rwa [← w.hK_card]
  have hw : w.w_star ≤ w.w_star-p+p := budget_add_sub _ _
  change (∑ h ∈ T, fitBdry_open_budget_cost w h)+1 ≤
    S₂+(w.w_star-p+fitBdry_budget_other_credit w)+ctx.Bonus
  change (r-1)*countGe w.b' r + _ + _ ≤ w.w_star at hsum
  linarith only [hpay,hp,hw,h3,hsum,Nat.mul_div_le w.b_star 2,ctx.hBonus_pos,
    Nat.zero_le (T.card*excessSum w.a')]

/-- Any three components pay the single-slice two-layer budget. The same
payment applies when twice the distinguished boundary is at most its matching capacity plus four. -/
theorem fitBdry_budget_single_component_pay {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1))
    (hcase : 3 ≤ ctx.Ks.length ∨ 2*w.b_star ≤ w.w_star+4) :
    (∑ h ∈ T, fitBdry_open_budget_cost w h)+1 ≤
      (w.w_star-gap2Q w.w_star w.b_star 2)+fitBdry_budget_component_credit w+ctx.Bonus := by
  apply fitBdry_budget_component_pay htop w hs T hsub hn hss
  let q := gap2Q w.w_star w.b_star 2
  have hq : 3*q ≤ 2*w.w_star+1+w.b_star := gap2Q_mul_le ..
  have hw : w.w_star ≤ w.w_star-q+q := budget_add_sub _ _
  change w.w_star+w.b_star ≤ 6*(w.w_star-q+fitBdry_budget_other_credit w)+7
  rcases hcase with hm|hb
  · have hg := budget_two_other_gains w hm
    have hbl := fitBdry_bstar_lt_wstar htop w
    linarith only [hg,hq,hw,hbl]
  · linarith only [hb,hq,hw,fitBdry_budget_other_gain htop w]

end Erdos561
