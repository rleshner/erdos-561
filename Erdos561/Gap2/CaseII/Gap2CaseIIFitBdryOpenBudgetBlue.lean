module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetComponents

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma delete_red_first {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    let R := ctx.Ks.filter (fun K => decide (K ∈ w.Ks₁))
    let B := ctx.Ks.filter (fun K => decide (K ∉ w.Ks₁))
    let G₁ := delIntEdgesList ctx.G R
    w.K_star ∈ B ∧ (B.toFinset.erase w.K_star = ctx.Ks.toFinset.erase w.K_star \ w.Ks₁) ∧
      delIntEdgesList G₁ B = delIntEdgesList ctx.G ctx.Ks ∧ Arrows G₁ (starForestL w.a') (starForestL w.b) := by
  intro R B G₁
  have hR (K : Finset (Fin ctx.N)) : K ∈ R ↔ K ∈ w.Ks₁ := by
    change K ∈ ctx.Ks.filter (fun A => decide (A ∈ w.Ks₁)) ↔ K ∈ w.Ks₁
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h)),h⟩⟩
  have hB (K : Finset (Fin ctx.N)) : K ∈ B ↔ K ∈ ctx.Ks ∧ K ∉ w.Ks₁ := by
    change K ∈ ctx.Ks.filter (fun A => decide (A ∉ w.Ks₁)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have hRfin : R.toFinset=w.Ks₁ := Finset.ext (fun K => List.mem_toFinset.trans (hR K))
  have hKnot : w.K_star ∉ w.Ks₁ := fun h => (Finset.mem_erase.mp (w.hKs₁ h)).1 rfl
  refine ⟨(hB _).mpr ⟨w.hK,hKnot⟩,?_,?_,?_⟩
  · ext K
    simp only [Finset.mem_erase,List.mem_toFinset,hB,Finset.mem_sdiff]
    tauto
  · ext x y
    simp only [G₁,delIntEdgesList_adj_iff,hR,hB]
    constructor
    · rintro ⟨⟨hG,hhR⟩,hhB⟩
      refine ⟨hG,fun K hK => ?_⟩
      by_cases hr : K ∈ w.Ks₁
      · exact hhR _ hr
      · exact hhB _ ⟨hK,hr⟩
    · rintro ⟨hG,hAll⟩
      exact ⟨⟨hG,fun K hK => hAll K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK)))⟩,
        fun K hK => hAll K hK.1⟩
  · have hlen : w.W₁ < w.a.length := by
      have hpos := isValidSeq_length_pos w.ha'
      have hlen : w.a'.length = w.a.length-w.W₁ := List.length_drop
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at hlen
      linarith only [hpos,hlen]
    have hdisjR : R.Pairwise Disjoint := ctx.hdisj.filter _
    have hrb : 0 < w.b.length := isValidSeq_length_pos w.hb
    have arr := arrows_of_comp_bipartition w.ha w.hb w.hArr R hdisjR ∅ w.Ks₁
      (by rw [hRfin]) ∅ (Finset.empty_subset _)
      (by simpa only [Finset.card_empty,Nat.add_zero,TrappedWitness.W₁] using hlen)
      (by simpa only [hRfin,Finset.sdiff_self,Finset.sum_empty,Finset.card_empty,Nat.add_zero]
          using hrb)
    rw [hRfin,Finset.sdiff_self,Finset.sdiff_self,Finset.card_empty,Finset.sum_empty,Nat.add_zero,List.drop_zero] at arr
    simpa only [deleteVertsEdges_empty,hRfin,Finset.sdiff_self,Finset.sum_empty,Finset.card_empty,
      Nat.add_zero,List.drop_zero,G₁,TrappedWitness.a',TrappedWitness.W₁] using arr

/-- The components originally placed on the red side retain their matching
capacities when a (1,h) obstruction is taken on the other components. -/
theorem fitBdry_budget_blue_multi {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {h t : ℕ} (hh : 2 ≤ h) (ht : t < w.a'.length) (htK : t ≤ w.K_star.card)
    (hy : 1 ≤ countGe w.b' h)
    (hit : starPackCapGe (w.b.drop ctx.X.card) h (w.K_star.card-t+(w.b_star-t))+
        (∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(h+1)) <
      w.W₂+countGe w.b' h) :
    w.a'.length+w.W₂+countGe w.b' h ≤ starPackCapGe (w.b.drop ctx.X.card) h (w.K_star.card-t+(w.b_star-t))+
      (∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(h+1)) + t+1+
      tauAB ctx.H 0 (h-1) := by
  let R := ctx.Ks.filter (fun K => decide (K ∈ w.Ks₁))
  let B := ctx.Ks.filter (fun K => decide (K ∉ w.Ks₁))
  let G₁ := delIntEdgesList ctx.G R
  obtain ⟨hK,hBe,hdel,hArr⟩ := delete_red_first w
  change w.K_star ∈ B at hK
  change B.toFinset.erase w.K_star = ctx.Ks.toFinset.erase w.K_star \ w.Ks₁ at hBe
  change delIntEdgesList G₁ B = delIntEdgesList ctx.G ctx.Ks at hdel
  change Arrows G₁ (starForestL w.a') (starForestL w.b) at hArr
  have hbf (K : Finset (Fin ctx.N)) (hKm : K ∈ B) :
      ∑ x ∈ K, (delIntEdgesList G₁ B).degree x ≤ bdryDef ctx.G ctx.D K := by
    rw [hdel]
    have hm := (List.mem_filter.mp hKm).1
    exact sum_degree_delIntEdgesList_le_bdryDef hm (ctx.hcomp K hm)
  have hc : countGe (w.b.drop ctx.X.card) h = w.W₂+countGe w.b' h := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) h
    change countGe w.b' h = countGe w.b h-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b h := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
      linarith only [hy,hd]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card h]
    have hpX : ctx.X.card ≤ countGe w.b h := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hne : 1 ≠ h := Nat.ne_of_lt hh
  have hdisjB : B.Pairwise Disjoint := ctx.hdisj.filter _
  have hτ := lemma43_multi_smart_symm w.ha' w.hb hArr hdisjB hK (Finset.empty_subset _)
    (X := ctx.X) hbf (by decide : 1 ≤ 1) hh htK
    (by simpa only [noTrigBCap,hne,if_false,hBe,Finset.sdiff_empty,hc,TrappedWitness.b_star] using hit)
    (by simpa only [Finset.sum_empty,Nat.zero_add,countGe_one_eq_length w.ha'] using ht)
  simp only [noTrigBCap,hne,if_false,Finset.sum_empty,Finset.sdiff_empty,Nat.add_zero,
    countGe_one_eq_length w.ha',hc,hBe,hdel] at hτ
  simpa only [Nat.add_assoc,Nat.sub_self,TrappedWitness.b_star,CaseIICtx.H] using hτ

private lemma blue_q_le_half {ctx : CaseIICtx} {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks)
    {h : ℕ} (hh : 4 ≤ h) : (K.card+bdryDef ctx.G ctx.D K)/(h+1) ≤ K.card/2 :=
  le_trans (Nat.div_le_div_left (show 3 ≤ h+1 by linarith only [hh]) (by decide : 0 < 3))
    (fitBdry_budget_q_other hK)

/-- A high non-ZO single slice can survive only when the total gain from the
originally blue components is below the reserved capacity on the distinguished component. -/
theorem fitBdry_budget_blue_cutoff {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    {h : ℕ} (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hf : layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1)) :
    let c := w.w_star+1-w.a'.length
    let Q := ∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(h+1)
    (h+1)*(w.W₂-Q+c+1) ≤ w.w_star+1+c := by
  intro c Q
  have hpack := (fitBdry_open_filtered_mul w.b' h).trans (fitBdry_open_budget_pack htop w hs hh hn hf)
  have hy4 := (Nat.mul_le_mul_right (countGe w.b' h) hh).trans hpack
  have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
  have hs1 := isValidSeq_length_pos w.ha'
  have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hb := (ctx.hK_bounds w.hK).1
  change 3*w.b_star < ctx.D at hb
  have hd := (ctx.hK_bounds w.hK).2.2.2
  change ctx.D ≤ 2*w.w_star at hd
  have ht : w.a'.length-1 < w.a'.length := Nat.sub_lt hs1 (by decide)
  have htK : w.a'.length-1 ≤ w.K_star.card := by linarith only [Nat.sub_le w.a'.length 1,hs,w.hK_card]
  have hbs : w.b_star ≤ w.a'.length-1 := by
    linarith only [hf,hpos,hsy,hy4,hb,hd,Nat.sub_add_cancel hs1]
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he : w.K_star.card-(w.a'.length-1)=w.w_star+1+c := by
    linarith only [Nat.sub_add_cancel htK,Nat.sub_add_cancel hs1,hc,w.hK_card]
  have hQ : Q ≤ w.W₂ := Finset.sum_le_sum (fun K hK => blue_q_le_half
    (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) hh)
  let m := starPackCapGe (w.b.drop ctx.X.card) h (w.w_star+1+c)
  have hy : c < countGe w.b' h := by linarith only [hf,hpos,hsy,hc]
  have hmin : w.W₂-Q+c+1 ≤ m := by
    by_contra hn'
    have hl := Nat.le_of_lt_succ (Nat.lt_of_not_ge hn')
    have hit : m+Q < w.W₂+countGe w.b' h := by linarith only [hl,hy,Nat.sub_add_cancel hQ]
    have hτ := fitBdry_budget_blue_multi w (le_trans (by decide : 2 ≤ 4) hh) ht htK
      (lt_of_le_of_lt (Nat.zero_le c) hy) (by
        simpa only [Nat.sub_eq_zero_of_le hbs,Nat.add_zero,he,m,Q] using hit)
    simp only [Nat.sub_eq_zero_of_le hbs,Nat.add_zero,he] at hτ
    change w.a'.length+w.W₂+countGe w.b' h ≤ m+Q+(w.a'.length-1)+1+tauAB ctx.H 0 (h-1) at hτ
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by
      linarith only [hτ,hf,hsy,hl,Nat.sub_add_cancel hQ,Nat.sub_add_cancel hs1,hc]⟩
  have hdiv : m ≤ (w.w_star+1+c)/(h+1) := starPackCapGe_le_div ..
  exact (Nat.mul_le_mul_left _ (le_trans hmin hdiv)).trans (Nat.mul_div_le ..)

/-- A blue component at a high single-slice obstruction forces the matching
capacity of the distinguished component to substantially exceed the common degree. -/
theorem fitBdry_budget_blue_dimension {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    {h : ℕ} (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hf : layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1))
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁) :
    7*ctx.D + 24*(w.w_star+1-w.a'.length)+20 ≤ 6*w.w_star := by
  let B := ctx.Ks.toFinset.erase w.K_star \ w.Ks₁
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/(h+1)
  let Q := ∑ K ∈ B, q K
  let c := w.w_star+1-w.a'.length
  have hdom (L) (hL : L ∈ B) : q L ≤ L.card/2 := blue_q_le_half
    (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hL).1)) hh
  have hQ : Q ≤ w.W₂ := Finset.sum_le_sum hdom
  have hR := Finset.sum_le_sum (s := B.erase K) (fun L hL => hdom L (Finset.mem_of_mem_erase hL))
  have hsumq := Finset.add_sum_erase B q hK
  have hsumw := Finset.add_sum_erase B (fun L => L.card/2) hK
  change q K+_ = Q at hsumq
  change K.card/2+_ = w.W₂ at hsumw
  have hG : K.card/2 ≤ (w.W₂-Q)+q K := by linarith only [hsumq,hsumw,hR,Nat.sub_add_cancel hQ]
  have hcut := fitBdry_budget_blue_cutoff htop w hs hh hn hf
  change (h+1)*(w.W₂-Q+c+1) ≤ w.w_star+1+c at hcut
  have h5 := Nat.mul_le_mul_right (w.W₂-Q+c+1) (Nat.succ_le_succ hh)
  have h5q := Nat.mul_le_mul_right (q K) (Nat.succ_le_succ hh)
  have hq : (h+1)*q K ≤ K.card+bdryDef ctx.G ctx.D K := Nat.mul_div_le ..
  have hm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
  have hb := (ctx.hK_bounds hm).1
  have hd := (ctx.hK_bounds hm).2.2.2
  change 7*ctx.D+24*c+20 ≤ 6*w.w_star
  linarith only [hcut,h5,h5q,hq,hG,ctx.hodd K hm,hb,hd]

end Erdos561
