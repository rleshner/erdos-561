module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetExtract
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiPack

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma drop_count_le_rem {a : List ℕ} (ha : IsValidSeq a) (v c D u : ℕ) :
    countGe (a.drop c) u ≤ remCountAt a v c D 0 u := by
  rw [ns_countGe_drop_antitone ha.2.2]
  by_cases hp : 0 < countGe a u
  · exact remCountAt_ge_sub_c a v c D u (le_headD_of_countGe_pos ha hp)
  · rw [Nat.eq_zero_of_not_pos hp,Nat.zero_sub]
    exact Nat.zero_le _

/-- The simultaneous component split only uses the degree and boundary fields.
Its coloring certificates can take blue cap D, by coloring every edge blue. -/
private lemma split_certificate {ctx : CaseIICtx} {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    LovaszComp ctx.G ctx.D ctx.α ctx.D K := by
  have hc := ctx.hcomp K hK
  have hi : inducedOn ctx.G K ≤ ctx.G := fun _ _ h => h.2.2
  have hcol : HasABColoring (inducedOn ctx.G K) ctx.α ctx.D := by
    refine ⟨⊥,bot_le,fun _ => by simp only [IsIsolated.bot, IsIsolated.degree_eq_zero, zero_le],fun v => ?_⟩
    exact le_trans (degree_le_of_le (le_trans sdiff_le hi)) (ctx.hdegG v)
  exact { hconn := hc.hconn, hodd := hc.hodd, hge := hc.hge, hge_odd := hc.hge_odd,
          hdeg_G := hc.hdeg_G, hb_le := hc.hb_le, hb_par := hc.hb_par, hab_lt := hc.hab_lt,
          hcol_b0 := fun _ _ _ => hasABColoring_mono (deleteVertsEdges_le _ _) hcol,
          hcol_bpos := fun _ => hcol }

/-- Split all components other than the distinguished one simultaneously. The red
remnant respects both the matching budget and the vertex budget at every height. -/
theorem fitBdry_open_wide_red_remnant {ctx : CaseIICtx} {j : ℕ} (w : TrappedWitness ctx j) :
    ∃ (G : SimpleGraph (Fin ctx.N)) (A : List ℕ), IsValidSeq A ∧
      Arrows G (starForestL A) (starForestL w.b') ∧ delIntEdges G w.K_star = ctx.H ∧
      w.a'.length ≤ A.length ∧ ∀ u, 1 ≤ u →
        countGe w.a u - (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) / (u+1) ≤ countGe A u := by
  let P := ctx.Ks.filter (fun L => decide (L ≠ w.K_star))
  let R := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)
  let B := ∑ K ∈ P.toFinset \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)
  let G₀ := delIntEdgesList ctx.G P
  let A := exactRemSeq w.a R w.W₁ ctx.D 0
  let E := exactRemSeq w.b B w.W₂ ctx.D 0
  let b := w.b.drop w.W₂
  have hP (L) : L ∈ P ↔ L ∈ ctx.Ks ∧ L ≠ w.K_star := by
    change L ∈ ctx.Ks.filter (fun L => decide (L ≠ w.K_star)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have hPm : P.toFinset = ctx.Ks.toFinset.erase w.K_star := by
    ext L
    simp only [List.mem_toFinset,hP,Finset.mem_erase,and_comm]
  have hsub : w.Ks₁ ⊆ P.toFinset := hPm.symm ▸ w.hKs₁
  have hsum : (∑ K ∈ P.toFinset \ w.Ks₁, K.card/2) = w.W₂ := by rw [hPm]; rfl
  have hbeq : b.drop ctx.X.card = w.b' := by
    change (w.b.drop w.W₂).drop ctx.X.card = w.b.drop (w.W₂+ctx.X.card)
    rw [List.drop_drop]
  have hXb : ctx.X.card < b.length := by
    have hp := isValidSeq_length_pos w.hb'
    rw [← hbeq,List.length_drop] at hp
    exact Nat.lt_of_sub_pos hp
  have hbpos : 1 ≤ b.length := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hXb
  have hb : IsValidSeq b := isValidSeq_drop w.hb w.W₂ (by
    change 0 < (w.b.drop w.W₂).length at hbpos
    rw [List.length_drop] at hbpos
    exact Nat.lt_of_sub_pos hbpos)
  have hA1 := drop_count_le_rem w.ha R w.W₁ ctx.D 1
  change countGe w.a' 1 ≤ _ at hA1
  rw [countGe_one_eq_length w.ha'] at hA1
  have hE1 := drop_count_le_rem w.hb B w.W₂ ctx.D 1
  change countGe b 1 ≤ _ at hE1
  rw [countGe_one_eq_length hb] at hE1
  have hApos := le_trans (isValidSeq_length_pos w.ha') hA1
  have hEpos := le_trans hbpos hE1
  have hAv : IsValidSeq A := isValidSeq_exactRemSeq _ _ _ _ _ hApos
  have hEv : IsValidSeq E := isValidSeq_exactRemSeq _ _ _ _ _ hEpos
  have hsplit := arrows_comp_split_exact w.ha w.hb w.hArr P (ctx.hdisj.filter _)
    (fun K hK => split_certificate ((hP K).mp hK).1) w.Ks₁ hsub hApos (by rw [hsum]; exact hEpos)
  rw [hsum] at hsplit
  change Arrows G₀ (starForestL A) (starForestL E) at hsplit
  have harr : Arrows G₀ (starForestL A) (starForestL b) := by
    intro S hS
    refine (hsplit S hS).imp_right (starForestL_isContained_of_countGe_le hb hEv (fun u hu => ?_))
    rw [show countGe E u = _ from countGe_exactRemSeq w.b B w.W₂ ctx.D 0 hu]
    exact drop_count_le_rem w.hb B w.W₂ ctx.D u
  have hAX := arrows_deleteVertsEdges_right hAv hb harr ctx.X hXb
  rw [hbeq] at hAX
  refine ⟨_,A,hAv,hAX,?_,?_,?_⟩
  · ext x y
    simp only [delIntEdges_adj,deleteVertsEdges,CaseIICtx.H,G₀,delIntEdgesList_adj_iff,hP]
    constructor
    · rintro ⟨⟨⟨hG,hP'⟩,hx',hy'⟩,hK'⟩
      refine ⟨⟨hG,fun L hLm => ?_⟩,hx',hy'⟩
      by_cases heq : L=w.K_star
      · simpa only [heq] using hK'
      · exact hP' L ⟨hLm,heq⟩
    · rintro ⟨⟨hG,hh⟩,hx',hy'⟩
      exact ⟨⟨⟨hG,fun L hLm => hh L hLm.1⟩,hx',hy'⟩,hh _ w.hK⟩
  · rw [← countGe_one_eq_length hAv]
    exact le_trans hA1 (Nat.le_of_eq (countGe_exactRemSeq w.a R w.W₁ ctx.D 0 le_rfl).symm)
  · intro u hu
    rw [show countGe A u = _ from countGe_exactRemSeq w.a R w.W₁ ctx.D 0 hu]
    by_cases hp : 0 < countGe w.a u
    · exact remCountAt_ge_sub_div w.a R w.W₁ ctx.D u (le_headD_of_countGe_pos w.ha hp)
    · rw [Nat.eq_zero_of_not_pos hp,Nat.zero_sub]
      exact Nat.zero_le _

/-- At height three, each four absorbed stars cost at least sixteen vertices,
and the total vertex budget is at most three times the matching budget. -/
theorem fitBdry_open_wide_red_extraction {ctx : CaseIICtx} (_top : CaseIITopData ctx)
    {j : ℕ} (w : TrappedWitness ctx j) (hx : 1 ≤ countGe w.a' 3) :
    ∃ (G : SimpleGraph (Fin ctx.N)) (A : List ℕ), IsValidSeq A ∧
      Arrows G (starForestL A) (starForestL w.b') ∧ delIntEdges G w.K_star = ctx.H ∧
      w.a'.length ≤ A.length ∧ w.W₁ + 4*countGe w.a' 3 ≤ 4*countGe A 3 := by
  obtain ⟨G,A,hA,hArr,hG,hlen,hall⟩ := fitBdry_open_wide_red_remnant w
  refine ⟨G,A,hA,hArr,hG,hlen,?_⟩
  let R := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)
  have hR : R ≤ 3*w.W₁ := by
    change _ ≤ 3 * ∑ K ∈ w.Ks₁, K.card/2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K hK
    have hm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
    obtain ⟨hb,_,hz,hD⟩ := ctx.hK_bounds hm
    have ho := ctx.hodd K hm
    linarith only [hb,hz,hD,ho]
  have hd := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 3
  change countGe w.a' 3 = countGe w.a 3-w.W₁ at hd
  have hw : w.W₁ ≤ countGe w.a 3 := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
    linarith only [hx,hd]
  have h := hall 3 (by decide)
  change countGe w.a 3 - R/4 ≤ countGe A 3 at h
  have hmul := Nat.div_mul_le_self R 4
  have hr : R/4 ≤ countGe w.a 3 := by linarith only [hR,hmul,hw]
  linarith only [h,hd,Nat.sub_add_cancel hw,Nat.sub_add_cancel hr,hR,hmul]

end Erdos561
