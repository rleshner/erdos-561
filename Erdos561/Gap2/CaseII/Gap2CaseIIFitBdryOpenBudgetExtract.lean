module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetComponents

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma pos_head {l : List ℕ} (hl : IsValidSeq l) {u : ℕ} (hu : 1 ≤ countGe l u) : u ≤ l.headD 0 := by
  by_contra hn
  have hz : countGe l u = 0 := by
    rw [countGe_eq_card_fin,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro i _ hi
    have h := isValidSeq_antitone hl (show (⟨0,isValidSeq_length_pos hl⟩ : Fin l.length) ≤ i from
      Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhd : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons _ _ => rfl
    exact hn (le_trans hi (le_trans h (Nat.le_of_eq hhd.symm)))
  linarith only [hu,hz]

/-- Use the exact upper envelope for one originally red component. All other
components except the distinguished one are removed, and X is charged to blue. -/
theorem fitBdry_budget_red_extraction {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) (hx : 1 ≤ countGe w.a' 2) :
    ∃ (G : SimpleGraph (Fin ctx.N)) (A : List ℕ), IsValidSeq A ∧
      Arrows G (starForestL A) (starForestL w.b') ∧ delIntEdges G w.K_star=ctx.H ∧
      w.a'.length ≤ A.length ∧ countGe w.a' 2+(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3) ≤ countGe A 2 := by
  let P := ctx.Ks.filter (fun L => decide (L ≠ w.K_star))
  let R := w.Ks₁.erase K
  let g := ∑ L ∈ R, L.card/2
  let z := K.card/2
  let q := (K.card+bdryDef ctx.G ctx.D K)/3
  let a₀ := w.a.drop g
  let A := exactRemQ a₀ z (bdryDef ctx.G ctx.D K)
  let B := w.b.drop w.W₂
  let G₀ := delIntEdgesList ctx.G P
  have hP (L) : L ∈ P ↔ L ∈ ctx.Ks ∧ L ≠ w.K_star := by
    change L ∈ ctx.Ks.filter (fun L => decide (L ≠ w.K_star)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have hPm : P.toFinset=ctx.Ks.toFinset.erase w.K_star := by
    ext L
    simp only [List.mem_toFinset,hP,Finset.mem_erase,and_comm]
  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
  have hKP : K ∈ P := (hP _).mpr ⟨hKm,(Finset.mem_erase.mp (w.hKs₁ hK)).1⟩
  have hR : R ⊆ P.toFinset.erase K := by
    intro L hL
    obtain ⟨hl,hr⟩ := Finset.mem_erase.mp hL
    rw [hPm]
    exact Finset.mem_erase.mpr ⟨hl,w.hKs₁ hr⟩
  have hB : P.toFinset.erase K \ R = ctx.Ks.toFinset.erase w.K_star \ w.Ks₁ := by
    rw [hPm]
    ext L
    simp only [Finset.mem_sdiff,Finset.mem_erase,R]
    by_cases hLK : L=K
    · subst L
      constructor
      · rintro ⟨⟨hne,_⟩,_⟩
        exact (hne rfl).elim
      · rintro ⟨_,hno⟩
        exact (hno hK).elim
    · tauto
  have hg : z+g=w.W₁ := Finset.add_sum_erase w.Ks₁ (fun L => L.card/2) hK
  have haeq : a₀.drop z=w.a' := by
    change (w.a.drop g).drop z=w.a.drop w.W₁
    rw [List.drop_drop,Nat.add_comm g z,hg]
  have hbeq : B.drop ctx.X.card = w.b' := by
    change (w.b.drop w.W₂).drop ctx.X.card = w.b.drop (w.W₂+ctx.X.card)
    rw [List.drop_drop]
  have hlen (l : List ℕ) (n : ℕ) (hp : 1 ≤ (l.drop n).length) : n < l.length := by
    rw [List.length_drop] at hp
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at hp
    exact (by decide : ¬ (1 ≤ (0 : ℕ))) hp
  have ha₀ : IsValidSeq a₀ := by
    have hp := isValidSeq_length_pos w.ha'
    rw [← haeq] at hp
    have hl := hlen _ _ hp
    have hp₀ : 1 ≤ a₀.length := le_trans (Nat.succ_le_succ (Nat.zero_le z)) hl
    exact isValidSeq_drop w.ha g (hlen _ _ hp₀)
  have hBpos := isValidSeq_length_pos w.hb'
  rw [← hbeq] at hBpos
  have hXB := hlen _ _ hBpos
  have hBlen : 1 ≤ B.length := le_trans (Nat.succ_le_succ (Nat.zero_le ctx.X.card)) hXB
  have hBv : IsValidSeq B := isValidSeq_drop w.hb w.W₂ (hlen _ _ hBlen)
  have hd := ns_countGe_drop_antitone ha₀.2.2 z 2
  rw [haeq] at hd
  have hz : z ≤ countGe a₀ 2 := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
    linarith only [hx,hd]
  have hca : countGe a₀ 2=z+countGe w.a' 2 := by linarith only [hd,Nat.sub_add_cancel hz]
  have hq : q ≤ z := fitBdry_budget_q_other hKm
  have hhead := pos_head ha₀ (show 1 ≤ countGe a₀ 2 by linarith only [hx,hca,Nat.zero_le z])
  have hrem := exactRemQCount_ge_sub a₀ z (bdryDef ctx.G ctx.D K) le_rfl hhead
  have hqe : gap2Q z (bdryDef ctx.G ctx.D K) 2=q := by
    change (2*(K.card/2)+1+bdryDef ctx.G ctx.D K)/3 = _
    rw [← ctx.hodd K hKm]
  rw [hqe,min_eq_right hq] at hrem
  have hgain : countGe w.a' 2+(z-q) ≤ exactRemQCount a₀ z (bdryDef ctx.G ctx.D K) 2 := by
    linarith only [hrem,hca,Nat.sub_add_cancel hq,Nat.sub_add_cancel (le_trans hq hz)]
  have hp1 := le_trans (le_trans hx (le_trans (Nat.le_add_right ..) hgain))
    (exactRemQCount_antitone a₀ z (bdryDef ctx.G ctx.D K) (by decide : 1 ≤ 2))
  have hA : IsValidSeq A := isValidSeq_exactRemQ a₀ z (bdryDef ctx.G ctx.D K) hp1
  have hdA := exactRemQCount_ge_drop a₀ ha₀ z (bdryDef ctx.G ctx.D K) (v := 1) le_rfl
  rw [haeq,countGe_one_eq_length w.ha'] at hdA
  have hsA : w.a'.length ≤ A.length := by
    rw [← countGe_one_eq_length hA]
    exact le_trans hdA (Nat.le_of_eq (countGe_exactRemQ a₀ z _ le_rfl).symm)
  have hβ : (∑ L ∈ P.toFinset.erase K \ R,L.card/2)=w.W₂ := by rw [hB]; rfl
  have hα : (∑ L ∈ R,L.card/2)+(∅ : Finset (Fin ctx.N)).card=g := Nat.add_zero _
  have hAr := arrows_exactRemQ_single_left w.ha w.hb w.hArr hKP hR (X := ∅) (ctx.hodd _ hKm)
    (sum_degree_delIntEdgesList_le_bdryDef hKP (ctx.hcomp _ hKm))
    (by rw [hα]; exact isValidSeq_length_pos ha₀)
    (by rw [hβ]; exact hBlen) (by rw [hα]; exact hp1)
  dsimp only at hAr
  rw [hα,hβ,deleteVertsEdges_empty] at hAr
  change Arrows G₀ (starForestL A) (starForestL B) at hAr
  have hAX := arrows_deleteVertsEdges_right hA hBv hAr ctx.X hXB
  rw [hbeq] at hAX
  refine ⟨_,A,hA,hAX,?_,hsA,le_trans hgain (Nat.le_of_eq (countGe_exactRemQ a₀ z _ (by decide : 1 ≤ 2)).symm)⟩
  ext x y
  simp only [delIntEdges_adj,deleteVertsEdges,CaseIICtx.H,G₀,delIntEdgesList_adj_iff,hP]
  constructor
  · rintro ⟨⟨⟨hG,hP'⟩,hx',hy'⟩,hK'⟩
    refine ⟨⟨hG,fun L hLm => ?_⟩,hx',hy'⟩
    by_cases heq : L=w.K_star
    · simpa only [heq] using hK'
    · exact hP' L ⟨hLm,heq⟩
  · rintro ⟨⟨hG,hh⟩,hx',hy'⟩
    exact ⟨⟨⟨hG,fun L hLm => hh L hLm.1⟩,hx',hy'⟩,hh _ w.hK⟩

end Erdos561
