module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetExtract

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Reduce the available internal vertices until the red forest no longer fits.
The vertices removed from K, together with a minimum cover of the remaining
graph, then hit all high blue stars. -/
theorem fitBdry_open_red_volume_blue {N : ℕ} {G : SimpleGraph (Fin N)}
    {A B : List ℕ} (hA : IsValidSeq A) (hB : IsValidSeq B) (arr : Arrows G (starForestL A) (starForestL B))
    (K : Finset (Fin N)) {h t : ℕ} (hh : 2 ≤ h) (ht : t ≤ K.card)
    (hvol : K.card-t < excessSum A+2*A.length) :
    countGe B h ≤ t+tauAB (delIntEdges G K) 0 (h-1) := by
  by_cases hy : countGe B h ≤ t
  · exact hy.trans (Nat.le_add_right ..)
  obtain ⟨U,hUK,htU⟩ := Finset.exists_subset_card_eq ht
  let C := K \ U
  have hcard : C.card=K.card-t := (Finset.card_sdiff_of_subset hUK).trans (congrArg (K.card-·) htU)
  have hnot : C.card < excessSum A+2*A.length := hcard ▸ hvol
  have hcap := starPackCap_lt_of_not_fit hA hnot
  have hm : C ∈ [C] := List.mem_singleton_self _
  have he : [C].toFinset.erase C=∅ := Finset.erase_singleton _
  have hdrop := ns_countGe_drop_antitone hB.2.2 t h
  have hpos : 1 ≤ countGe (B.drop t) h := by
    have hlt := Nat.succ_le_of_lt (lt_of_not_ge hy)
    linarith only [hlt,hdrop,Nat.sub_add_cancel (le_of_lt (lt_of_not_ge hy))]
  have hτ := caseII_u43_m_obstruction_symm hA hB arr hm (Finset.empty_subset _) (X := U) hh
    (by simpa only [he,Finset.sdiff_empty,Finset.sum_empty,Nat.zero_add,htU] using hpos)
    (by simpa only [Finset.sum_empty,List.drop_zero] using hnot)
  dsimp only at hτ
  rw [he,Finset.sdiff_empty,Finset.sum_empty,Nat.zero_add,htU,List.drop_zero] at hτ
  have hsub : deleteVertsEdges (delIntEdges G C) U ≤ delIntEdges G K := by
    intro x y hexy
    change (delIntEdges G C).Adj x y ∧ x ∉ U ∧ y ∉ U at hexy
    obtain ⟨⟨hg,hc⟩,hx,hy'⟩ := (and_congr_left' (delIntEdges_adj G C x y)).mp hexy
    exact (delIntEdges_adj G K x y).mpr ⟨hg,fun ⟨hxK,hyK⟩ =>
      hc ⟨Finset.mem_sdiff.mpr ⟨hxK,hx⟩,Finset.mem_sdiff.mpr ⟨hyK,hy'⟩⟩⟩
  change A.length+countGe (B.drop t) h ≤ starPackCap A C.card+1+tauAB (deleteVertsEdges (delIntEdges G C) U) 0 (h-1) at hτ
  linarith only [hτ,hcap,hdrop,Nat.sub_add_cancel (le_of_lt (lt_of_not_ge hy)),tauAB_mono hsub 0 (h-1)]

/-- The additional red degree-two stars constrain the blue count at every high layer. -/
theorem fitBdry_budget_red_high {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star) {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁)
    (hx : 1 ≤ countGe w.a' 2) {h : ℕ} (hh : 2 ≤ h) :
    countGe w.b' h ≤ (2*(w.w_star+1-w.a'.length) -
      (countGe w.a' 2+(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)))+tauAB ctx.H 0 (h-1) := by
  obtain ⟨G,A,hA,arr,hdel,hsA,hgain⟩ := fitBdry_budget_red_extraction w hK hx
  let e := countGe w.a' 2+(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)
  let c := w.w_star+1-w.a'.length
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hcsmall : c ≤ w.w_star := by linarith only [hc,isValidSeq_length_pos w.ha']
  have ht : 2*c-e ≤ w.K_star.card := by linarith only [Nat.sub_le (2*c) e,hcsmall,w.hK_card]
  have heA : countGe A 2 ≤ excessSum A := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum hA (U := 2) le_rfl
  have hvol : w.K_star.card-(2*c-e) < excessSum A+2*A.length := by
    have hupper : 2*c ≤ (2*c-e)+e := by
      by_cases hle : e ≤ 2*c
      · rw [Nat.sub_add_cancel hle]
      · exact (le_of_not_ge hle).trans (Nat.le_add_left ..)
    change e ≤ countGe A 2 at hgain
    linarith only [hupper,hgain,heA,hsA,hc,w.hK_card,Nat.sub_add_cancel ht]
  have hτ := fitBdry_open_red_volume_blue hA w.hb' arr w.K_star hh ht hvol
  rw [hdel] at hτ
  exact hτ

end Erdos561
