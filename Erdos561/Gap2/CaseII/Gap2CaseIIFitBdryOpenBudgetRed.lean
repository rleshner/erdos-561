module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetExtract
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetRight

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Keeping the exact red remnant of one other component adds its degree-two
gain to the blue star packing obstruction on the distinguished component. -/
theorem fitBdry_budget_red_two_pack {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) (hx : 1 ≤ countGe w.a' 2)
    (hbad : w.K_star.card < 2*w.b'.length+excessSum w.b') :
    countGe w.a' 2 + (K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3) + w.b'.length ≤
      starPackCap w.b' w.K_star.card+1+tauAB ctx.H 0 1 := by
  obtain ⟨G,A,hA,arr,hdel,_,hgain⟩ := fitBdry_budget_red_extraction w hK hx
  have hxA := hx.trans ((Nat.le_add_right ..).trans hgain)
  have hm : w.K_star ∈ [w.K_star] := List.mem_singleton_self _
  have he : [w.K_star].toFinset.erase w.K_star=∅ := Finset.erase_singleton _
  have hτ := u43_m_obstruction_right hA w.hb' arr hm (Finset.empty_subset _) (X := ∅)
    (by decide : 2 ≤ 2) (by simpa only [Finset.sum_empty,List.drop_zero] using hxA)
    (by simpa only [he,Finset.sdiff_empty,Finset.sum_empty,Finset.card_empty,Nat.add_zero,List.drop_zero,
      Nat.add_comm (excessSum w.b')] using hbad)
  dsimp only at hτ
  rw [he,Finset.sdiff_empty,Finset.sum_empty,Finset.card_empty,Nat.add_zero,List.drop_zero,
    deleteVertsEdges_empty] at hτ
  change countGe A 2+w.b'.length ≤ starPackCap w.b' w.K_star.card+1+tauAB (delIntEdges G w.K_star) 1 0 at hτ
  rw [hdel,tauAB_swap] at hτ
  exact (Nat.add_le_add_right hgain w.b'.length).trans hτ

/-- If the first blue column does not dominate layer two, that layer keeps
both the unused blue packing capacity and the exact red component gain. -/
theorem fitBdry_budget_red_two_surplus {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁)
    (hx : 1 ≤ countGe w.a' 2) (hbad : w.K_star.card < 2*w.b'.length+excessSum w.b')
    (hns : ¬ layerW ctx.F 2+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' 2-1)) :
    layerW ctx.F 2+
      (w.w_star-starPackCap w.b' w.K_star.card + (K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)) ≤
        ctx.Δ+tauAB ctx.H 0 1 := by
  have hw : w.w_star ≤ ctx.Δ := by
    have h := w.hsumΔ
    change w.W₁+w.w_star+w.W₂+ctx.X.card=ctx.Δ at h
    linarith only [h,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le ctx.X.card]
  have hp : 1 ≤ layerW ctx.F 2 := by
    by_contra hn
    have hz := Nat.eq_zero_of_not_pos hn
    apply hns
    rw [hz,Nat.zero_add]
    exact hw.trans (Nat.le_add_right ..)
  obtain ⟨u,v,hu,hv,huv,hW⟩ := fitBdry_k0_UV_le w htop.hk0 (by decide : 1 ≤ 2) hp
  by_cases hu1 : u=1
  · have hv2 : v=2 := by linarith only [hu1,huv]
    rw [hu1,hv2,countGe_one_eq_length w.ha'] at hW
    exact (hns hW).elim
  · have hu2 : u=2 := by omega
    have hv1 : v=1 := by linarith only [hu2,huv]
    rw [hu2,hv1,countGe_one_eq_length w.hb'] at hW
    have hτ := fitBdry_budget_red_two_pack w hK hx hbad
    have hcap : starPackCap w.b' w.K_star.card ≤ w.w_star := by
      rw [w.hK_card]
      exact starPackCap_le_half w.hb' _
    have hxy : 1 ≤ countGe w.a' 2+w.b'.length := hx.trans (Nat.le_add_right ..)
    linarith only [hW,hτ,Nat.sub_add_cancel hcap,Nat.sub_add_cancel hxy]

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
