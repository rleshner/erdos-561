module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub2D4
public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD4
import all Erdos561.Gap3.Leaf2.Gap3Leaf2Sub2D4
import all Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD4

public section

open SimpleGraph Finset
namespace Erdos561
open scoped Classical

theorem sub2_degree_four_by_width (ctx : Sub2Ctx) (hD : ctx.D = 4)
    (hb : bdryDef ctx.G ctx.D ctx.K_star = 0) (hr : ctx.r + 2 ≤ ctx.w)
    (hIH : IH_shift_k0 (targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0)))
    (he : ctx.D * ctx.Δ + (ctx.D - bdryDef ctx.G ctx.D ctx.K_star) / 2 +
      ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (hW : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) (ctx.D + 1) ≤ 1)
    (h2 : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 2 ≤ ctx.Δ +
      layerW (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ)
        (finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X)) 0) 2)
    (hhit : ∃ h ∈ Finset.Icc 3 ctx.D,
      max (countGe ctx.a_top h + ctx.b_top.length - 1) (countGe ctx.a_top (h-1)) <
        layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h) :
    targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0) ≤ ctx.G.edgeSet.ncard := by
  let F := shiftFam ctx.n ctx.m ctx.d ctx.S 0
  let F' := shiftFam ctx.n ctx.m (ctx.d + ctx.Δ)
    (finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X)) 0
  by_cases h4 : layerW F 4 ≤ ctx.Δ
  · have h1 : layerW F 1 ≤ ctx.Δ + layerW F' 1 := ctx.h1T
    have h3 : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra! h3
      apply ctx.hTne
      intro h hh
      have hi := Finset.mem_Icc.mp hh
      have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4.trans (Nat.le_add_right ..)
    let Ks := [ctx.K_star]
    have hc : ∀ K ∈ Ks, OddDegDComp ctx.G 4 K := by
      intro K hK
      rw [List.mem_singleton.mp hK, ← hD]
      exact ctx.hK
    have hw : (ctx.K_star.card - 1) / 2 = ctx.K_star.card / 2 := by
      have := oddDegDComp_card_eq ctx.hK
      omega
    have hΔ : (Ks.map (fun K => (K.card - 1) / 2)).sum + ctx.X.card = ctx.Δ := by
      simp only [Ks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw]
    have hd := delIntEdgesList_edges_oddDegD ctx.G Ks (List.pairwise_singleton ..) hc
    have hb4 : bdryDef ctx.G 4 ctx.K_star = 0 := hD ▸ hb
    have hcost : (Ks.map (fun K => (4 - bdryDef ctx.G 4 K) / 2)).sum = 2 := by
      simp [Ks, hb4]
    have hX : 4 * ctx.X.card + ctx.H.edgeSet.ncard ≤
        (delIntEdgesList ctx.G Ks).edgeSet.ncard := by
      have htot : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := by
        simpa only [hD, hb4, Nat.sub_zero] using he
      rw [hcost] at hd
      rw [← hΔ, Nat.mul_add] at htot
      omega
    have h5 : layerW F 5 = 1 := by
      have hl := ctx.hWtop_lb
      simp only [hD] at hW hl
      exact le_antisymm hW hl
    have h2zo := not_trapped_two_isZO ctx.hn ctx.hm ctx.hS ctx.hG (Ks := Ks) (List.nodup_singleton _)
      (List.pairwise_singleton ..) hc (X := ctx.X) (by simpa only [hΔ] using h2)
    obtain ⟨j, hj, hch⟩ := hhit
    refine leaf3_d4_case_2zo ctx.hn ctx.hm ctx.hS ctx.hG (by simpa only [hD] using ctx.hell) hIH
      ctx.a_top ctx.b_top ctx.hmem (ctx.haD.trans hD) ctx.hb2 ?_ ?_ h5.ge (hD ▸ hj) ?_
      Ks (List.nodup_singleton _) (List.pairwise_singleton ..) hc hd ?_ ctx.X
      (fun v => by
        have hh := ctx.hHdeg v
        rw [hD] at hh
        convert! hh using 2) hX ?_ (hΔ.symm ▸ h1) h2zo (hΔ.symm ▸ h4) ?_ ?_
    · exact le_trans (Nat.le_add_left 1 ctx.Δ) ctx.hbig_c2
    · rw [ctx.hcb2]; exact h5.ge
    · simpa only [ctx.hcb2, Nat.add_sub_cancel] using hch
    · rw [hcost]; change 2 * layerW F 5 ≤ 2; rw [h5]
    · rw [hΔ]; exact le_trans (by omega : 1 ≤ ctx.w) (Nat.le_add_right ..)
    · exact ⟨0, 3, rfl, Or.inl rfl, le_trans (hΔ.symm ▸ h4) (Nat.le_add_right ..)⟩
    · right
      rw [hΔ]
      refine ⟨h2, 3, by decide, h3, ?_, ?_⟩
      · intro h hh
        have hi := Finset.mem_Icc.mp hh
        rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
        · exact h1
        · exact h2
      · change ctx.Δ + layerW F 5 ≤ layerW F 3
        rw [h5]; omega
  · apply sub2_close_D4 ctx hD hb hr hIH he hW h2
    · rintro ⟨hrest, _⟩
      exact h4 (hrest 4 (by rw [hD]; decide))
    · rintro ⟨T, _, hT, _, _, _, _, hrest, _⟩
      apply h4
      apply hrest 4
      rw [hD] at hT ⊢
      exact Finset.mem_sdiff.mpr ⟨by decide, fun ht => (by decide : 4 ∉ Finset.Icc 4 (4-1)) (hT ht)⟩
    · rintro ⟨x, T, _, hx, _, hmem, _, _, hcase, hwidth, hrest, _⟩
      by_cases ht : 4 ∈ T
      · obtain rfl | hpos := hcase
        · exact Finset.notMem_empty _ ht
        · have hcb : 1 ≤ countGe (ctx.m.drop (ctx.d - x)) 4 := by
            have hp := (hpos 4 ht).1
            omega
          exact sub2_d4_no_u1_v4 ctx hD hmem hcb
            (le_trans (Nat.lt_of_not_ge h4) (hwidth 4 ht))
      · exact h4 (hrest 4 (Finset.mem_sdiff.mpr ⟨by rw [hD]; decide, ht⟩))
end Erdos561
