module

public import Erdos561.Gap2.Core.Gap2SymmGrid
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryAux
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryDom
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPeelBase
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigC4Helpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Red-to-Blue Symmetry via `ctx.swap` (Unconditional for All `X` and `k`) -/

lemma isZOCovered_swap_iff (ctx : CaseIICtx) (h : ℕ) :
    IsZOCovered ctx.swap h ↔ IsZOCovered ctx h := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  have hW_sw : layerW ctx.swap.F h = layerW ctx.F h := by
    rw [hF_sw, layerW_image_swap]
  constructor
  · rintro ⟨α, β, hsum, hzo, hle⟩
    refine ⟨β, α, by omega, ?_, ?_⟩
    · rcases hzo with h0 | h0 | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · have hle' : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β := by
        rw [← hW_sw]; exact hle
      rw [tauAB_swap ctx.H β α]; exact hle'
  · rintro ⟨α, β, hsum, hzo, hle⟩
    refine ⟨β, α, by omega, ?_, ?_⟩
    · rcases hzo with h0 | h0 | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · change layerW ctx.swap.F h ≤ ctx.Δ + tauAB ctx.H β α
      rw [hW_sw, tauAB_swap ctx.H β α]; exact hle

lemma swap_layerW_F' (ctx : CaseIICtx) (j : ℕ) :
    layerW ctx.swap.F' j = layerW ctx.F' j := by
  have hS'_sw : ctx.swap.S' = ctx.S'.image (fun z => (ctx.d + ctx.Δ) - z) := by
    ext z
    simp only [CaseIICtx.S', mem_finsetAdd_iff, Finset.mem_image, CaseIICtx.swap]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, b, hb, rfl⟩
      have hx_le := ctx.hS x hx
      have hb_le := achievableSet_le_delta ctx.hnd hb
      have hsym := CaseIICtx.caseII_achievableSet_symm ctx.hnd ctx.X hb
      refine ⟨x + (ctx.Δ - b), ⟨x, hx, ctx.Δ - b, hsym, rfl⟩, ?_⟩
      change (ctx.d + ctx.Δ) - (x + (ctx.Δ - b)) = ctx.d - x + b
      dsimp only [CaseIICtx.Δ] at hb_le ⊢; omega
    · rintro ⟨_, ⟨x, hx, b, hb, rfl⟩, rfl⟩
      have hx_le := ctx.hS x hx
      have hb_le := achievableSet_le_delta ctx.hnd hb
      have hsym := CaseIICtx.caseII_achievableSet_symm ctx.hnd ctx.X hb
      refine ⟨ctx.d - x, ⟨x, hx, rfl⟩, ctx.Δ - b, hsym, ?_⟩
      change ctx.d - x + (ctx.Δ - b) = (ctx.d + ctx.Δ) - (x + b)
      dsimp only [CaseIICtx.Δ] at hb_le ⊢; omega
  have hF'_sw : ctx.swap.F' = ctx.F'.image Prod.swap := by
    change shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) ctx.swap.S' ctx.k =
      (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) ctx.S' ctx.k).image Prod.swap
    rw [hS'_sw]; exact shiftFam_swap ctx.hS'
  rw [hF'_sw, layerW_image_swap]

/-- Flip a Red boundary witness (`w.v = 1`, `¬ IsZOCovered ctx h`) on `ctx` to a Blue
fit-boundary witness on `ctx.swap` (`u = 1`, `a'` fits in `K*`), for ALL `ctx.X` and ALL `ctx.k`. -/
theorem trappedWitness_swap_blue {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hv1 : w.v = 1) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ w_sw : TrappedWitness ctx.swap h,
      w_sw.u = 1 ∧
      excessSum w_sw.a' + 2 * w_sw.a'.length ≤ w_sw.K_star.card ∧
      ¬ IsZOCovered ctx.swap h := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  have hW_sw : layerW ctx.swap.F h = layerW ctx.F h := by
    rw [hF_sw, layerW_image_swap]
  have hW'_sw : layerW ctx.swap.F' h = layerW ctx.F' h := swap_layerW_F' ctx h
  have hT_sw : ctx.swap.T = ctx.T := by
    ext j
    simp only [CaseIICtx.T, mem_trappedLayers_iff]
    have h1 : layerW ctx.swap.F j = layerW ctx.F j := by rw [hF_sw, layerW_image_swap]
    have h2 : layerW ctx.swap.F' j = layerW ctx.F' j := swap_layerW_F' ctx j
    rw [h1, h2]; rfl
  set Ks₁_sw := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hKs₁_sw_sub : Ks₁_sw ⊆ ctx.Ks.toFinset.erase w.K_star := Finset.sdiff_subset
  have hKs₂_sw_eq : (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw = w.Ks₁ := by
    ext K; simp only [Ks₁_sw, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
    · intro h1; exact ⟨w.hKs₁ h1, fun h => h.2 h1⟩
  have hsum_sw : (∑ K ∈ Ks₁_sw, K.card / 2) + w.K_star.card / 2 +
      (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card = ctx.swap.Δ := by
    rw [hKs₂_sw_eq]; have := w.hsumΔ; dsimp only [CaseIICtx.swap, CaseIICtx.Δ, Ks₁_sw] at *; omega
  have hxb_eq : countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 =
      w.y_v + ctx.X.card := by
    have h2 : w.y_v = (w.b.drop (w.W₂ + ctx.X.card)).length := by
      dsimp only [TrappedWitness.y_v, TrappedWitness.b']
      rw [hv1]; exact countGe_one_eq_length w.hb'
    have h3 : 2 ≤ (w.b.drop (w.W₂ + ctx.X.card)).length := by
      have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at h2 ⊢; omega
    rw [List.length_drop] at h3
    have hlen_pos : 1 ≤ (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)).length := by
      rw [List.length_drop]; dsimp only [TrappedWitness.W₂, Ks₁_sw] at *; omega
    have h1 : countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 =
        (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)).length :=
      countGe_one_eq_length (isValidSeq_drop w.hb _ (by rw [List.length_drop] at hlen_pos; omega))
    rw [h1, h2, List.length_drop, List.length_drop]
    dsimp only [TrappedWitness.W₂, Ks₁_sw] at *; omega
  have hya_eq : countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u =
      w.x_u - ctx.X.card := by
    rw [hKs₂_sw_eq]
    have hdrop : w.a.drop ((∑ K ∈ w.Ks₁, K.card / 2) + ctx.X.card) = w.a'.drop ctx.X.card := by
      dsimp only [TrappedWitness.a', TrappedWitness.W₁]; rw [List.drop_drop]
    rw [hdrop, ns_countGe_drop_antitone w.ha'.2.2]; rfl
  have hxu_lo_w : ctx.X.card + 2 ≤ w.x_u := w.hxu_lo
  have hxu_hi_w : w.x_u ≤ w.K_star.card / 2 := w.hxu_hi
  have hyv_lo_w : 2 ≤ w.y_v := w.hyv_lo
  have hyv_hi_w : w.y_v ≤ w.K_star.card / 2 - ctx.X.card := w.hyv_hi
  have hsum_xy : (w.y_v + ctx.X.card) + (w.x_u - ctx.X.card) = w.x_u + w.y_v := by omega
  let w_sw : TrappedWitness ctx.swap h :=
    { hhT := hT_sw ▸ w.hhT
      a := w.b
      b := w.a
      hmem := by rw [hF_sw]; exact Finset.mem_image.mpr ⟨(w.a, w.b), w.hmem, rfl⟩
      u := 1
      v := w.u
      hu1 := le_rfl
      hv1 := w.hu1
      huv := by have := w.huv; omega
      K_star := w.K_star
      hK := w.hK
      Ks₁ := Ks₁_sw
      hKs₁ := hKs₁_sw_sub
      hsumΔ := hsum_sw
      hxu_lo := by
        change ctx.X.card + 2 ≤ countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1
        rw [hxb_eq]; omega
      hxu_hi := by
        change countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 ≤ w.K_star.card / 2
        rw [hxb_eq]; omega
      hyv_lo := by
        change 2 ≤ countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u
        rw [hya_eq]; omega
      hyv_hi := by
        change countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u ≤
          w.K_star.card / 2 - ctx.X.card
        rw [hya_eq]; omega
      hWh := by
        change layerW ctx.swap.F h =
          ((∑ K ∈ Ks₁_sw, K.card / 2) +
            (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card) +
          (countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 +
           countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1)
        rw [hW_sw, hxb_eq, hya_eq, hsum_xy, hKs₂_sw_eq]
        have hW := w.hWh
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, Ks₁_sw] at hW ⊢
        omega
      hW'_lt := by
        change layerW ctx.swap.F' h + w.K_star.card / 2 <
          countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 +
            countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1
        rw [hW'_sw, hxb_eq, hya_eq, hsum_xy]
        exact w.hW'_lt
      hW'_w := by rw [hW'_sw]; exact w.hW'_w
      hWh_hi := by rw [hW_sw]; exact w.hWh_hi }
  have hnotZO_sw : ¬ IsZOCovered ctx.swap h := fun hzo =>
    hnotZO ((isZOCovered_swap_iff ctx h).mp hzo)
  have hfit_sw : excessSum w_sw.a' + 2 * w_sw.a'.length ≤ w_sw.K_star.card := by
    by_contra hnotfit; push Not at hnotfit
    have ⟨hh2, _⟩ := w_sw.hh_bounds
    have ⟨hsub, hdef⟩ := w_sw.hWh_sub_Δ
    have hKcard := w_sw.hK_card
    have hv_eq : w_sw.v = h := by have := w_sw.huv; dsimp only [w_sw] at *; omega
    have hx_len : w_sw.x_u = w_sw.a'.length := by
      dsimp only [TrappedWitness.x_u]; change countGe w_sw.a' 1 = w_sw.a'.length
      exact countGe_one_eq_length w_sw.ha'
    have hy_eq : countGe w_sw.b' h = w_sw.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
    have hy_pos : 1 ≤ countGe w_sw.b' h := by
      rw [hy_eq]; have := w_sw.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
    have hu43 := caseII_u43_m_obstruction_symm w_sw.ha w_sw.hb w_sw.hArr w_sw.hK w_sw.hKs₁ hh2 hy_pos hnotfit
    change w_sw.a'.length + countGe w_sw.b' h ≤ starPackCap w_sw.a' w_sw.K_star.card + 1 + tauAB ctx.swap.H 0 (h - 1) at hu43
    rw [hKcard] at hu43
    have hcap : starPackCap w_sw.a' (2 * w_sw.w_star + 1) ≤ w_sw.w_star := starPackCap_le_half w_sw.ha' w_sw.w_star
    exact hnotZO_sw ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  exact ⟨w_sw, rfl, hfit_sw, hnotZO_sw⟩

/-! ### 2. `fitBdry_U_bound_one` (`h = 1` Companion to `fitBdry_U_bound`) & `fitBdry_Ea_lt_c` -/

/-- Any set of vertex-disjoint stars in a copy `c` whose first edge lies in `H` has size
at most `matchingNum H`. -/
lemma card_stars_in_H_le_matchingNum {N : ℕ} {G H : SimpleGraph (Fin N)} {b : List ℕ}
    (hb : IsValidSeq b) (c : (starForestL b).Copy G) (J : Finset (Fin b.length))
    (hJ_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    J.card ≤ matchingNum H := by
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ i ∈ J, ∃ hpos : 0 < b[i],
        (x = c ⟨i, 0⟩ ∧ y = c ⟨i, (⟨0, hpos⟩ : Fin b[i]).succ⟩) ∨
        (y = c ⟨i, 0⟩ ∧ x = c ⟨i, (⟨0, hpos⟩ : Fin b[i]).succ⟩)
      symm := ⟨fun _ _ ⟨i, hi, hp, h⟩ => ⟨i, hi, hp, h.symm⟩⟩
      loopless := ⟨fun x ⟨i, _, hp, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective h2)).2).symm
        · exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective h2)).2).symm⟩ }
  have hM_le : M ≤ H := by
    intro x y ⟨i, hi, hp, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ_H i hi ⟨0, hp⟩
    · exact (hJ_H i hi ⟨0, hp⟩).symm
  have hM_deg : ∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1 := by
    intro _ v
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    rcases (mem_neighborFinset ..).mp hy₁ with ⟨i₁, hi₁, hp₁, ⟨hv1, rfl⟩ | ⟨rfl, hv1⟩⟩ <;>
    rcases (mem_neighborFinset ..).mp hy₂ with ⟨i₂, hi₂, hp₂, ⟨hv2, rfl⟩ | ⟨rfl, hv2⟩⟩
    · have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq; rfl
    · exfalso
      have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · exfalso
      have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq; rfl
  let f : Fin b.length → Sym2 (Fin N) := fun i =>
    if hp : 0 < b[i] then s(c ⟨i, 0⟩, c ⟨i, (⟨0, hp⟩ : Fin b[i]).succ⟩) else s(c ⟨i, 0⟩, c ⟨i, 0⟩)
  have hf_inj : Set.InjOn f (J : Set (Fin b.length)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hp₁ : 0 < b[i₁] := hb.2.1 _ (List.getElem_mem _)
    have hp₂ : 0 < b[i₂] := hb.2.1 _ (List.getElem_mem _)
    simp only [f, dif_pos hp₁, dif_pos hp₂, Sym2.eq_iff] at heq
    rcases heq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact (Sigma.mk.inj (c.injective h0)).1
    · exact (Sigma.mk.inj (c.injective h0)).1
  have hcard : J.card ≤ M.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hf_sub : J.image f ⊆ M.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      have hp : 0 < b[i] := hb.2.1 _ (List.getElem_mem _)
      simp only [f, dif_pos hp, mem_edgeFinset]
      exact ⟨i, hi, hp, Or.inl ⟨rfl, rfl⟩⟩
    exact (Finset.card_image_of_injOn hf_inj).symm ▸ Finset.card_le_card hf_sub
  exact le_trans hcard (le_matchingNum_of_hasMatchingOfSize ⟨M, hM_le, fun v => hM_deg v, rfl⟩)

/-- **`h = 1` Companion to `fitBdry_U_bound`**: when `2 * s + E_a ≤ w.K_star.card`,
`w.b'.length ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + matchingNum ctx.H`. -/
theorem fitBdry_U_bound_one {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) :
    w.b'.length ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + matchingNum ctx.H := by
  set s := w.a'.length
  set E_a := excessSum w.a'
  set k_U := 2 * (w.w_star + 1 - s) - E_a
  have hKcard := w.hK_card
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have hk_le : k_U ≤ w.K_star.card := by dsimp only [k_U, s, E_a] at *; omega
  obtain ⟨U, hUK, hUcard⟩ := Finset.exists_subset_card_eq hk_le
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ u ∈ w.K_star \ U ∧ v ∈ w.K_star \ U
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR_card : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    let V_i : Fin w.a.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.a[i] + 1))).image (fun j => cR ⟨i, j⟩)
    have hV_sub : J_R.biUnion V_i ⊆ w.K_star \ U := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.a[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, _, hl⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_R : Set (Fin w.a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_R, (V_i i).card = w.a[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.a[i] + 1) => cR ⟨i, j⟩) := fun j₁ j₂ heq =>
        eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_JR : ∑ i ∈ J_R, (w.a[i] + 1) ≤ (w.K_star \ U).card := by
      calc ∑ i ∈ J_R, (w.a[i] + 1) = ∑ i ∈ J_R, (V_i i).card :=
            Finset.sum_congr rfl (fun i hi => (hV_card i hi).symm)
        _ = (J_R.biUnion V_i).card := (Finset.card_biUnion hV_disj).symm
        _ ≤ (w.K_star \ U).card := Finset.card_le_card hV_sub
    have hdrop_le : w.a'.sum + s ≤ ∑ i ∈ J_R, (w.a[i] + 1) := by
      have h1 := drop_tail_sum_le_sum_subset w.ha.2.2 J_R
      have h2 : w.a.length - J_R.card ≤ w.W₁ := by
        have hlen : s = w.a.length - w.W₁ := List.length_drop ..
        have := Finset.card_le_univ J_R; rw [Fintype.card_fin] at this; omega
      have h3 : w.a'.sum ≤ (w.a.drop (w.a.length - J_R.card)).sum := by
        dsimp only [TrappedWitness.a']
        have : w.a.drop w.W₁ = (w.a.drop (w.a.length - J_R.card)).drop (w.W₁ - (w.a.length - J_R.card)) := by
          rw [List.drop_drop, Nat.add_sub_of_le h2]
        rw [this]
        have hdrop_sum : ∀ (l : List ℕ) (t : ℕ), (l.drop t).sum ≤ l.sum := fun l t => by
          conv_rhs => rw [← List.take_append_drop t l]
          rw [List.sum_append]; omega
        exact hdrop_sum _ _
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; omega
    have hcard_sdiff : (w.K_star \ U).card = w.K_star.card - k_U := by
      rw [Finset.card_sdiff_of_subset hUK, hUcard]
    have hsum_eq : w.a'.sum = s + E_a := list_sum_eq_len_add_excessSum w.ha'
    omega
  have hB_copy : (starForestL w.b).IsContained (ctx.G \ R) :=
    (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨cB⟩ := hB_copy
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_X := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb (Fin.pos (cB ⟨⟨0, isValidSeq_length_pos w.hb⟩, 0⟩)) cB J_X ctx.X
      (fun i hi => (Finset.mem_filter.mp hi).2)
  let J_rem := Finset.univ \ (J_K2 ∪ J_X)
  have hJrem_card : w.b'.length ≤ J_rem.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_K2 ∪ J_X))
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have hu := Finset.card_union_le J_K2 J_X
    have hlen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    dsimp only [J_rem]; omega
  let J_U := J_rem.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U)
  let J_H := J_rem \ J_U
  have hJU : J_U.card ≤ k_U := by
    rw [← hUcard]
    exact card_stars_hitting_set_le_fb (Fin.pos (cB ⟨⟨0, isValidSeq_length_pos w.hb⟩, 0⟩)) cB J_U U
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hJH_adj : ∀ i ∈ J_H, ∀ l : Fin w.b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hnoU : ¬ ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U := fun hex =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, hex⟩)
    have hnoK2 : ¬ ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hnoX : ¬ ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hB.1, fun K hKm hboth => ?_⟩,
      fun h0 => hnoX ⟨0, h0⟩, fun hl => hnoX ⟨l.succ, hl⟩⟩
    by_cases hKe : K = w.K_star
    · subst hKe
      exact hB.2 (Or.inr ⟨hB.1, Finset.mem_sdiff.mpr ⟨hboth.1, fun h0 => hnoU ⟨0, h0⟩⟩,
        Finset.mem_sdiff.mpr ⟨hboth.2, fun hl => hnoU ⟨l.succ, hl⟩⟩⟩)
    · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
        Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
      by_cases h1 : K ∈ w.Ks₁
      · exact hB.2 (Or.inl ⟨hB.1, K, h1, hboth.1, hboth.2⟩)
      · exact hnoK2 ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, hboth.1, hboth.2⟩
  have hJH : J_H.card ≤ matchingNum ctx.H := card_stars_in_H_le_matchingNum w.hb cB J_H hJH_adj
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i : Fin w.b.length =>
    ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U) J_rem)
  change J_H.card + J_U.card = J_rem.card at hpart
  omega

/-- Any non-`IsZOCovered` Blue fit-boundary witness `w` (`w.u = 1`, `a'` fits in `K*`)
has `excessSum w.a' < w.w_star + 1 - w.a'.length`. -/
lemma fitBdry_Ea_lt_c {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1) (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO : ¬ IsZOCovered ctx h₀) :
    excessSum w.a' < w.w_star + 1 - w.a'.length := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hv_eq : w.v = h₀ := by have := w.huv; omega
  have hx_len : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1]; exact countGe_one_eq_length w.ha'
  have hy_eq : w.y_v = countGe w.b' h₀ := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
  have hU := fitBdry_U_bound w hfit hh2
  by_contra hge; push Not at hge
  have hle_tau : layerW ctx.F h₀ ≤ ctx.Δ + tauAB ctx.H 0 (h₀ - 1) := by
    have hKcard := w.hK_card
    have hs_le : w.a'.length ≤ w.w_star := by dsimp only [TrappedWitness.w_star]; omega
    omega
  exact hnotZO ⟨0, h₀ - 1, by omega, Or.inl rfl, hle_tau⟩

end Erdos561
