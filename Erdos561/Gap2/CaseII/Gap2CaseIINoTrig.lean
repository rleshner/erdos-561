module

public import Erdos561.Gap2.Arith.Gap2CaseIINoTrigArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. General Packing Division Bound, Smart `U_K` Selection, and Symmetric `(R₀, B₀)` Split -/

/-- General upper bound: `starPackCapGe a u V ≤ V / (u + 1)` for any `a`, `u`, `V`. -/
lemma starPackCapGe_le_div (a : List ℕ) (u V : ℕ) :
    starPackCapGe a u V ≤ V / (u + 1) := by
  let fl := a.filter (fun x => decide (u ≤ x))
  let m := starPackCap fl V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl V
  have hge_u : ∀ x ∈ fl.drop (fl.length - m), u ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hsum_ge : u * m ≤ (fl.drop (fl.length - m)).sum := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, u ≤ x) → u * l.length ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        have hx := h x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp [Nat.mul_succ]; omega
    have h2 := h1 (fl.drop (fl.length - m)) hge_u
    rwa [hlen] at h2
  change m ≤ V / (u + 1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hmul : m * (u + 1) = u * m + m := by ring
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ V := hmsum
  omega

/-- Splitting a subgraph into its two colors preserves its total degree on any vertex set. -/
lemma coloring_degree_sum_le {N : ℕ} {R H G : SimpleGraph (Fin N)}
    (rle : R ≤ H) (hle : H ≤ G) (K : Finset (Fin N)) :
    (∑ x ∈ K, R.degree x) + (∑ x ∈ K, (H \ R).degree x) ≤ ∑ x ∈ K, G.degree x := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  apply le_trans ?_ (degree_le_of_le (v := x) hle)
  rw [← R.card_neighborFinset_eq_degree, ← (H \ R).card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree, neighborFinset_sdiff, Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card (fun _ h => (mem_neighborFinset ..).mpr
    (rle ((mem_neighborFinset ..).mp h)))).le

/-- Symmetric `(R₀, B₀)` degree-sum split on `K*`: when `u = v`, swapping `(R₀, B₀)` ensures
`∑ x ∈ K*, R₀.degree x ≤ bstar / 2`; otherwise `≤ bstar`. -/
lemma exists_ab_coloring_bdry_le {N u v bstar : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} {X U : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hUcol : HasABColoring (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U) (u - 1) (v - 1)) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ R₀ : SimpleGraph (Fin N),
      R₀ ≤ deleteVertsEdges H U ∧
      (∀ x, R₀.degree x ≤ u - 1) ∧
      (∀ x, (deleteVertsEdges H U \ R₀).degree x ≤ v - 1) ∧
      ∑ x ∈ K_star, R₀.degree x ≤ noTrigBCap bstar u v := by
  intro H
  obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
  set H_U := deleteVertsEdges H U
  set B₀ := H_U \ R₀
  have hsum_add : (∑ x ∈ K_star, R₀.degree x) + ∑ x ∈ K_star, B₀.degree x ≤ bstar :=
    (coloring_degree_sum_le hR₀le ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)) K_star).trans hbstar
  by_cases huv : u = v
  · unfold noTrigBCap; rw [if_pos huv]
    by_cases hRle : ∑ x ∈ K_star, R₀.degree x ≤ bstar / 2
    · exact ⟨R₀, hR₀le, hR₀deg, hB₀deg, hRle⟩
    · have hB₀le : B₀ ≤ H_U := fun _ _ h => h.1
      have hdiff_eq : H_U \ B₀ = R₀ := by
        ext x y; simp only [B₀, sdiff_adj]
        exact ⟨fun ⟨h1, h2⟩ => by by_contra h'; exact h2 ⟨h1, h'⟩, fun h => ⟨hR₀le h, fun h' => h'.2 h⟩⟩
      refine ⟨B₀, hB₀le, fun x => ?_, fun x => ?_, ?_⟩
      · rw [huv]; convert hB₀deg x
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card (t := R₀.neighborFinset x) (fun w hw => ?_)) ?_
        · rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, h2⟩
          by_contra h'; exact h2 ⟨h1, h'⟩
        · rw [SimpleGraph.card_neighborFinset_eq_degree, ← huv]; exact hR₀deg x
      · have hsum_le : ∑ x ∈ K_star, B₀.degree x ≤ bstar / 2 := by omega
        convert hsum_le
  · unfold noTrigBCap; rw [if_neg huv]
    exact ⟨R₀, hR₀le, hR₀deg, hB₀deg, by omega⟩

lemma noTrigBCap_comm (b u v : ℕ) : noTrigBCap b u v = noTrigBCap b v u := by
  unfold noTrigBCap
  by_cases huv : u = v
  · rw [if_pos huv, if_pos huv.symm]
  · rw [if_neg huv, if_neg (Ne.symm huv)]

/-! ### 2. Upgraded Smart-`U_K` Split-Component Star-Packing Obstruction -/

/-- **Smart-`U_K` Split-Component Star-Packing Obstruction (`lemma43_split_pack_obstruction_smart`)**:
Same setup as `lemma43_split_pack_obstruction`, but shrinks the Red boundary budget from `bstar`
down to `noTrigBCap bstar u v - t` by choosing `(R₀, B₀)` symmetrically when `u = v` and choosing
`U_K ⊆ K*` of size `t` to maximize `∑ x ∈ U_K, R₀.degree x`. -/
theorem lemma43_split_pack_obstruction_smart {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
        (K_star.card - t + (noTrigBCap bstar u v - t)) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 +
        tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, coloring, card⟩ := exists_min_tauAB H (u - 1) (v - 1)
  obtain ⟨R₀, _, red, blue, boundary⟩ := exists_ab_coloring_bdry_le hbstar coloring
  rw [← card]
  exact split_pack_of_coloring ha hb hArr hK hKs₁ red blue (Nat.sub_le_sub_right boundary t)
    hu hv ht_le hgt_a hgt_b

/-- Symmetric Blue-side version of `lemma43_split_pack_obstruction_smart` (keeping
`a' = a.drop W₁` and `b' = b.drop (W₂ + X.card)`). -/
theorem lemma43_split_pack_obstruction_smart_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v
        (K_star.card - t + (noTrigBCap bstar u v - t)) <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (hgt_a : t < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe b' v (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 +
        tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hcg_b0 : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
  have hX_lt : X.card < b.length := by
    have hpos : 1 ≤ countGe b' v := by dsimp only [b', W₂] at hgt_b ⊢; omega
    have hle : countGe b v ≤ b.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i]))
    omega
  have hG1_arr : Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) :=
    arrows_deleteVertsEdges_right ha hb hArr X hX_lt
  have hG1_sw : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_symm hG1_arr
  have hb1 : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hX_lt
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hbstar1 : ∑ x ∈ K_star, (delIntEdgesList (deleteVertsEdges G X) Ks).degree x ≤ bstar := by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) hbstar
    rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
  have hdrop_eq : (b.drop X.card).drop W₂ = b' := by
    change (b.drop X.card).drop W₂ = b.drop (W₂ + X.card)
    rw [List.drop_drop, Nat.add_comm]
  have hH_eq : deleteVertsEdges (delIntEdgesList (deleteVertsEdges G X) Ks) ∅ = H := by
    ext x y; simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hgt_b' : starPackCapGe ((b.drop X.card).drop W₂) v
      (K_star.card - t + (noTrigBCap bstar v u - t)) <
      countGe ((b.drop X.card).drop W₂) v := by
    rw [hdrop_eq, ← noTrigBCap_comm]; exact hgt_b
  have hgt_a' : t < countGe (a.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2 + (∅ : Finset (Fin N)).card)) u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_split_pack_obstruction_smart hb1 ha hG1_sw hK hKs₂_sub (X := ∅) hbstar1 hv hu ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdrop_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm, ← noTrigBCap_comm] at hres
  change countGe b' v + countGe a' u ≤
      starPackCapGe b' v (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega

/-! ### 3. Master Branch B (`NoTrig`) Theorems & Branch C Handoff -/

/-- **Unconditional Interior `tauAB` Lower Bound (`noTrig_tauAB_ge`)**:
For EVERY `ctx : CaseIICtx`, EVERY `h ∈ ctx.T`, and EVERY interior witness `w : TrappedWitness ctx h`
with `2 ≤ w.u` and `2 ≤ w.v` (even without `hx_le`/`hy_le`!), proves:
`layerW ctx.F h - ctx.Δ ≤ tauAB ctx.H (w.u - 1) (w.v - 1)`. -/
theorem noTrig_tauAB_ge (ctx : CaseIICtx) {h : ℕ} (_hhT : h ∈ ctx.T)
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    layerW ctx.F h - ctx.Δ ≤ tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hw3 : 3 ≤ w.w_star := hKb.2.2.1
  have hb_lt : 3 * w.b_star < 2 * w.w_star := by
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hx_le : w.x_u ≤ w.w_star := w.hxu_hi
  have hy_le : w.y_v ≤ w.w_star := by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum : w.w_star + 2 ≤ w.x_u + w.y_v := by
    have := w.hW'_lt; dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.a', TrappedWitness.b', TrappedWitness.W₁, TrappedWitness.W₂]; omega
  have htrig := noTrig_trigger_zero_surplus hw3 hb_lt hu2 hv2 hx_le hy_le hsum
  dsimp only at htrig
  rcases htrig with hR | hB
  · set t := w.w_star + 1 - w.x_u
    have hcap : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.x_u := by
      rw [hKcard]
      exact lt_of_le_of_lt (starPackCapGe_le_div w.a' w.u _) hR
    have hcap' : starPackCapGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u
        (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) <
        countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := hcap
    have ht_lt : t < countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
      change t < w.y_v; omega
    have hobs := lemma43_split_pack_obstruction_smart w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg hu2 w.hv1 (by rw [hKcard]; omega) hcap' ht_lt
    change w.x_u + w.y_v ≤
      starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · set t := w.w_star + 1 - w.y_v
    have hcap : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.y_v := by
      rw [hKcard]
      exact lt_of_le_of_lt (starPackCapGe_le_div w.b' w.v _) hB
    have hcap' : starPackCapGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v
        (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) <
        countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := hcap
    have ht_lt : t < countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
      change t < w.x_u; omega
    have hobs := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg w.hu1 hv2 (by rw [hKcard]; omega) hcap' ht_lt
    change w.x_u + w.y_v ≤
      starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega

/-- Corollary in additive form: `layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)`. -/
lemma noTrig_layerW_le_add_tauAB (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T)
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have := noTrig_tauAB_ge ctx hhT w hu2 hv2
  omega

/-- Helper: every `h ∈ Icc 1 M` with `h < h_min` (where `h_min = ctx.T.min' ctx.hT_ne`) satisfies
`layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h`. -/
lemma untrapped_below_min_T (ctx : CaseIICtx) {h : ℕ}
    (hh1 : 1 ≤ h) (hh_lt : h < ctx.T.min' ctx.hT_ne) :
    layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
  by_cases h1 : h = 1
  · subst h1; exact ctx.h1_untrapped
  · have hmin_le : ctx.T.min' ctx.hT_ne ≤ ctx.D :=
      (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp (Finset.min'_mem ctx.T ctx.hT_ne)).1).2
    have hnotT : h ∉ ctx.T := fun hmem =>
      not_lt_of_ge (Finset.min'_le ctx.T h hmem) hh_lt
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)

end Erdos561
