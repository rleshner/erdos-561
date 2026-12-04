module

public import Erdos561.Gap2.CaseII.Gap2CaseIIBadPack
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigC4NoTrigBase

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Transferring a `TrappedWitness` to Any Larger Component `K' ∈ ctx.Ks` -/

/-- Counts at the witness heights include every star dropped to form its two residual lists. -/
lemma TrappedWitness.original_counts {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    countGe w.a w.u = w.W₁ + w.x_u ∧ countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
  have red := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
  have blue := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
  change w.x_u = countGe w.a w.u - w.W₁ at red
  change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at blue
  have red_pos : ctx.X.card + 2 ≤ w.x_u := w.hxu_lo
  have blue_pos : 2 ≤ w.y_v := w.hyv_lo
  omega

/-- Transfers `w : TrappedWitness ctx h` to any component `K' ∈ ctx.Ks` with
`w.K_star.card ≤ K'.card`. Preserves `a, b, u, v` and increases either `x_u` or `y_v`
by `δ := K'.card / 2 - w.w_star`. -/
theorem trappedWitness_transfer_to_larger_K {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) {K' : Finset (Fin ctx.N)} (hK' : K' ∈ ctx.Ks)
    (hcard : w.K_star.card ≤ K'.card) :
    ∃ w' : TrappedWitness ctx h,
      w'.K_star = K' ∧ w'.a = w.a ∧ w'.b = w.b ∧ w'.u = w.u ∧ w'.v = w.v ∧
      ((w'.x_u = w.x_u + (K'.card / 2 - w.w_star) ∧ w'.y_v = w.y_v) ∨
       (w'.x_u = w.x_u ∧ w'.y_v = w.y_v + (K'.card / 2 - w.w_star))) := by
  by_cases heq : K' = w.K_star
  · subst heq
    refine ⟨w, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨?_, rfl⟩⟩
    change w.x_u = w.x_u + (w.w_star - w.w_star); omega
  have hodd_w := ctx.hodd w.K_star w.hK
  have hodd_K' := ctx.hodd K' hK'
  have hdw : w.w_star ≤ K'.card / 2 := by
    change w.K_star.card / 2 ≤ K'.card / 2; omega
  set δ := K'.card / 2 - w.w_star
  have hK'm : K' ∈ ctx.Ks.toFinset.erase w.K_star :=
    Finset.mem_erase.mpr ⟨heq, List.mem_toFinset.mpr hK'⟩
  obtain ⟨hca_eq, hcb_eq⟩ := w.original_counts
  by_cases hK'1 : K' ∈ w.Ks₁
  · set Ks₁' := insert w.K_star (w.Ks₁.erase K')
    have hKnot : w.K_star ∉ w.Ks₁.erase K' := fun hm =>
      (Finset.mem_erase.mp (w.hKs₁ (Finset.mem_erase.mp hm).2)).1 rfl
    have hKs₁'_sub : Ks₁' ⊆ ctx.Ks.toFinset.erase K' := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKe
      · exact Finset.mem_erase.mpr ⟨Ne.symm heq, List.mem_toFinset.mpr w.hK⟩
      · rcases Finset.mem_erase.mp hKe with ⟨hne, hKm⟩
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp (w.hKs₁ hKm)).2⟩
    have hW₁'_eq : (∑ K ∈ Ks₁', K.card / 2) + K'.card / 2 = w.W₁ + w.w_star := by
      rw [Finset.sum_insert hKnot]
      have h1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) hK'1
      dsimp only [TrappedWitness.W₁, TrappedWitness.w_star]; omega
    have hW₂_set : (ctx.Ks.toFinset.erase K') \ Ks₁' = (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁ := by
      ext K
      simp only [Ks₁', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun h => h3 (Or.inl h), h2⟩, fun hm => h3 (Or.inr ⟨h1, hm⟩)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun h => h3 (h ▸ hK'1), h2⟩, ?_⟩
        rintro (rfl | ⟨_, hm⟩)
        · exact h1 rfl
        · exact h3 hm
    have hW₂'_eq : ∑ K ∈ (ctx.Ks.toFinset.erase K') \ Ks₁', K.card / 2 = w.W₂ := by
      rw [hW₂_set]; rfl
    have hsumΔ' : (∑ K ∈ Ks₁', K.card / 2) + K'.card / 2 +
        (∑ K ∈ (ctx.Ks.toFinset.erase K') \ Ks₁', K.card / 2) + ctx.X.card = ctx.Δ := by
      rw [hW₂'_eq]; have := w.hsumΔ
      dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at hW₁'_eq ⊢; omega
    have hxu' : countGe (w.a.drop (∑ K ∈ Ks₁', K.card / 2)) w.u = w.x_u + δ := by
      rw [ns_countGe_drop_antitone w.ha.2.2, hca_eq]; omega
    have hyv' : countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K') \ Ks₁', K.card / 2) + ctx.X.card)) w.v = w.y_v := by
      rw [hW₂'_eq]; rfl
    refine ⟨{
      hhT := w.hhT, a := w.a, b := w.b, hmem := w.hmem, u := w.u, v := w.v,
      hu1 := w.hu1, hv1 := w.hv1, huv := w.huv,
      K_star := K', hK := hK', Ks₁ := Ks₁', hKs₁ := hKs₁'_sub, hsumΔ := hsumΔ',
      hxu_lo := by rw [hxu']; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega,
      hxu_hi := by rw [hxu']; have := w.hxu_hi; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hyv_lo := by rw [hyv']; exact w.hyv_lo,
      hyv_hi := by rw [hyv']; have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star] at hdw ⊢; omega,
      hWh := by
        rw [hW₂'_eq, hxu']; have := w.hWh; have := w.hxu_lo; have := w.hyv_lo
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star, δ] at hW₁'_eq hdw ⊢; omega,
      hW'_lt := by
        rw [hxu', hyv']; have := w.hW'_lt
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hW'_w := by have := w.hW'_w; dsimp only [TrappedWitness.w_star] at hdw; omega,
      hWh_hi := by have := w.hWh_hi; dsimp only [TrappedWitness.w_star] at hdw; omega
    }, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨by simpa [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] using hxu',
      by simpa [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] using hyv'⟩⟩
  · have hK'2 : K' ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁ := Finset.mem_sdiff.mpr ⟨hK'm, hK'1⟩
    have hKs₁_sub' : w.Ks₁ ⊆ ctx.Ks.toFinset.erase K' := fun K hK =>
      Finset.mem_erase.mpr ⟨fun h => hK'1 (h ▸ hK), (Finset.mem_erase.mp (w.hKs₁ hK)).2⟩
    have hW₂_set : (ctx.Ks.toFinset.erase K') \ w.Ks₁ =
        insert w.K_star (((ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁).erase K') := by
      ext K
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hKw : K = w.K_star
        · exact Or.inl hKw
        · exact Or.inr ⟨h1, ⟨hKw, h2⟩, h3⟩
      · rintro (rfl | ⟨h1, ⟨_, h2⟩, h3⟩)
        · exact ⟨⟨Ne.symm heq, List.mem_toFinset.mpr w.hK⟩, fun hm =>
            (Finset.mem_erase.mp (w.hKs₁ hm)).1 rfl⟩
        · exact ⟨⟨h1, h2⟩, h3⟩
    have hWnot : w.K_star ∉ ((ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁).erase K' := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).1).1 rfl
    have hW₂'_eq : (∑ K ∈ (ctx.Ks.toFinset.erase K') \ w.Ks₁, K.card / 2) + K'.card / 2 = w.W₂ + w.w_star := by
      rw [hW₂_set, Finset.sum_insert hWnot]
      have h1 := Finset.add_sum_erase ((ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁) (fun K => K.card / 2) hK'2
      dsimp only [TrappedWitness.W₂, TrappedWitness.w_star]; omega
    have hsumΔ' : (∑ K ∈ w.Ks₁, K.card / 2) + K'.card / 2 +
        (∑ K ∈ (ctx.Ks.toFinset.erase K') \ w.Ks₁, K.card / 2) + ctx.X.card = ctx.Δ := by
      have := w.hsumΔ
      dsimp only [TrappedWitness.W₂, TrappedWitness.w_star] at hW₂'_eq ⊢; omega
    have hyv' : countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K') \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v =
        w.y_v + δ := by
      rw [ns_countGe_drop_antitone w.hb.2.2, hcb_eq]; omega
    refine ⟨{
      hhT := w.hhT, a := w.a, b := w.b, hmem := w.hmem, u := w.u, v := w.v,
      hu1 := w.hu1, hv1 := w.hv1, huv := w.huv,
      K_star := K', hK := hK', Ks₁ := w.Ks₁, hKs₁ := hKs₁_sub', hsumΔ := hsumΔ',
      hxu_lo := w.hxu_lo,
      hxu_hi := by have := w.hxu_hi; dsimp only [TrappedWitness.w_star] at hdw; omega,
      hyv_lo := by rw [hyv']; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega,
      hyv_hi := by
        rw [hyv']; have := w.hyv_hi; have h1 := w.hxu_lo; have h2 := w.hxu_hi
        dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hWh := by
        rw [hyv']; have := w.hWh
        dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star, δ] at hW₂'_eq hdw ⊢
        have := w.hxu_lo; have := w.hxu_hi; omega,
      hW'_lt := by
        rw [hyv']; have := w.hW'_lt
        dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hW'_w := by have := w.hW'_w; dsimp only [TrappedWitness.w_star] at hdw; omega,
      hWh_hi := by have := w.hWh_hi; dsimp only [TrappedWitness.w_star] at hdw; omega
    }, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, by simpa [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] using hyv'⟩⟩

/-! ### 2. Untrapped Non-Dominance Theorem (`untrapped_no_dom`) -/

/-- No untrapped layer's achieving `(z', U', V')` in `ctx.F'` can satisfy `U₁ ≤ U' ∧ V₁ ≤ V'`
for any trapped witness `w₁` at `h₁ ∈ ctx.T` (otherwise `z'` achieves `layerW ctx.F h₁ - ctx.Δ`
in `ctx.F'` at `h₁`, contradicting `h₁ ∈ ctx.T`). -/
theorem untrapped_no_dom {ctx : CaseIICtx} {h₁ x₁ c₁ : ℕ} (w₁ : TrappedWitness ctx h₁)
    (hx₁S : x₁ ∈ ctx.S) (hc₁ : c₁ ≤ ctx.k)
    (ha₁ : w₁.a = dropSeqIter (ctx.n.drop x₁) c₁)
    (hb₁ : w₁.b = dropSeqIter (ctx.m.drop (ctx.d - x₁)) (ctx.k - c₁))
    {z' U' V' : ℕ} (hz' : z' ∈ ctx.S')
    (hAn : z' < countGe ctx.n U') (hBm : ctx.d + ctx.Δ - z' < countGe ctx.m V') :
    ¬ (w₁.u + c₁ ≤ U' ∧ w₁.v + (ctx.k - c₁) ≤ V') := by
  rintro ⟨hU, hV⟩
  have hx₁d := ctx.hS x₁ hx₁S
  have hca : countGe ctx.n (w₁.u + c₁) = x₁ + w₁.W₁ + w₁.x_u := by
    have h1 : w₁.x_u = countGe ctx.n (w₁.u + c₁) - (x₁ + w₁.W₁) := by
      dsimp only [TrappedWitness.x_u, TrappedWitness.a']
      rw [ns_countGe_drop_antitone w₁.ha.2.2, ha₁, caseII_countGe_dropSeqIter _ c₁ w₁.u w₁.hu1,
        ns_countGe_drop_antitone ctx.hn.2.2]; omega
    have h2 : 2 ≤ w₁.x_u := by have := w₁.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    omega
  have hcb : countGe ctx.m (w₁.v + (ctx.k - c₁)) = (ctx.d - x₁) + w₁.W₂ + ctx.X.card + w₁.y_v := by
    have h1 : w₁.y_v = countGe ctx.m (w₁.v + (ctx.k - c₁)) - ((ctx.d - x₁) + w₁.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.y_v, TrappedWitness.b']
      rw [ns_countGe_drop_antitone w₁.hb.2.2, hb₁, caseII_countGe_dropSeqIter _ (ctx.k - c₁) w₁.v w₁.hv1,
        ns_countGe_drop_antitone ctx.hm.2.2]; omega
    have h2 : 2 ≤ w₁.y_v := w₁.hyv_lo
    omega
  have hU'le : countGe ctx.n U' ≤ countGe ctx.n (w₁.u + c₁) := countGe_antitone_val ctx.n hU
  have hV'le : countGe ctx.m V' ≤ countGe ctx.m (w₁.v + (ctx.k - c₁)) := countGe_antitone_val ctx.m hV
  have hh₁ := w₁.hh_bounds
  have hge := layerW_shiftFam_ge_of_UV ctx.hn ctx.hm ctx.hS' hz' (by omega : 1 ≤ h₁)
    (by have := w₁.hu1; omega) (by have := w₁.hv1; omega)
    (by have := w₁.huv; omega : (w₁.u + c₁) + (w₁.v + (ctx.k - c₁)) = h₁ + ctx.k + 1)
    (lt_of_lt_of_le hAn hU'le) (lt_of_lt_of_le hBm hV'le)
  have hΔ := w₁.hsumΔ
  have ⟨hWh, hlt⟩ := w₁.hWh_sub_Δ
  change _ ≤ layerW ctx.F' h₁ at hge
  dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at hca hcb hWh ⊢
  omega

/-! ### 3. Multi-Component Triggered Surplus Bridges -/

/-- When `w : TrappedWitness ctx h` (`2 ≤ w.u, 2 ≤ w.v`) is Red-triggered (`gap2Q w* b* u < x_u`),
gives `w_star - gap2Q` surplus (and with `noTrigBCap` + `K₂.card/2 - gap2Q (K₂.card/2) b₂ 2`
for any `K₂ ∈ ctx.Ks` with `K₂ ≠ w.K_star`). -/
theorem witness_multi_triggered_red {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
    (htrig : (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1) < w.x_u) :
    (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1) ∧
    (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
      (layerW ctx.F h - ctx.Δ) +
        (w.w_star + (K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2) -
          (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div w.a' w.u _
  have hy_pos : 0 < w.y_v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsingle : (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) ≤
      tauAB ctx.H (w.u - 1) (w.v - 1) := by
    have hobs := lemma43_split_pack_obstruction_smart (t := 0) w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg hu2 w.hv1 (Nat.zero_le _)
      (by change starPackCapGe w.a' w.u _ < w.x_u; omega) hy_pos
    dsimp only at hobs
    have hxu_le : w.x_u ≤ w.w_star := w.hxu_hi
    change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u _ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  refine ⟨hsingle, fun K₂ hK₂ hne => ?_⟩
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
  have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
  have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
  have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
  have hG_ge : K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 ≤ (w.W₁ - Q₁) + (w.W₂ - Q₂) :=
    gains.2.2.1 K₂ hK₂ hne
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  obtain ⟨hca, hcb⟩ := w.original_counts
  have hcap_a : starPackCapGe w.a w.u (w.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div w.a w.u _
  have hobs := lemma43_multi_smart (t := 0) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
    hu2 w.hv1 (Nat.zero_le _)
    (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
    (by change Q₂ + ctx.X.card + 0 < countGe w.b w.v; omega)
  dsimp only at hobs
  change countGe w.a w.u + countGe w.b w.v ≤ starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + 0 + 1 +
    tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  omega

/-- Blue-triggered symmetric version of `witness_multi_triggered_red`. -/
theorem witness_multi_triggered_blue {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
    (htrig : (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1) < w.y_v) :
    (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1) ∧
    (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
      (layerW ctx.F h - ctx.Δ) +
        (w.w_star + (K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2) -
          (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div w.b' w.v _
  have hx_pos : 0 < w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hsingle : (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1)) ≤
      tauAB ctx.H (w.u - 1) (w.v - 1) := by
    have hobs := lemma43_split_pack_obstruction_smart_symm (t := 0) w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg w.hu1 hv2 (Nat.zero_le _)
      (by change starPackCapGe w.b' w.v _ < w.y_v; omega) hx_pos
    dsimp only at hobs
    have hyv_le : w.y_v ≤ w.w_star := by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star]; omega
    change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v _ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  refine ⟨hsingle, fun K₂ hK₂ hne => ?_⟩
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
  have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
  have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
  have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
  have hG_ge : K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 ≤ (w.W₁ - Q₁) + (w.W₂ - Q₂) :=
    gains.2.2.1 K₂ hK₂ hne
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  obtain ⟨hca, hcb⟩ := w.original_counts
  have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
  have hcap_b : starPackCapGe (w.b.drop ctx.X.card) w.v
      (w.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
  have hobs := lemma43_multi_smart_symm (t := 0) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
    w.hu1 hv2 (Nat.zero_le _)
    (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
    (by change Q₁ + 0 < countGe w.a w.u; omega)
  dsimp only at hobs
  change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
    starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  omega

end Erdos561
