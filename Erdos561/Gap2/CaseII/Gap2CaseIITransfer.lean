module

public import Erdos561.Gap2.CaseII.Gap2CaseIIBadPack
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigC4NoTrigBase

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Transferring a `TrappedWitness` to Any Larger Component `K' ∈ ctx.Ks` -/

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
  have hca_eq : countGe w.a w.u = w.W₁ + w.x_u := by
    have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
    have h2 : 2 ≤ w.x_u := by
      have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
  have hcb_eq : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
    have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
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
  have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
    have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
    have h2 : (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 ≤ K.card / 2 := by
      have := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
    omega
  have hQ₁_le : Q₁ ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))) w.u hu2)
  have hQ₂_le : Q₂ ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) w.v hv2)
  have hG_ge : K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 ≤ (w.W₁ - Q₁) + (w.W₂ - Q₂) := by
    have hK₂e : K₂ ∈ ctx.Ks.toFinset.erase w.K_star := Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂⟩
    have hodd2 := ctx.hodd K₂ hK₂
    by_cases hK₂1 : K₂ ∈ w.Ks₁
    · have he1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) hK₂1
      have he2 := Finset.add_sum_erase w.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) hK₂1
      have hrest := Finset.sum_le_sum (s := w.Ks₁.erase K₂)
        (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) (g := fun K => K.card / 2)
        (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ (Finset.mem_of_mem_erase hK)))) w.u hu2)
      have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.u + 1) ≤ gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 := by
        unfold gap2Q; rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
      dsimp only [TrappedWitness.W₁, Q₁]; omega
    · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
      have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
      have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) hK₂2
      have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
        (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) (g := fun K => K.card / 2)
        (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) w.v hv2)
      have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.v + 1) ≤ gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 := by
        unfold gap2Q; rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
      dsimp only [TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  have hca : countGe w.a w.u = w.W₁ + w.x_u := by
    have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
    have h2 : 2 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
  have hcb : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
    have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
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
  have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
    have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
    have h2 : (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 ≤ K.card / 2 := by
      have := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
    omega
  have hQ₁_le : Q₁ ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))) w.u hu2)
  have hQ₂_le : Q₂ ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) w.v hv2)
  have hG_ge : K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 ≤ (w.W₁ - Q₁) + (w.W₂ - Q₂) := by
    have hK₂e : K₂ ∈ ctx.Ks.toFinset.erase w.K_star := Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂⟩
    have hodd2 := ctx.hodd K₂ hK₂
    by_cases hK₂1 : K₂ ∈ w.Ks₁
    · have he1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) hK₂1
      have he2 := Finset.add_sum_erase w.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) hK₂1
      have hrest := Finset.sum_le_sum (s := w.Ks₁.erase K₂)
        (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) (g := fun K => K.card / 2)
        (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ (Finset.mem_of_mem_erase hK)))) w.u hu2)
      have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.u + 1) ≤ gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 := by
        unfold gap2Q; rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
      dsimp only [TrappedWitness.W₁, Q₁]; omega
    · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
      have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
      have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) hK₂2
      have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
        (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) (g := fun K => K.card / 2)
        (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) w.v hv2)
      have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.v + 1) ≤ gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 := by
        unfold gap2Q; rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
      dsimp only [TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  have hca : countGe w.a w.u = w.W₁ + w.x_u := by
    have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
    have h2 : 2 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
  have hcb : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
    have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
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

/-! ### 4. Multi-Component Upgrade of `untrapped_bad_pack_obstruction` -/

/-- Multi-component upgrade of `untrapped_bad_pack_obstruction`: when `2 ≤ ctx.Ks.length`,
every untrapped bad layer `h ∈ Icc 2 D \ T` (`¬ IsZOCovered ctx h`) gives a surplus of
`w_K + G - gap2Q w_K b_K u` (or `v`) for ANY `K_star ∈ ctx.Ks`, where `bdryDef K_star ≤ 6 * G + 1`! -/
theorem untrapped_bad_multi_obstruction (ctx : CaseIICtx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) (hKs2 : 2 ≤ ctx.Ks.length) :
    ∃ u v G : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u + v = h + 1 ∧ ¬ (Even (u - 1) ∧ Even (v - 1)) ∧
      bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 ∧
      ((layerW ctx.F h - ctx.Δ) + (K_star.card / 2 + G - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u) ≤
          tauAB ctx.H (u - 1) (v - 1) ∨
       (layerW ctx.F h - ctx.Δ) + (K_star.card / 2 + G - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v) ≤
          tauAB ctx.H (u - 1) (v - 1)) := by
  have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
  have hWh_le : layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨hh, hgt⟩)
  have hpos : 1 ≤ layerW ctx.F' h := by
    by_contra h0; push Not at h0
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨z', hz', U', V', hU'1, hV'1, hUV', hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos
  change layerW ctx.F' h = countGe ctx.n U' + countGe ctx.m V' - (ctx.d + ctx.Δ) - 1 at hEq
  have hz'_le := ctx.hS' z' hz'
  have hU'_ge : ctx.k + 2 ≤ U' := by
    by_contra hlt; push Not at hlt
    let c := U' - 1
    have hc : c ≤ ctx.k := by omega
    let a0 := dropSeqIter (ctx.n.drop z') c
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) (ctx.k - c)
    have hca : countGe a0 1 = countGe ctx.n U' - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ c 1 le_rfl, ns_countGe_drop_antitone ctx.hn.2.2]
      have : 1 + c = U' := by omega
      rw [this]
    have hcb : countGe b0 h = countGe ctx.m V' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ (ctx.k - c) h (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
      have : h + (ctx.k - c) = V' := by omega
      rw [this]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 1 = 0 := by rw [hn0]; simp [countGe]
      omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 h = 0 := by rw [hn0]; simp [countGe]
      omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]; exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', c, hc, rfl, rfl⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := 1) (v := h)
      le_rfl (by omega) (by omega) (by omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by
      change layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (1 - 1) (h - 1); omega⟩
  have hV'_ge : ctx.k + 2 ≤ V' := by
    by_contra hlt; push Not at hlt
    let c := ctx.k - (V' - 1)
    have hc : c ≤ ctx.k := by omega
    let a0 := dropSeqIter (ctx.n.drop z') c
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) (ctx.k - c)
    have hca : countGe a0 h = countGe ctx.n U' - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ c h (by omega), ns_countGe_drop_antitone ctx.hn.2.2]
      have : h + c = U' := by omega
      rw [this]
    have hcb : countGe b0 1 = countGe ctx.m V' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ (ctx.k - c) 1 le_rfl, ns_countGe_drop_antitone ctx.hm.2.2]
      have : 1 + (ctx.k - c) = V' := by omega
      rw [this]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 h = 0 := by rw [hn0]; simp [countGe]
      omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 1 = 0 := by rw [hn0]; simp [countGe]
      omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]; exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', c, hc, rfl, rfl⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := h) (v := 1)
      (by omega) le_rfl (by omega) (by omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by
      change layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (h - 1) (1 - 1); omega⟩
  let u := U'
  let v := V' - ctx.k
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ v := by omega
  have huv : u + v = h + 1 := by omega
  have hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)) := by
    intro hEE
    let a0 := ctx.n.drop z'
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) ctx.k
    have hca : countGe a0 u = countGe ctx.n U' - z' := ns_countGe_drop_antitone ctx.hn.2.2 z' U'
    have hcb : countGe b0 v = countGe ctx.m V' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ ctx.k v (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
      have : v + ctx.k = V' := by omega
      rw [this]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 u = 0 := by rw [hn0]; simp [countGe]
      omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 v = 0 := by rw [hn0]; simp [countGe]
      omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      refine ⟨⟨ha0_ne, hb0_ne⟩, z', hz', 0, Nat.zero_le _,
        (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, by simp [b0]⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := u) (v := v)
      (by omega) (by omega) (by omega) (by omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨u - 1, v - 1, by omega, Or.inr (Or.inr hEE), by omega⟩
  rcases mem_finsetAdd_iff.mp hz' with ⟨x', hx'S, w', hw'A, rfl⟩
  rcases mem_achievableSet_iff.mp hw'A with ⟨Ks₁', hKs₁', r', hr'X, rfl⟩
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set X_B := ctx.X \ X_R
  have hXB_card : X_B.card = ctx.X.card - r' := by
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges ctx.G X_R
  let a0 := ctx.n.drop x'
  let b0 := dropSeqIter (ctx.m.drop (ctx.d - x')) ctx.k
  have hx'd := ctx.hS x' hx'S
  have hwle := achievableSet_le_delta ctx.hnd hw'A
  have hΔ_def0 : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  have hca0 : countGe a0 u = countGe ctx.n U' - x' := ns_countGe_drop_antitone ctx.hn.2.2 x' U'
  have hcb0 : countGe b0 v = countGe ctx.m V' - (ctx.d - x') := by
    dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ ctx.k v (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
    have : v + ctx.k = V' := by omega
    rw [this]
  have ha0_ne : a0 ≠ [] := fun hn0 => by
    have h0 : countGe a0 u = 0 := by rw [hn0]; simp [countGe]
    omega
  have hb0_ne : b0 ≠ [] := fun hn0 => by
    have h0 : countGe b0 v = 0 := by rw [hn0]; simp [countGe]
    omega
  have hmemF : (a0, b0) ∈ ctx.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    exact ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, by simp [b0]⟩
  have ha0_val : IsValidSeq a0 := (ctx.hF_val _ hmemF).1
  have hb0_val : IsValidSeq b0 := (ctx.hF_val _ hmemF).2
  have hr'_lt : r' < a0.length := by
    have h1 : countGe a0 u ≤ a0.length := by
      rw [← ns_countGe_one_eq_length ha0_val]; exact countGe_antitone_val a0 (by omega)
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (ctx.hG _ hmemF)) X_R (by omega))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B = ctx.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      refine ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      refine ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩,
        fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList G₁ ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
    rw [← (delIntEdgesList G₁ ctx.Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le ctx.G X_R) hw.1, hw.2⟩
  have hKcard := ctx.hodd K_star hK
  have hKb := ctx.hK_bounds hK
  have hsum_all : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ ctx.hnd
  have hΔ_def : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKb' := ctx.hK_bounds hKm; have hodd' := ctx.hodd K hKm
    have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      rw [← hodd']; exact Nat.div_le_div_left (by omega) (by omega)
    have h2 : (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 ≤ K.card / 2 := by
      have := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
    omega
  have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase K_star).card := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK), List.toFinset_card_of_nodup ctx.hnd]; omega
  obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase K_star).card)
  have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
  have hKb2 := ctx.hK_bounds hK₂m; have hodd2 := ctx.hodd K₂ hK₂m
  have hwb := (w_sub_q2_of_b ctx.hD5 hKb.1 hKb2.2.2.2 hKb2.1).2
  by_cases hKin : K_star ∈ Ks₁'
  · set Ks₁ := Ks₁'.erase K_star
    have hKs₁_sub : Ks₁ ⊆ ctx.Ks.toFinset.erase K_star := Finset.erase_subset_erase K_star hKs₁'
    set Ks₂ := (ctx.Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v + 1)
    have hW₁_eq : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 = ∑ K ∈ Ks₁', K.card / 2 := by
      have := Finset.add_sum_erase Ks₁' (fun K => K.card / 2) hKin; dsimp only [Ks₁]; omega
    have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + (∑ K ∈ Ks₁', K.card / 2) = (ctx.Ks.map (fun K => K.card / 2)).sum := by
      have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
      have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
      dsimp only [Ks₂]; omega
    have hQ₁_le : Q₁ ≤ ∑ K ∈ Ks₁, K.card / 2 := Finset.sum_le_sum (fun K hKm =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hKm))) u hu2)
    have hQ₂_le : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hKm =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hKm).1)) v hv2)
    set G := ((∑ K ∈ Ks₁, K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have hbG : bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 := by
      by_cases hK₂1 : K₂ ∈ Ks₁
      · have he1 := Finset.add_sum_erase Ks₁ (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (u + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := Ks₁.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (u + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub (Finset.mem_of_mem_erase hKm)))) u hu2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (u + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, Q₁]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (v + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (v + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hKm)).1)) v hv2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (v + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, Q₂]; omega
    have hca1 : countGe (a0.drop r') u = (countGe ctx.n U' - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r'))) +
        (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 := by
      rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
    have hcb1 : countGe b0 v = (countGe ctx.m V' - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')))) +
        (∑ K ∈ Ks₂, K.card / 2) + X_B.card := by
      rw [hcb0]; omega
    have hcap_le : starPackCapGe (a0.drop r') u (K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_star) u v - 0)) ≤
        gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      refine le_trans (starPackCapGe_le_div _ u _) ?_
      unfold gap2Q
      have hbc : noTrigBCap (bdryDef ctx.G ctx.D K_star) u v ≤ bdryDef ctx.G ctx.D K_star := by
        unfold noTrigBCap; split_ifs <;> omega
      exact Nat.div_le_div_right (by omega)
    have hq_lt := gap2Q_lt_w (w := K_star.card / 2) (bstar := bdryDef ctx.G ctx.D K_star) hKb.2.2.1 (by omega) hu2
    have hobs := lemma43_multi_smart (u := u) (v := v) (t := 0) ha1_val hb0_val hG1_arr ctx.hdisj hK hKs₁_sub (X := X_B) hbf1
      hu2 (by omega) (Nat.zero_le _)
      (by change starPackCapGe (a0.drop r') u _ + Q₁ < countGe (a0.drop r') u; omega)
      (by change Q₂ + X_B.card + 0 < countGe b0 v; omega)
    dsimp only at hobs
    rw [hH_eq] at hobs
    change countGe (a0.drop r') u + countGe b0 v ≤ starPackCapGe (a0.drop r') u _ + Q₁ + Q₂ + X_B.card + 0 + 1 +
      tauAB ctx.H (u - 1) (v - 1) at hobs
    exact ⟨u, v, G, hu2, hv2, huv, hnotEE, hbG, Or.inl (by omega)⟩
  · have hKs₁_sub : Ks₁' ⊆ ctx.Ks.toFinset.erase K_star := fun K hKm =>
      Finset.mem_erase.mpr ⟨fun heq => hKin (heq ▸ hKm), hKs₁' hKm⟩
    set Ks₂ := (ctx.Ks.toFinset.erase K_star) \ Ks₁'
    let Q₁ := ∑ K ∈ Ks₁', (K.card + bdryDef ctx.G ctx.D K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v + 1)
    have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + K_star.card / 2 + (∑ K ∈ Ks₁', K.card / 2) =
        (ctx.Ks.map (fun K => K.card / 2)).sum := by
      have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
      have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
      dsimp only [Ks₂]; omega
    have hQ₁_le : Q₁ ≤ ∑ K ∈ Ks₁', K.card / 2 := Finset.sum_le_sum (fun K hKm =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hKm))) u hu2)
    have hQ₂_le : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hKm =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hKm).1)) v hv2)
    set G := ((∑ K ∈ Ks₁', K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have hbG : bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 := by
      by_cases hK₂1 : K₂ ∈ Ks₁'
      · have he1 := Finset.add_sum_erase Ks₁' (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase Ks₁' (fun K => (K.card + bdryDef ctx.G ctx.D K) / (u + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := Ks₁'.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (u + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub (Finset.mem_of_mem_erase hKm)))) u hu2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (u + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, Q₁]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (v + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (v + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hKm)).1)) v hv2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (v + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, Q₂]; omega
    have hca1 : countGe (a0.drop r') u = (countGe ctx.n U' - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r'))) +
        (∑ K ∈ Ks₁', K.card / 2) := by
      rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
    have hcb1 : countGe (b0.drop X_B.card) v = (countGe ctx.m V' - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')))) +
        (∑ K ∈ Ks₂, K.card / 2) + K_star.card / 2 := by
      rw [ns_countGe_drop_antitone hb0_val.2.2, hcb0]; omega
    have hcap_le : starPackCapGe (b0.drop X_B.card) v (K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_star) u v - 0)) ≤
        gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      refine le_trans (starPackCapGe_le_div _ v _) ?_
      unfold gap2Q
      have hbc : noTrigBCap (bdryDef ctx.G ctx.D K_star) u v ≤ bdryDef ctx.G ctx.D K_star := by
        unfold noTrigBCap; split_ifs <;> omega
      exact Nat.div_le_div_right (by omega)
    have hq_lt := gap2Q_lt_w (w := K_star.card / 2) (bstar := bdryDef ctx.G ctx.D K_star) hKb.2.2.1 (by omega) hv2
    have hobs := lemma43_multi_smart_symm (u := u) (v := v) (t := 0) ha1_val hb0_val hG1_arr ctx.hdisj hK hKs₁_sub (X := X_B) hbf1
      (by omega) hv2 (Nat.zero_le _)
      (by change starPackCapGe (b0.drop X_B.card) v _ + Q₂ < countGe (b0.drop X_B.card) v; omega)
      (by change Q₁ + 0 < countGe (a0.drop r') u; omega)
    dsimp only at hobs
    rw [hH_eq] at hobs
    change countGe (a0.drop r') u + countGe (b0.drop X_B.card) v ≤
      starPackCapGe (b0.drop X_B.card) v _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (u - 1) (v - 1) at hobs
    exact ⟨u, v, G, hu2, hv2, huv, hnotEE, hbG, Or.inr (by omega)⟩

end Erdos561
