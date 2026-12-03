module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrig
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. `HasFitBdry` Predicate & Basic Properties -/

/-- Branch A trigger: some non-zero-offset-covered trapped layer `h ∈ ctx.T` has a witness with
`u = 1` or `v = 1` whose singleton side fits inside `K_star`. -/
def HasFitBdry (ctx : CaseIICtx) : Prop :=
  ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∃ w : TrappedWitness ctx h,
    (w.u = 1 ∧ excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) ∨
    (w.v = 1 ∧ excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)

/-- When `¬ HasFitBdry ctx` and `¬ IsZOCovered ctx h`, no witness can have `u = 1`. -/
lemma u1_witness_isZOCovered (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1) :
    IsZOCovered ctx h := by
  by_contra hnotZO
  have hnotfit : ¬ (excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) := fun hfit =>
    hnoFB ⟨h, w.hhT, hnotZO, w, Or.inl ⟨hu1, hfit⟩⟩
  push Not at hnotfit
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have hx_len : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hy_eq : countGe w.b' h = w.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
  have hy_pos : 1 ≤ countGe w.b' h := by
    rw [hy_eq]; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hu43 := caseII_u43_m_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hy_pos hnotfit
  change w.a'.length + countGe w.b' h ≤ starPackCap w.a' w.K_star.card + 1 + tauAB ctx.H 0 (h - 1) at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.a' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.ha' w.w_star
  exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩

/-- Symmetric `v = 1` version of `u1_witness_isZOCovered`. -/
lemma v1_witness_isZOCovered (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hv1 : w.v = 1) :
    IsZOCovered ctx h := by
  by_contra hnotZO
  have hnotfit : ¬ (excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) := fun hfit =>
    hnoFB ⟨h, w.hhT, hnotZO, w, Or.inr ⟨hv1, hfit⟩⟩
  push Not at hnotfit
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hu_eq : w.u = h := by have := w.huv; omega
  have hy_len : w.y_v = w.b'.length := by
    dsimp only [TrappedWitness.y_v]; rw [hv1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.b'.length => 1 ≤ w.b'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.hb'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hx_eq : countGe w.a' h = w.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu_eq]
  have hx_pos : 1 ≤ countGe w.a' h := by
    rw [hx_eq]; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx_pos hnotfit
  change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
  exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩

/-- When `¬ HasFitBdry ctx`, EVERY `h ∈ Icc 2 ctx.D` has `HasTauBound ctx h`. -/
lemma trig_all_hasTauBound (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) : HasTauBound ctx h := by
  by_cases hhT : h ∈ ctx.T
  · by_cases hzo : IsZOCovered ctx h
    · rcases hzo with ⟨α, β, hsum, _, hle⟩; exact ⟨α, β, hsum, hle⟩
    · match hcl : classify_trapped ctx hhT with
      | .fitBdryBlue w hu1 hfit => exact absurd ⟨h, hhT, hzo, w, Or.inl ⟨hu1, hfit⟩⟩ hnoFB
      | .fitBdryRed w hv1 hfit => exact absurd ⟨h, hhT, hzo, w, Or.inr ⟨hv1, hfit⟩⟩ hnoFB
      | .zeroOffset α β hsum _ hle _ => exact ⟨α, β, hsum, hle⟩
      | .packTrig w hu2 hv2 htau =>
        have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
        exact ⟨w.u - 1, w.v - 1, by have := w.huv; omega, by rcases htau with h1 | h1 <;> omega⟩
      | .noTrig w hu2 hv2 _ _ =>
        exact ⟨w.u - 1, w.v - 1, by have := w.huv; omega, noTrig_layerW_le_add_tauAB ctx hhT w hu2 hv2⟩
  · exact untrapped_hasTauBound ctx hh hhT

/-! ### 2. `TrappedWitness` `(U, V)` Representation & `c`-Shifting -/

lemma dropSeqIter_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (c : ℕ) :
    (dropSeqIter l c).Pairwise (· ≥ ·) := by
  unfold dropSeqIter
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hl with ⟨hx, hxs⟩
    simp only [List.filterMap_cons]
    split_ifs
    · refine List.pairwise_cons.mpr ⟨?_, ih hxs⟩
      intro y hy
      rcases List.mem_filterMap.mp hy with ⟨z, hz, hzeq⟩
      split_ifs at hzeq
      cases hzeq
      have := hx z hz; omega
    · exact ih hxs

/-- Exact `(x, c)` and `(U, V)` decomposition of any `TrappedWitness`. -/
lemma trappedWitness_to_UV {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∃ x ∈ ctx.S, ∃ c ≤ ctx.k,
      w.a = dropSeqIter (ctx.n.drop x) c ∧
      w.b = dropSeqIter (ctx.m.drop (ctx.d - x)) (ctx.k - c) ∧
      w.x_u = countGe ctx.n (w.u + c) - (x + w.W₁) ∧
      w.y_v = countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) ∧
      x + w.W₁ + w.x_u = countGe ctx.n (w.u + c) ∧
      ctx.d - x + w.W₂ + ctx.X.card + w.y_v = countGe ctx.m (w.v + (ctx.k - c)) := by
  obtain ⟨_, x, hxS, c, hc, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha_eq hb_eq
  have hx_u : w.x_u = countGe ctx.n (w.u + c) - (x + w.W₁) := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a']
    rw [ha_eq, ns_countGe_drop_antitone (by rw [← ha_eq]; exact w.ha.2.2),
      caseII_countGe_dropSeqIter _ c w.u w.hu1, ns_countGe_drop_antitone ctx.hn.2.2]
    omega
  have hy_v : w.y_v = countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.y_v, TrappedWitness.b']
    rw [hb_eq, ns_countGe_drop_antitone (by rw [← hb_eq]; exact w.hb.2.2),
      caseII_countGe_dropSeqIter _ (ctx.k - c) w.v w.hv1, ns_countGe_drop_antitone ctx.hm.2.2]
    omega
  have hxu_pos : 1 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_pos : 1 ≤ w.y_v := by have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  exact ⟨x, hxS, c, hc, ha_eq, hb_eq, hx_u, hy_v, by omega, by omega⟩

/-- Shift the `c` parameter of a `TrappedWitness` to any `c' ≤ ctx.k` with `c' + 1 ≤ U` and
`(ctx.k - c') + 1 ≤ V`, preserving `K_star, Ks₁, w_star, b_star, x_u, y_v` identically! -/
noncomputable def trappedWitness_shift_c {ctx : CaseIICtx} {h x c c' : ℕ}
    (w : TrappedWitness ctx h) (hxS : x ∈ ctx.S) (hc : c ≤ ctx.k) (hc' : c' ≤ ctx.k)
    (ha_eq : w.a = dropSeqIter (ctx.n.drop x) c)
    (hb_eq : w.b = dropSeqIter (ctx.m.drop (ctx.d - x)) (ctx.k - c))
    (hU_ok : c' + 1 ≤ w.u + c) (hV_ok : (ctx.k - c') + 1 ≤ w.v + (ctx.k - c)) :
    TrappedWitness ctx h := by
  let u' := w.u + c - c'
  let v' := w.v + (ctx.k - c) - (ctx.k - c')
  let a1 := dropSeqIter (ctx.n.drop x) c'
  let b1 := dropSeqIter (ctx.m.drop (ctx.d - x)) (ctx.k - c')
  have hca_eq : countGe (a1.drop w.W₁) u' = w.x_u := by
    have h1 : countGe (w.a.drop w.W₁) w.u = countGe ctx.n (w.u + c) - (x + w.W₁) := by
      rw [ha_eq, ns_countGe_drop_antitone (by rw [← ha_eq]; exact w.ha.2.2),
        caseII_countGe_dropSeqIter _ c w.u w.hu1, ns_countGe_drop_antitone ctx.hn.2.2]; omega
    have h2 : countGe (a1.drop w.W₁) u' = countGe ctx.n (u' + c') - (x + w.W₁) := by
      have ha1_anti : a1.Pairwise (· ≥ ·) := dropSeqIter_pairwise_ge ctx.hn.2.2.drop c'
      rw [ns_countGe_drop_antitone ha1_anti, caseII_countGe_dropSeqIter _ c' u' (by omega),
        ns_countGe_drop_antitone ctx.hn.2.2]; omega
    have hu'c : u' + c' = w.u + c := by omega
    rw [h2, hu'c, ← h1]; rfl
  have hcb_eq : countGe (b1.drop (w.W₂ + ctx.X.card)) v' = w.y_v := by
    have h1 : countGe (w.b.drop (w.W₂ + ctx.X.card)) w.v =
        countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) := by
      rw [hb_eq, ns_countGe_drop_antitone (by rw [← hb_eq]; exact w.hb.2.2),
        caseII_countGe_dropSeqIter _ (ctx.k - c) w.v w.hv1, ns_countGe_drop_antitone ctx.hm.2.2]; omega
    have h2 : countGe (b1.drop (w.W₂ + ctx.X.card)) v' =
        countGe ctx.m (v' + (ctx.k - c')) - (ctx.d - x + w.W₂ + ctx.X.card) := by
      have hb1_anti : b1.Pairwise (· ≥ ·) := dropSeqIter_pairwise_ge ctx.hm.2.2.drop (ctx.k - c')
      rw [ns_countGe_drop_antitone hb1_anti, caseII_countGe_dropSeqIter _ (ctx.k - c') v' (by omega),
        ns_countGe_drop_antitone ctx.hm.2.2]; omega
    have hv'c : v' + (ctx.k - c') = w.v + (ctx.k - c) := by omega
    rw [h2, hv'c, ← h1]; rfl
  have ha1_ne : a1 ≠ [] := fun hnil => by
    have h0 : countGe (a1.drop w.W₁) u' = 0 := by rw [hnil]; simp [countGe]
    have hlo := w.hxu_lo
    rw [h0] at hca_eq; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at hca_eq; omega
  have hb1_ne : b1 ≠ [] := fun hnil => by
    have h0 : countGe (b1.drop (w.W₂ + ctx.X.card)) v' = 0 := by rw [hnil]; simp [countGe]
    have hlo := w.hyv_lo
    rw [h0] at hcb_eq; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at hcb_eq; omega
  have hmem1 : (a1, b1) ∈ ctx.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    exact ⟨⟨ha1_ne, hb1_ne⟩, x, hxS, c', hc', rfl, rfl⟩
  exact
    { hhT := w.hhT, a := a1, b := b1, hmem := hmem1
      u := u', v := v', hu1 := by omega, hv1 := by omega, huv := by have := w.huv; omega
      K_star := w.K_star, hK := w.hK, Ks₁ := w.Ks₁, hKs₁ := w.hKs₁, hsumΔ := w.hsumΔ
      hxu_lo := by rw [show ∑ K ∈ w.Ks₁, K.card / 2 = w.W₁ from rfl, hca_eq]; exact w.hxu_lo
      hxu_hi := by rw [show ∑ K ∈ w.Ks₁, K.card / 2 = w.W₁ from rfl, hca_eq]; exact w.hxu_hi
      hyv_lo := by rw [show ∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, K.card / 2 = w.W₂ from rfl, hcb_eq]; exact w.hyv_lo
      hyv_hi := by rw [show ∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, K.card / 2 = w.W₂ from rfl, hcb_eq]; exact w.hyv_hi
      hWh := by
        rw [show ∑ K ∈ w.Ks₁, K.card / 2 = w.W₁ from rfl,
            show ∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, K.card / 2 = w.W₂ from rfl,
            hca_eq, hcb_eq]
        exact w.hWh
      hW'_lt := by
        rw [show ∑ K ∈ w.Ks₁, K.card / 2 = w.W₁ from rfl,
            show ∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, K.card / 2 = w.W₂ from rfl,
            hca_eq, hcb_eq]
        exact w.hW'_lt
      hW'_w := w.hW'_w, hWh_hi := w.hWh_hi }

/-- When `¬ HasFitBdry ctx` and `¬ IsZOCovered ctx h`, EVERY trapped witness `(w, x, c)` at `h`
satisfies `ctx.k + 2 ≤ w.u + c` and `ctx.k + 2 ≤ w.v + (ctx.k - c)`. -/
lemma bad_UV_ge_k_add_two (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h x c : ℕ}
    (w : TrappedWitness ctx h) (hnotZO : ¬ IsZOCovered ctx h)
    (hxS : x ∈ ctx.S) (hc : c ≤ ctx.k)
    (ha_eq : w.a = dropSeqIter (ctx.n.drop x) c)
    (hb_eq : w.b = dropSeqIter (ctx.m.drop (ctx.d - x)) (ctx.k - c)) :
    ctx.k + 2 ≤ w.u + c ∧ ctx.k + 2 ≤ w.v + (ctx.k - c) := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have huv := w.huv
  constructor
  · by_contra hlt; push Not at hlt
    let c' := w.u + c - 1
    have hc' : c' ≤ ctx.k := by have := w.hu1; omega
    let w' := trappedWitness_shift_c w hxS hc hc' ha_eq hb_eq (by have := w.hu1; omega) (by have := w.hu1; omega)
    have hu1' : w'.u = 1 := by dsimp only [w', trappedWitness_shift_c, c']; have := w.hu1; omega
    exact hnotZO (u1_witness_isZOCovered ctx hnoFB w' hu1')
  · by_contra hlt; push Not at hlt
    let c' := ctx.k - (w.v + (ctx.k - c) - 1)
    have hc' : c' ≤ ctx.k := Nat.sub_le ..
    let w' := trappedWitness_shift_c w hxS hc hc' ha_eq hb_eq (by have := w.hv1; omega) (by have := w.hv1; omega)
    have hv1' : w'.v = 1 := by dsimp only [w', trappedWitness_shift_c, c']; have := w.hv1; omega
    exact hnotZO (v1_witness_isZOCovered ctx hnoFB w' hv1')

/-! ### 3. `M = 2` Double-Tau Skip-at-`s` Degree Peel (`5 ≤ s ≤ D`) -/

/-- Generalizes `degree_peel_sum_double_tau_M2_zero` to skip a single `s ∈ Icc 5 D`:
`W_1(F') + W_2(F') + 2 * tauAB H α₂ β₂ + ∑_{5..s-1} ZO + ∑_{s+1..D} arb ≤ e(H)`. -/
theorem degree_peel_sum_double_tau_M2_skip {N D s L_bound α₂ β₂ : ℕ}
    (hs5 : 5 ≤ s) (_hsD : s ≤ D) (hsum2 : α₂ + β₂ = 3)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 5 (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d' S' k) h) + 2 * tauAB H α₂ β₂ +
      (∑ h ∈ Finset.Icc 5 (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h) + 2 * tauAB G α₂ β₂ +
        (∑ h ∈ Finset.Icc 5 (s - 1), tauAB G (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg3 : ∀ v : Fin N, G.degree v ≤ 3
    · have htau1 : ∑ h ∈ Finset.Icc 5 (s - 1), tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have ⟨hsum, hz⟩ := hzo h hh; have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg3 v; omega) hz))
      have htau2 : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have hsum := hhi h hh; have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdeg3 v; omega)))
      rw [htau1, htau2, add_zero, add_zero]
      by_cases hα0 : α₂ = 0
      · have h0 : tauAB G α₂ β₂ = 0 := tauAB_eq_zero_of_hasABColoring
          (hasABColoring_zeroOffset (fun v => by have := hdeg3 v; omega) (Or.inl hα0))
        rw [h0, mul_zero, add_zero]
        exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) 2)
          (hIH le_rfl hn hm hS₀ hG hL)
      · by_cases hβ0 : β₂ = 0
        · have h0 : tauAB G α₂ β₂ = 0 := tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg3 v; omega) (Or.inr (Or.inl hβ0)))
          rw [h0, mul_zero, add_zero]
          exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) 2)
            (hIH le_rfl hn hm hS₀ hG hL)
        · have hcases : (α₂ = 1 ∧ β₂ = 2) ∨ (α₂ = 2 ∧ β₂ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact double_tau_M2_base hdeg3 hn hm hS₀ hG hIH hL
          · rw [tauAB_comm]; exact double_tau_M2_base hdeg3 hn hm hS₀ hG hIH hL
    · push Not at hdeg3
      obtain ⟨v₀, hv₀⟩ := hdeg3
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : 4 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hG₁_eq : G₁ = deleteVertsEdges G {v} := by
        ext x y; simp [G₁, deleteVertexEdges, deleteVertsEdges]
      set S₁ := finsetAdd S₀ (Finset.range 2)
      have hS₁ : ∀ z ∈ S₁, z ≤ d₀ + 1 := finsetAdd_range_le hS₀
      have hG₁_arr : ArrowsFam G₁ (shiftFam n m (d₀ + 1) S₁ k) := by
        rw [hG₁_eq]; simpa [Finset.card_singleton] using arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) S₁ k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl (d₀ + 1) S₁ hS₁ hG₁_arr hL₁
      have hW_drop : ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h ≤
          2 + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
        calc ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ Finset.Icc 1 2, (1 + layerW (shiftFam n m (d₀ + 1) S₁ k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = 2 + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      have htau2_drop : tauAB G α₂ β₂ ≤ 1 + tauAB G₁ α₂ β₂ := by
        have := tauAB_le_deleteVertexEdges_succ G v α₂ β₂
        change tauAB G α₂ β₂ ≤ tauAB G₁ α₂ β₂ + 1 at this; omega
      have htau1_drop : ∑ h ∈ Finset.Icc 5 (s - 1), tauAB G (αf h) (βf h) ≤
          (min (G.degree v) (s - 1) - 4) + ∑ h ∈ Finset.Icc 5 (s - 1), tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc 5 (s - 1),
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have ⟨hsum, hz⟩ := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_zeroOffset (fun u => by have := hv_max u (Finset.mem_univ u); omega) hz)
            omega
        calc ∑ h ∈ Finset.Icc 5 (s - 1), tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc 5 (s - 1), if h ≤ G.degree v then 1 else 0) +
                ∑ h ∈ Finset.Icc 5 (s - 1), tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (min (G.degree v) (s - 1) - 4) + ∑ h ∈ Finset.Icc 5 (s - 1), tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc 5 (s - 1)).filter (fun h => h ≤ G.degree v) ⊆
                  Finset.Icc 5 (min (G.degree v) (s - 1)) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                rcases Finset.mem_Icc.mp h1 with ⟨ha, hb⟩
                exact Finset.mem_Icc.mpr ⟨ha, le_min h2 hb⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      have htau3_drop : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) ≤
          (G.degree v + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc (s + 1) D,
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v + 1 then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v + 1
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have hsum := hhi h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_of_deg_lt_add (fun u => by have := hv_max u (Finset.mem_univ u); omega))
            omega
        calc ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc (s + 1) D, if h ≤ G.degree v + 1 then 1 else 0) +
                ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (G.degree v + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc (s + 1) D).filter (fun h => h ≤ G.degree v + 1) ⊆
                  Finset.Icc (s + 1) (G.degree v + 1) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      omega

/-! ### 4. Clean 1-Call Closure Wrappers for Case C4 -/

/-- Sum split helper for `Icc 1 D` around `M` and a skipped index `s ∈ Icc (M + 1) D`. -/
lemma sum_Icc_split_skip (f : ℕ → ℕ) {M s D : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), f h) +
      f s + (∑ h ∈ Finset.Icc (s + 1) D, f h) := by
  have h1 : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have h2 : Finset.Icc (M + 1) D = Finset.Icc (M + 1) (s - 1) ∪ insert s (Finset.Icc (s + 1) D) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd2 : Disjoint (Finset.Icc (M + 1) (s - 1)) (insert s (Finset.Icc (s + 1) D)) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
  have hd3 : s ∉ Finset.Icc (s + 1) D := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, Finset.sum_insert hd3]; ring

/-- 1-call closure via `degree_peel_sum_skip_one` with explicit per-layer surplus function `surp`. -/
theorem trig_close_skip_one (ctx : CaseIICtx) {M s : ℕ}
    (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (αf βf : ℕ → ℕ) (surp : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      αf h + βf h = h - 1 ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hpay : layerW ctx.F s ≤ ctx.Δ +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) + ctx.Bonus) : ctx.Goal := by
  have hpeel := degree_peel_sum_skip_one hM1 hMs hsD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH
    ctx.hF'_lt αf βf (fun h hh => ⟨(hzo h hh).1, (hzo h hh).2.1⟩) (fun h hh => (hhi h hh).1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + _ + _ ≤ ctx.H.edgeSet.ncard at hpeel
  have hsum_low : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_zo : (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) ≤
      (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), (layerW ctx.F h + surp h)
        ≤ ∑ h ∈ Finset.Icc (M + 1) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hzo h hh).2.2)
      _ = (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 1) = s - 1 - M := by omega
          rw [this]
  have hsum_hi : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surp h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hhi h hh).2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) hM1 hMs hsD
  have hΔ_sum : M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + (s - 1 - M) + 1 + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + (s - 1 - M) + 1 + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal
  omega


end Erdos561
