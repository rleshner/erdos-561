module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdrySymm
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigRem

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma swap_swap_eq (ctx : CaseIICtx) : ctx.swap.swap = ctx := by
  have hS_inv : (ctx.S.image (fun y => ctx.d - y)).image (fun y => ctx.d - y) = ctx.S := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzd := ctx.hS z hz
      have heq : ctx.d - (ctx.d - z) = z := by omega
      rwa [heq]
    · intro hx
      have hxd := ctx.hS x hx
      refine ⟨ctx.d - x, ⟨x, hx, rfl⟩, ?_⟩
      omega
  cases ctx
  dsimp only [CaseIICtx.swap] at hS_inv ⊢
  congr

lemma swap_layerW_F (ctx : CaseIICtx) (h : ℕ) :
    layerW ctx.swap.F h = layerW ctx.F h := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  rw [hF_sw, layerW_image_swap]

lemma swap_T_eq (ctx : CaseIICtx) : ctx.swap.T = ctx.T := by
  ext j
  simp only [CaseIICtx.T, mem_trappedLayers_iff, swap_layerW_F, swap_layerW_F']
  rfl

private lemma swap_S_rest_eq (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) :
    ctx.swap.S_rest K_star =
      (ctx.S_rest K_star).image (fun z => (ctx.d + ctx.Δ_rest K_star) - z) := by
  ext z
  simp only [CaseIICtx.S_rest, mem_finsetAdd_iff, Finset.mem_image, CaseIICtx.swap]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, b, hb, rfl⟩
    have hx_le := ctx.hS x hx
    have hb_le := achievableSet_le_delta (ctx.hnd.erase K_star) hb
    have hsym := CaseIICtx.caseII_achievableSet_symm (ctx.hnd.erase K_star) ctx.X hb
    refine ⟨x + (ctx.Δ_rest K_star - b), ⟨x, hx, ctx.Δ_rest K_star - b, hsym, rfl⟩, ?_⟩
    dsimp only [CaseIICtx.Δ_rest] at hb_le ⊢; omega
  · rintro ⟨_, ⟨x, hx, b, hb, rfl⟩, rfl⟩
    have hx_le := ctx.hS x hx
    have hb_le := achievableSet_le_delta (ctx.hnd.erase K_star) hb
    have hsym := CaseIICtx.caseII_achievableSet_symm (ctx.hnd.erase K_star) ctx.X hb
    refine ⟨ctx.d - x, ⟨x, hx, rfl⟩, ctx.Δ_rest K_star - b, hsym, ?_⟩
    dsimp only [CaseIICtx.Δ_rest] at hb_le ⊢; omega

lemma swap_layerW_F_blue_eq_F_red (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) (h : ℕ) :
    layerW (ctx.swap.F_red K_star) h = layerW (ctx.F_blue K_star) h := by
  have hF_sw : ctx.swap.F_red K_star = (ctx.F_blue K_star).image Prod.swap := by
    change shiftFam (exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) ctx.n
        (ctx.d + ctx.Δ_rest K_star) (ctx.swap.S_rest K_star) ctx.k =
      (shiftFam ctx.n (exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k)
        (ctx.d + ctx.Δ_rest K_star) (ctx.S_rest K_star) ctx.k).image Prod.swap
    rw [swap_S_rest_eq ctx K_star]
    exact shiftFam_swap (ctx.hS_rest K_star)
  rw [hF_sw, layerW_image_swap]

lemma swap_layerW_F_red_eq_F_blue (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) (h : ℕ) :
    layerW (ctx.swap.F_blue K_star) h = layerW (ctx.F_red K_star) h := by
  have hF_sw : ctx.swap.F_blue K_star = (ctx.F_red K_star).image Prod.swap := by
    change shiftFam ctx.m (exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k)
        (ctx.d + ctx.Δ_rest K_star) (ctx.swap.S_rest K_star) ctx.k =
      (shiftFam (exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) ctx.m
        (ctx.d + ctx.Δ_rest K_star) (ctx.S_rest K_star) ctx.k).image Prod.swap
    rw [swap_S_rest_eq ctx K_star]
    exact shiftFam_swap (ctx.hS_rest K_star)
  rw [hF_sw, layerW_image_swap]

theorem trappedWitness_swap {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∃ w_sw : TrappedWitness ctx.swap h,
      w_sw.K_star = w.K_star ∧
      w_sw.u = w.v ∧
      w_sw.v = w.u ∧
      w_sw.x_u = w.y_v + ctx.X.card ∧
      w_sw.y_v = w.x_u - ctx.X.card ∧
      w_sw.a' = w.b.drop w.W₂ ∧
      w_sw.b' = w.a'.drop ctx.X.card := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  have hW_sw := swap_layerW_F ctx h
  have hW'_sw := swap_layerW_F' ctx h
  have hT_sw := swap_T_eq ctx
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
  have hb_drop_val : IsValidSeq (w.b.drop w.W₂) := by
    have h1 : countGe w.b' w.v ≤ w.b'.length := by
      rw [countGe_eq_card_fin]
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin w.b'.length => w.v ≤ w.b'[i]))
    have h2 : 2 ≤ countGe w.b' w.v := w.hyv_lo
    dsimp only [TrappedWitness.b'] at h1 h2
    rw [List.length_drop] at h1
    exact isValidSeq_drop w.hb w.W₂ (by omega)
  have hxb_eq : countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v =
      w.y_v + ctx.X.card := by
    change countGe (w.b.drop w.W₂) w.v = w.y_v + ctx.X.card
    have hdrop : w.b' = (w.b.drop w.W₂).drop ctx.X.card := by
      dsimp only [TrappedWitness.b']; rw [List.drop_drop]
    have h1 : countGe ((w.b.drop w.W₂).drop ctx.X.card) w.v =
        countGe (w.b.drop w.W₂) w.v - ctx.X.card :=
      ns_countGe_drop_antitone hb_drop_val.2.2 ctx.X.card w.v
    have h1' : w.y_v = countGe (w.b.drop w.W₂) w.v - ctx.X.card := by
      dsimp only [TrappedWitness.y_v]; rwa [hdrop]
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    omega
  have hya_eq : countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u =
      w.x_u - ctx.X.card := by
    rw [hKs₂_sw_eq]
    have hdrop : w.a.drop ((∑ K ∈ w.Ks₁, K.card / 2) + ctx.X.card) = w.a'.drop ctx.X.card := by
      dsimp only [TrappedWitness.a', TrappedWitness.W₁]; rw [List.drop_drop]
    rw [hdrop, ns_countGe_drop_antitone w.ha'.2.2]; rfl
  have hxu_lo_w := w.hxu_lo
  have hxu_hi_w := w.hxu_hi
  have hyv_lo_w := w.hyv_lo
  have hyv_hi_w := w.hyv_hi
  have hsum_xy : (w.y_v + ctx.X.card) + (w.x_u - ctx.X.card) = w.x_u + w.y_v := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
  let w_sw : TrappedWitness ctx.swap h :=
    { hhT := hT_sw ▸ w.hhT
      a := w.b
      b := w.a
      hmem := by rw [hF_sw]; exact Finset.mem_image.mpr ⟨(w.a, w.b), w.hmem, rfl⟩
      u := w.v
      v := w.u
      hu1 := w.hv1
      hv1 := w.hu1
      huv := by have := w.huv; omega
      K_star := w.K_star
      hK := w.hK
      Ks₁ := Ks₁_sw
      hKs₁ := hKs₁_sw_sub
      hsumΔ := hsum_sw
      hxu_lo := by
        change ctx.X.card + 2 ≤ countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v
        rw [hxb_eq]; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at *; omega
      hxu_hi := by
        change countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v ≤ w.K_star.card / 2
        rw [hxb_eq]; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at *; omega
      hyv_lo := by
        change 2 ≤ countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u
        rw [hya_eq]; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
      hyv_hi := by
        change countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u ≤
          w.K_star.card / 2 - ctx.X.card
        rw [hya_eq]; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
      hWh := by
        change layerW ctx.swap.F h =
          ((∑ K ∈ Ks₁_sw, K.card / 2) +
            (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card) +
          (countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v +
           countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1)
        rw [hW_sw, hxb_eq, hya_eq, hsum_xy, hKs₂_sw_eq]
        have hW := w.hWh
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, Ks₁_sw] at hW ⊢
        omega
      hW'_lt := by
        change layerW ctx.swap.F' h + w.K_star.card / 2 <
          countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) w.v +
            countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1
        rw [hW'_sw, hxb_eq, hya_eq, hsum_xy]
        exact w.hW'_lt
      hW'_w := by rw [hW'_sw]; exact w.hW'_w
      hWh_hi := by rw [hW_sw]; exact w.hWh_hi }
  refine ⟨w_sw, rfl, rfl, rfl, hxb_eq, hya_eq, rfl, ?_⟩
  change w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card) =
    w.a'.drop ctx.X.card
  rw [hKs₂_sw_eq]
  dsimp only [TrappedWitness.a', TrappedWitness.W₁]
  rw [List.drop_drop]

private lemma sum_add_len_drop_le (l : List ℕ) (r : ℕ) :
    (l.drop r).sum + (l.drop r).length ≤ l.sum + l.length := by
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.drop_succ_cons, List.sum_cons, List.length_cons]
      have h := ih xs
      omega

private lemma hasFitBdry_swap_of (ctx : CaseIICtx) (hFB : HasFitBdry ctx) :
    HasFitBdry ctx.swap := by
  rcases hFB with ⟨h, hhT, hnotZO, w, ⟨hu1, hfit⟩ | ⟨hv1, hfit⟩⟩
  · obtain ⟨w_sw, hK_eq, _, hv_eq, _, _, _, hb'_eq⟩ := trappedWitness_swap w
    have hnotZO_sw : ¬ IsZOCovered ctx.swap h := fun hzo =>
      hnotZO ((isZOCovered_swap_iff ctx h).mp hzo)
    refine ⟨h, (swap_T_eq ctx).symm ▸ hhT, hnotZO_sw, w_sw, Or.inr ⟨hv_eq.trans hu1, ?_⟩⟩
    have hsumA := list_sum_eq_len_add_excessSum w.ha'
    have hsumB := list_sum_eq_len_add_excessSum w_sw.hb'
    have hdrop := sum_add_len_drop_le w.a' ctx.X.card
    rw [← hb'_eq] at hdrop
    rw [hsumA, hsumB] at hdrop
    have hle : excessSum w_sw.b' + 2 * w_sw.b'.length ≤ excessSum w.a' + 2 * w.a'.length := by
      linarith only [hdrop]
    rw [hK_eq]
    exact le_trans hle hfit
  · obtain ⟨w_sw, hu1_sw, hfit_sw, hnotZO_sw⟩ := trappedWitness_swap_blue w hv1 hnotZO
    exact ⟨h, (swap_T_eq ctx).symm ▸ hhT, hnotZO_sw, w_sw, Or.inl ⟨hu1_sw, hfit_sw⟩⟩

lemma hasFitBdry_swap_iff (ctx : CaseIICtx) : HasFitBdry ctx.swap ↔ HasFitBdry ctx := by
  constructor
  · intro hFB_sw
    have h := hasFitBdry_swap_of ctx.swap hFB_sw
    rwa [swap_swap_eq] at h
  · exact hasFitBdry_swap_of ctx

private noncomputable def redTrigSet (c : CaseIICtx) (K_max : Finset (Fin c.N)) : Finset ℕ :=
  c.T.filter (fun h => ¬ IsZOCovered c h ∧
    ∃ w : TrappedWitness c h, w.K_star = K_max ∧ 2 ≤ w.u ∧ 2 ≤ w.v ∧
      gap2Q w.w_star w.b_star w.u < w.x_u)

private lemma witness_Kmax_noTrig_above {c : CaseIICtx} (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    {h_trig h : ℕ} (hhT : h ∈ c.T) (hgt : h_trig < h)
    (hhi_c : ∀ j ∈ redTrigSet c K_max, j ≤ h_trig)
    (hhi_sw : ∀ j ∈ redTrigSet c.swap K_max, j ≤ h_trig) :
    IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = K_max ∧ IsNoTrigBounded w := by
  by_cases hzo : IsZOCovered c h
  · exact Or.inl hzo
  · right
    let w₀ := c.witness_of_mem_T hhT
    obtain ⟨w, hK_eq, _, _, _, _, _⟩ :=
      trappedWitness_transfer_to_larger_K w₀ hK_max (hK_max_ge w₀.K_star w₀.hK)
    have hu2 : 2 ≤ w.u := by
      have := w.hu1
      by_contra hlt; push Not at hlt
      exact hzo (u1_witness_isZOCovered c hnoFB w (by omega))
    have hv2 : 2 ≤ w.v := by
      have := w.hv1
      by_contra hlt; push Not at hlt
      exact hzo (v1_witness_isZOCovered c hnoFB w (by omega))
    have hx_le : w.x_u ≤ gap2Q w.w_star w.b_star w.u := by
      by_contra hx_gt; push Not at hx_gt
      have hmem : h ∈ redTrigSet c K_max :=
        Finset.mem_filter.mpr ⟨hhT, hzo, w, hK_eq, hu2, hv2, hx_gt⟩
      have := hhi_c h hmem; omega
    have hy_le : w.y_v ≤ gap2Q w.w_star w.b_star w.v := by
      by_contra hy_gt; push Not at hy_gt
      obtain ⟨w_sw, hK_sw, hu_sw, hv_sw, hx_sw, _, _, _⟩ := trappedWitness_swap w
      have hhT_sw : h ∈ c.swap.T := (swap_T_eq c).symm ▸ hhT
      have hnotZO_sw : ¬ IsZOCovered c.swap h := fun hz =>
        hzo ((isZOCovered_swap_iff c h).mp hz)
      have hw_star_eq : w_sw.w_star = w.w_star := congrArg (fun K => K.card / 2) hK_sw
      have hb_star_eq : w_sw.b_star = w.b_star := congrArg (bdryDef c.G c.D) hK_sw
      have hx_sw_gt : gap2Q w_sw.w_star w_sw.b_star w_sw.u < w_sw.x_u := by
        rw [hw_star_eq, hb_star_eq, hu_sw, hx_sw]; omega
      have hu2_sw : 2 ≤ w_sw.u := by rw [hu_sw]; exact hv2
      have hv2_sw : 2 ≤ w_sw.v := by rw [hv_sw]; exact hu2
      have hmem_sw : h ∈ redTrigSet c.swap K_max :=
        Finset.mem_filter.mpr ⟨hhT_sw, hnotZO_sw, w_sw, hK_sw.trans hK_eq,
          hu2_sw, hv2_sw, hx_sw_gt⟩
      have := hhi_sw h hmem_sw; omega
    exact ⟨w, hK_eq, hu2, hv2, hx_le, hy_le⟩

/-- The remaining red trigger cases on a fixed graph and color orientation. -/
abbrev RedKmaxRemainder (c : CaseIICtx) : Prop :=
  CaseIITopData c → ¬ HasFitBdry c →
      ∀ {Km : Finset (Fin c.N)} (_hKm : Km ∈ c.Ks),
      (∀ K ∈ c.Ks, K.card ≤ Km.card) →
      ∀ {ht : ℕ}, ht ∈ c.T → ¬ IsZOCovered c ht →
      (∀ h ∈ c.T, ht < h →
        IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = Km ∧ IsNoTrigBounded w) →
      ∀ (wt : TrappedWitness c ht), wt.K_star = Km →
      2 ≤ wt.u → 2 ≤ wt.v →
      gap2Q wt.w_star wt.b_star wt.u < wt.x_u →
      ∀ (_hnt : 1 ≤ exactRemQKCount c.n (Km.card / 2) (bdryDef c.G c.D Km) c.k 1),
      (layerW c.F ht - c.Δ) +
        (wt.w_star - (2 * wt.w_star + 1 + noTrigBCap wt.b_star wt.u wt.v) / (wt.u + 1)) ≤
        tauAB c.H (wt.u - 1) (wt.v - 1) →
      ∀ {h_rem : ℕ}, min wt.u wt.v + 1 ≤ h_rem → h_rem ≤ c.D → h_rem ≠ ht →
      c.Δ + layerW (c.F_red Km) h_rem < layerW c.F h_rem →
      (∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red Km) h) →
      (∃ h_bad ∈ Finset.Icc h_rem c.D, ¬ IsZOCovered c h_bad) →
      (h_rem < ht →
        c.Δ + (wt.w_star - (2 * wt.w_star + 1 + noTrigBCap wt.b_star wt.u wt.v) / (wt.u + 1)) +
          c.Bonus < layerW c.F h_rem) →
      c.Goal

private lemma run_red_Kmax (c : CaseIICtx) (htop_c : CaseIITopData c) (hnoFB_c : ¬ HasFitBdry c)
    (hnotC1_c : ¬ ∀ h ∈ Finset.Icc (c.T.min' c.hT_ne) c.D, IsZOCovered c h)
    {K_max : Finset (Fin c.N)} (hK_max_c : K_max ∈ c.Ks)
    (hK_max_ge_c : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    {h_trig : ℕ} (hmem_c : h_trig ∈ redTrigSet c K_max)
    (hhi1 : ∀ j ∈ redTrigSet c K_max, j ≤ h_trig)
    (hhi2 : ∀ j ∈ redTrigSet c.swap K_max, j ≤ h_trig)
    (hRedClose : RedKmaxRemainder c) : c.Goal := by
  rcases Finset.mem_filter.mp hmem_c with ⟨hh_trig_T, hnotZO_trig, w_trig, hK_eq, hu2, hv2, htrig_red⟩
  have hmax_c : ∀ h ∈ c.T, h_trig < h →
      IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = K_max ∧ IsNoTrigBounded w :=
    fun h hhT hgt => witness_Kmax_noTrig_above hnoFB_c hK_max_c hK_max_ge_c hhT hgt hhi1 hhi2
  have ⟨hnt, hlow_uv, htrig_dom⟩ :=
    triggered_k0_Fred_bounds c htop_c.hk0 hK_max_c w_trig hK_eq hu2 hv2 htrig_red
  have hbc_le : noTrigBCap w_trig.b_star w_trig.u w_trig.v ≤ w_trig.b_star := by
    unfold noTrigBCap; split_ifs <;> omega
  have htrig_red_cap :
      (2 * w_trig.w_star + 1 + noTrigBCap w_trig.b_star w_trig.u w_trig.v) / (w_trig.u + 1) < w_trig.x_u :=
    lt_of_le_of_lt (Nat.div_le_div_right (by omega)) htrig_red
  have ⟨htrig_tau, _⟩ := witness_multi_triggered_red w_trig hu2 hv2 htrig_red_cap
  refine close_or_isolate_F_rem c hnoFB_c hnotC1_c w_trig hu2 hv2 htrig_tau hlow_uv (by omega)
    (c.close_by_remRed_ctx hK_max_c hnt)
    (fun hM1 hMD αf βf hsp hg => c.close_by_dpZ_remRed_ctx hK_max_c hnt hM1 hMD αf βf hsp hg)
    (fun hM1 hMD αf βf hsm hg => c.close_by_dpAB_remRed_ctx hK_max_c hnt hM1 hMD αf βf hsm hg) ?_
  intro h_rem hhrem_lo hhrem_hi hhrem_ne hhrem_lt hlow_rem hbad_rem hno_skip_rem
  exact hRedClose htop_c hnoFB_c hK_max_c hK_max_ge_c hh_trig_T hnotZO_trig hmax_c
    w_trig hK_eq hu2 hv2 htrig_red hnt htrig_tau
    hhrem_lo hhrem_hi hhrem_ne hhrem_lt hlow_rem hbad_rem hno_skip_rem

theorem triggered_reduce_to_red_Kmax_or_swap (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w)
    (red : RedKmaxRemainder ctx) (blue : RedKmaxRemainder ctx.swap) :
    ctx.Goal := by
  have hKs_ne : ctx.Ks.toFinset.Nonempty :=
    ⟨ctx.Ks.head ctx.hne, List.mem_toFinset.mpr (List.head_mem ctx.hne)⟩
  obtain ⟨K_max, hK_max_fin, hK_max_fin_ge⟩ := Finset.exists_max_image ctx.Ks.toFinset Finset.card hKs_ne
  have hK_max : K_max ∈ ctx.Ks := List.mem_toFinset.mp hK_max_fin
  have hK_max_ge : ∀ K ∈ ctx.Ks, K.card ≤ K_max.card := fun K hK =>
    hK_max_fin_ge K (List.mem_toFinset.mpr hK)
  set U := redTrigSet ctx K_max ∪ redTrigSet ctx.swap K_max
  have hU_ne : U.Nonempty := by
    rcases hexTrig with ⟨h₀, hh₀T, hnotZ₀, hnoNT₀⟩
    let w_raw := ctx.witness_of_mem_T hh₀T
    obtain ⟨w₀, hK₀, _, _, _, _, _⟩ :=
      trappedWitness_transfer_to_larger_K w_raw hK_max (hK_max_ge w_raw.K_star w_raw.hK)
    have hu2₀ : 2 ≤ w₀.u := by
      have := w₀.hu1; by_contra hlt; push Not at hlt
      exact hnotZ₀ (u1_witness_isZOCovered ctx hnoFB w₀ (by omega))
    have hv2₀ : 2 ≤ w₀.v := by
      have := w₀.hv1; by_contra hlt; push Not at hlt
      exact hnotZ₀ (v1_witness_isZOCovered ctx hnoFB w₀ (by omega))
    have hnot := hnoNT₀ w₀
    unfold IsNoTrigBounded at hnot; push Not at hnot
    by_cases hx : gap2Q w₀.w_star w₀.b_star w₀.u < w₀.x_u
    · exact ⟨h₀, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh₀T, hnotZ₀, w₀, hK₀, hu2₀, hv2₀, hx⟩)⟩
    · have hy : gap2Q w₀.w_star w₀.b_star w₀.v < w₀.y_v := hnot hu2₀ hv2₀ (by unfold gap2Q at hx; omega)
      obtain ⟨w_sw, hK_sw, hu_sw, hv_sw, hx_sw, _, _, _⟩ := trappedWitness_swap w₀
      have hh₀T_sw : h₀ ∈ ctx.swap.T := (swap_T_eq ctx).symm ▸ hh₀T
      have hnotZ₀_sw : ¬ IsZOCovered ctx.swap h₀ := fun hz =>
        hnotZ₀ ((isZOCovered_swap_iff ctx h₀).mp hz)
      have hw_eq : w_sw.w_star = w₀.w_star := congrArg (fun K => K.card / 2) hK_sw
      have hb_eq : w_sw.b_star = w₀.b_star := congrArg (bdryDef ctx.G ctx.D) hK_sw
      have hx_sw_gt : gap2Q w_sw.w_star w_sw.b_star w_sw.u < w_sw.x_u := by
        rw [hw_eq, hb_eq, hu_sw, hx_sw]; omega
      have hu2_sw : 2 ≤ w_sw.u := by rw [hu_sw]; exact hv2₀
      have hv2_sw : 2 ≤ w_sw.v := by rw [hv_sw]; exact hu2₀
      exact ⟨h₀, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hh₀T_sw, hnotZ₀_sw, w_sw, hK_sw.trans hK₀, hu2_sw, hv2_sw, hx_sw_gt⟩)⟩
  set h_trig := U.max' hU_ne
  have hh_trig_U : h_trig ∈ U := Finset.max'_mem U hU_ne
  have hhi_ctx : ∀ j ∈ redTrigSet ctx K_max, j ≤ h_trig := fun j hj =>
    Finset.le_max' U j (Finset.mem_union_left _ hj)
  have hhi_sw : ∀ j ∈ redTrigSet ctx.swap K_max, j ≤ h_trig := fun j hj =>
    Finset.le_max' U j (Finset.mem_union_right _ hj)
  rcases Finset.mem_union.mp hh_trig_U with hmem_ctx | hmem_sw
  · exact run_red_Kmax ctx htop hnoFB hnotC1 hK_max hK_max_ge hmem_ctx hhi_ctx hhi_sw red
  · rw [← CaseIICtx.swap_goal_iff ctx]
    have hnoFB_sw : ¬ HasFitBdry ctx.swap := fun h => hnoFB ((hasFitBdry_swap_iff ctx).mp h)
    have hnotC1_sw : ¬ ∀ h ∈ Finset.Icc (ctx.swap.T.min' ctx.swap.hT_ne) ctx.swap.D, IsZOCovered ctx.swap h := by
      intro hall; apply hnotC1; intro h hh
      have hmin_eq : ctx.swap.T.min' ctx.swap.hT_ne = ctx.T.min' ctx.hT_ne := by
        simp only [swap_T_eq]
      have hh_sw : h ∈ Finset.Icc (ctx.swap.T.min' ctx.swap.hT_ne) ctx.swap.D := by
        rwa [hmin_eq]
      exact (isZOCovered_swap_iff ctx h).mp (hall h hh_sw)
    have hhi_sw_sw : ∀ j ∈ redTrigSet ctx.swap.swap K_max, j ≤ h_trig := by
      intro j hj
      have hj' : j ∈ redTrigSet ctx K_max := by
        unfold redTrigSet at hj ⊢
        rcases Finset.mem_filter.mp hj with ⟨hjT, hnotZ, w, hKw, hu2, hv2, hx⟩
        have hjT' : j ∈ ctx.T := by rw [swap_T_eq, swap_T_eq] at hjT; exact hjT
        have hnotZ' : ¬ IsZOCovered ctx j := fun hz =>
          hnotZ ((isZOCovered_swap_iff ctx.swap j).mpr ((isZOCovered_swap_iff ctx j).mpr hz))
        have hpred : (∃ w' : TrappedWitness ctx.swap.swap j,
            HEq w'.K_star K_max ∧ 2 ≤ w'.u ∧ 2 ≤ w'.v ∧ gap2Q w'.w_star w'.b_star w'.u < w'.x_u) :=
          ⟨w, heq_of_eq hKw, hu2, hv2, hx⟩
        rw [swap_swap_eq ctx] at hpred
        rcases hpred with ⟨w', hKw', hu2', hv2', hx'⟩
        exact Finset.mem_filter.mpr ⟨hjT', hnotZ', w', eq_of_heq hKw', hu2', hv2', hx'⟩
      exact hhi_ctx j hj'
    exact run_red_Kmax ctx.swap htop.swap hnoFB_sw hnotC1_sw hK_max hK_max_ge hmem_sw hhi_sw hhi_sw_sw blue

theorem triggered_reduce_to_red_Kmax (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w)
    (hRedClose : ∀ c, RedKmaxRemainder c) : ctx.Goal :=
  triggered_reduce_to_red_Kmax_or_swap ctx htop hnoFB hnotC1 hexTrig (hRedClose ctx) (hRedClose ctx.swap)

end Erdos561

end
