module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKFitBdry

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- On `shiftFam n m d S 0`, if `(a_top, b_top) ∈ shiftFam` has `b_top[0] = 2`, then for any
`(a, b) ∈ shiftFam` and any `u, v ≥ 1` with `1 ≤ countGe a u` and `1 ≤ countGe b v`:
1. If `v = 2`, then either `countGe b 2 ≤ countGe b_top 2` (when `x ≤ x₀`), or
   `countGe a u + countGe b 2 - 1 ≤ countGe a_top u + countGe b_top 2 - 1` (when `x > x₀`).
2. If `v ≥ 3`, then `countGe a u + countGe b v - 1 ≤ countGe a_top u - 1`. -/
lemma shiftFam_btop2_interior_bounds {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {u v : ℕ} (ha_pos : 1 ≤ countGe a u) (hb_pos : 1 ≤ countGe b v) :
    (v = 2 → countGe b 2 ≤ countGe b_top 2 ∨
      countGe a u + countGe b 2 - 1 ≤ countGe a_top u + countGe b_top 2 - 1) ∧
    (3 ≤ v → countGe a u + countGe b v - 1 ≤ countGe a_top u - 1) := by
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  rcases mem_shiftFam_iff.mp htop with ⟨_, x₀, hx₀S, c₀, hc₀, ha_top_eq, hb_top_eq⟩
  have hc₀' : c₀ = 0 := Nat.le_zero.mp hc₀; subst hc₀'
  simp only [Nat.sub_zero] at ha_top_eq hb_top_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_top_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_top_eq
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x, hxS, c, hc0, ha_eq, hb_eq⟩
  have hc' : c = 0 := Nat.le_zero.mp hc0; subst hc'
  simp only [Nat.sub_zero] at ha_eq hb_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
  have hx₀d : x₀ ≤ d := hS x₀ hx₀S
  have hxd : x ≤ d := hS x hxS
  have hcg_a : countGe a u = countGe n u - x := by
    rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x u
  have hcg_atop : countGe a_top u = countGe n u - x₀ := by
    rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
  have hcg_b : countGe b v = countGe m v - (d - x) := by
    rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hcg_btop2 : countGe b_top 2 = countGe m 2 - (d - x₀) := by
    rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
  have hcg_btop3 : ∀ v' : ℕ, 3 ≤ v' → countGe b_top v' = 0 := fun v' hv' => by
    by_contra hne
    have hpos : 0 < countGe b_top v' := Nat.pos_of_ne_zero hne
    have h0 := (getElem_ge_iff_lt_countGe hval_top.2.2.2 (isValidSeq_length_pos hval_top.2) v').mpr hpos
    dsimp only at h0; omega
  constructor
  · intro hv2; subst hv2
    by_cases hle : x ≤ x₀
    · left; omega
    · right; omega
  · intro hv3
    have h0 : countGe b_top v = 0 := hcg_btop3 v hv3
    have hcg_btopv : countGe b_top v = countGe m v - (d - x₀) := by
      rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) v
    omega

/-- **Symmetric Red-Side One-Fits Master Closure**: when `b'` fits in `K_star`
(`2 * b'.length + excessSum b' ≤ K_star.card`) and `a'` does not fit in `K_star`,
reduces directly to `fitBdryL3_master_oneFit_close` via `arrows_swap`. -/
theorem fitBdryL3_master_oneFit_red_close {N D : ℕ} (hD4 : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (K_star : Finset (Fin N)) (hK : K_star ∈ Ks)
    (Ks₁ : Finset (Finset (Fin N))) (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (a b : List ℕ) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (hW_le : W ≤ e_min)
    (he_tot : D * Δ + e_min + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (ht_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hfitB : excessSum (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) +
      2 * (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length ≤ K_star.card)
    (ha_notfit : K_star.card <
      2 * (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length +
      excessSum (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)))
    (hW1 : layerW F 1 + K_star.card / 2 ≤ Δ +
      (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length +
      (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ +
      (countGe (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) h -
        (K_star.card / 2 + 1 - (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)))
    (hU_fb : ∀ h ∈ Finset.Icc 2 D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β) :
    (∑ h ∈ Finset.Icc 1 D, layerW F h) + W ≤ G.edgeSet.ncard := by
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hKs₁_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁_sub
  let w_sw : FitBdryL3 := {
    N := N, D := D, hD := by omega, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
    a := b, b := a, ha := hb, hb := ha, hArr := arrows_swap hArr
  }
  have hW₂_sw : w_sw.W₂ = ∑ K ∈ Ks₁, K.card / 2 := by
    dsimp only [w_sw, FitBdryL3.W₂, FitBdryL3.Ks₂]; rw [hKs₁_eq]
  have ha'_sw : w_sw.a' = b.drop (∑ K ∈ Ks₂, K.card / 2) := rfl
  have hb'_sw : w_sw.b' = a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card) := by
    dsimp only [w_sw, FitBdryL3.b']; rw [hW₂_sw]
  refine fitBdryL3_master_oneFit_close w_sw F Δ W e_min hD4 hW_le he_tot hdegH
    (ha'_sw ▸ ht_pos) (ha'_sw ▸ hfitB) (hb'_sw ▸ ha_notfit) (ha'_sw ▸ hb'_sw ▸ hW1)
    T_fb hT_sub (fun h hh => ha'_sw ▸ hb'_sw ▸ hT_fb h hh) hU_fb

/-- Exact `shiftFam` pair-independence upper bound: for any two members `(a, b), (a₁, b₁)` of
`shiftFam n m d S 0` and any `u, v` with `1 ≤ countGe a₁ u` and `1 ≤ countGe b₁ v`,
`countGe a₁ u + countGe b₁ v - 1 ≤ countGe a u + countGe b v - 1`. -/
lemma shiftFam_uv_le_of_mem {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b a₁ b₁ : List ℕ}
    (hmem : (a, b) ∈ shiftFam n m d S 0) (hmem₁ : (a₁, b₁) ∈ shiftFam n m d S 0)
    {u v : ℕ} (ha₁ : 1 ≤ countGe a₁ u) (hb₁ : 1 ≤ countGe b₁ v) :
    countGe a₁ u + countGe b₁ v - 1 ≤ countGe a u + countGe b v - 1 := by
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x, hxS, c, hc, ha_eq, hb_eq⟩
  have hc0 : c = 0 := Nat.le_zero.mp hc; subst hc0
  simp only [Nat.sub_zero] at ha_eq hb_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
  rcases mem_shiftFam_iff.mp hmem₁ with ⟨_, x₁, hx₁S, c₁, hc₁, ha₁_eq, hb₁_eq⟩
  have hc₁0 : c₁ = 0 := Nat.le_zero.mp hc₁; subst hc₁0
  simp only [Nat.sub_zero] at ha₁_eq hb₁_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha₁_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb₁_eq
  have hxd := hS x hxS; have hx₁d := hS x₁ hx₁S
  have h1 : countGe a u = countGe n u - x := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x u
  have h2 : countGe b v = countGe m v - (d - x) := by rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  have h3 : countGe a₁ u = countGe n u - x₁ := by rw [ha₁_eq]; exact ns_countGe_drop_antitone hn.2.2 x₁ u
  have h4 : countGe b₁ v = countGe m v - (d - x₁) := by rw [hb₁_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₁) v
  omega

/-- **`b_top[0] = 2`, `v = 2` Miracle Bound**: any trapped layer `h ∈ T(Ks, X)` whose witness
has `v = 2` (`u = h - 1 ≥ 2`) automatically satisfies `layerW F h ≤ Δ + W - 1`! -/
lemma btop2_v2_trapped_le_add_W {N D h : ℕ} (hh2 : 2 ≤ h)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (htrap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h < layerW (shiftFam n m d S 0) h)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (ha_pos : 1 ≤ countGe a (h - 1)) (hb_pos : 1 ≤ countGe b 2)
    (ha_le : countGe a (h - 1) ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWh_eq : layerW (shiftFam n m d S 0) h = countGe a (h - 1) + countGe b 2 - 1) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) - 1 := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  have haD_pos : 1 ≤ countGe a_top D := by
    have h0 := (getElem_ge_iff_lt_countGe hval_top.1.2.2 (isValidSeq_length_pos hval_top.1) D).mp
    dsimp only at h0; have := h0 (by omega); omega
  have hb2_pos : 1 ≤ countGe b_top 2 := by
    have h0 := (getElem_ge_iff_lt_countGe hval_top.2.2.2 (isValidSeq_length_pos hval_top.2) 2).mp
    dsimp only at h0; have := h0 (by omega); omega
  have hcb_le_W : countGe b_top 2 ≤ layerW F (D + 1) := by
    have hmem_UV : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := by
      rcases mem_shiftFam_iff.mp htop with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
      have hc₀0 : c₀ = 0 := Nat.le_zero.mp hc₀; subst hc₀0
      simp only [Nat.sub_zero] at ha_eq hb_eq
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
      rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
      have h1 : countGe a_top D = countGe n D - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ D
      have h2 : countGe b_top 2 = countGe m 2 - (d - x₀) := by rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
      have hD1 : 1 ≤ D := by
        have := hval_top.1.2.1 _ (List.getElem_mem (isValidSeq_length_pos hval_top.1))
        dsimp only at this; omega
      have hge := layerW_shiftFam_ge_of_UV (k := 0) hn hm hS hx₀S (h := D + 1) (U := D) (V := 2)
        (by omega) hD1 (by omega) (by omega) (by omega) (by omega)
      change countGe n D + countGe m 2 - d - 1 ≤ layerW F (D + 1) at hge
      have hx₀d := hS x₀ hx₀S
      omega
    omega
  have hbd := (shiftFam_btop2_interior_bounds hn hm hS htop hb2 hmem ha_pos hb_pos).1 rfl
  rcases hbd with hcb_le | hsum_le
  · omega
  · by_cases hca_le : countGe a_top (h - 1) ≤ Δ
    · omega
    · push Not at hca_le
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
        congr 1; exact List.map_congr_left fun K hK => by
          have := oddDegDComp_card_eq (hcomp K hK); omega
      have hDelta_ach : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
        ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
      have hdrop := layerW_drop_of_achievable_k0 hn hm hS htop hnd
        (fun K hK => (hcomp K hK).hodd) hDelta_ach (h := h) (u := h - 1) (v := 2)
        (by omega) (by omega) hca_le (by omega)
      change countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h at hdrop
      omega

/-- 1-skip degree-peel closure on `(Ks, X)` using `degree_peel_sum_skip_one`:
if `Icc 1 M` is untrapped in `F'`, `Icc (M + 1) (s - 1)` is ZO-covered, `Icc (s + 1) (D - 1)`
is covered by arbitrary `tauAB H (αf h) (βf h)` (`αf h + βf h = h - 1`), `layerW F D ≤ Δ`,
and `layerW F s + layerW F (D + 1) ≤ Δ + e_const(Ks)`, then `targetLFam F ≤ G.edgeSet.ncard`. -/
theorem leaf3_skip_one_close {N D M s : ℕ} (hD : 3 ≤ D) (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ D - 1)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (_hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpre : ∀ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d S 0) h ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h)
    (hmid : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) h)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) (D - 1),
      ∃ α β : ℕ, α + β = h - 1 ∧
        layerW (shiftFam n m d S 0) h ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β)
    (hWD_le : layerW (shiftFam n m d S 0) D ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hskip_le : layerW (shiftFam n m d S 0) s + layerW (shiftFam n m d S 0) (D + 1) ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hS' : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd hw
    dsimp only [Δ]; rw [← hw_eq]; omega
  have hH_arr : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    dsimp only at h1; rw [hw_eq] at h1; exact h1
  have hFp_lt : targetLFam F' < targetLFam F :=
    targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcomp hΔ_pos
  let αf : ℕ → ℕ := fun h =>
    if hm1 : h ∈ Finset.Icc (M + 1) (s - 1) then (hmid h hm1).choose
    else if hm2 : h ∈ Finset.Icc (s + 1) (D - 1) then (hhi h hm2).choose
    else 0
  let βf : ℕ → ℕ := fun h =>
    if hm1 : h ∈ Finset.Icc (M + 1) (s - 1) then (hmid h hm1).choose_spec.choose
    else if hm2 : h ∈ Finset.Icc (s + 1) (D - 1) then (hhi h hm2).choose_spec.choose
    else h - 1
  have hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := fun h hh => by
    dsimp only [αf, βf]; rw [dif_pos hh, dif_pos hh]
    exact ⟨(hmid h hh).choose_spec.choose_spec.1, (hmid h hh).choose_spec.choose_spec.2.1⟩
  have hhi_sum : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1 := fun h hh => by
    have h1 : h ∉ Finset.Icc (M + 1) (s - 1) := by
      simp only [Finset.mem_Icc] at hh ⊢; omega
    dsimp only [αf, βf]; rw [dif_neg h1, dif_neg h1]
    by_cases h2 : h ∈ Finset.Icc (s + 1) (D - 1)
    · rw [dif_pos h2, dif_pos h2]; exact (hhi h h2).choose_spec.choose_spec.1
    · rw [dif_neg h2, dif_neg h2]; omega
  have hdp := degree_peel_sum_skip_one hM1 hMs (by omega : s ≤ D) hn hm hS' hH_arr hIH hFp_lt αf βf hzo hhi_sum
  have hmid_le : ∀ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h ≤ Δ + tauAB H (αf h) (βf h) := fun h hh => by
    dsimp only [αf, βf]; rw [dif_pos hh, dif_pos hh]
    exact (hmid h hh).choose_spec.choose_spec.2.2
  have hhi_le : ∀ h ∈ Finset.Icc (s + 1) (D - 1), layerW F h ≤ Δ + tauAB H (αf h) (βf h) := fun h hh => by
    have h1 : h ∉ Finset.Icc (M + 1) (s - 1) := by
      simp only [Finset.mem_Icc] at hh ⊢; omega
    dsimp only [αf, βf]; rw [dif_neg h1, dif_neg h1, dif_pos hh, dif_pos hh]
    exact (hhi h hh).choose_spec.choose_spec.2
  have hhi_all : ∀ h ∈ Finset.Icc (s + 1) D, layerW F h ≤ Δ + tauAB H (αf h) (βf h) := fun h hh => by
    by_cases hD_eq : h = D
    · subst hD_eq; omega
    · exact hhi_le h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
    rw [hell] at h1
    have hIcc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm] at h1
    exact h1
  have hsplit : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (∑ h ∈ Finset.Icc 1 M, layerW F h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h) +
      layerW F s + (∑ h ∈ Finset.Icc (s + 1) D, layerW F h) := by
    have h1 : Finset.Icc 1 D = (Finset.Icc 1 M ∪ Finset.Icc (M + 1) (s - 1)) ∪
        insert s (Finset.Icc (s + 1) D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert] at hx1 hx2; omega),
      Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    omega
  have hsum1 : ∑ h ∈ Finset.Icc 1 M, layerW F h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + layerW F' h) := Finset.sum_le_sum hpre
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hsum2 : ∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h ≤
      (s - 1 - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h
        ≤ ∑ h ∈ Finset.Icc (M + 1) (s - 1), (Δ + tauAB H (αf h) (βf h)) := Finset.sum_le_sum hmid_le
      _ = (s - 1 - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            have : s - 1 + 1 - (M + 1) = s - 1 - M := by omega
            rw [this]
  have hsum3 : ∑ h ∈ Finset.Icc (s + 1) D, layerW F h ≤
      (D - s) * Δ + ∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (s + 1) D, layerW F h
        ≤ ∑ h ∈ Finset.Icc (s + 1) D, (Δ + tauAB H (αf h) (βf h)) := Finset.sum_le_sum hhi_all
      _ = (D - s) * Δ + ∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            have : D + 1 - (s + 1) = D - s := Nat.succ_sub_succ D s
            rw [this]
  have hD_Δ : M * Δ + (s - 1 - M) * Δ + Δ + (D - s) * Δ = D * Δ := by
    have hcoeff : M + (s - 1 - M) + 1 + (D - s) = D := by omega
    calc M * Δ + (s - 1 - M) * Δ + Δ + (D - s) * Δ
        = (M + (s - 1 - M) + 1 + (D - s)) * Δ := by ring
      _ = D * Δ := by rw [hcoeff]
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    dsimp only [Δ]; rw [Nat.mul_add]; omega
  rw [htL]
  change (∑ h ∈ Finset.Icc 1 M, layerW F' h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard at hdp
  linarith only [hsplit, hsum1, hsum2, hsum3, hD_Δ, hskip_le, hdp, he_tot]

end Erdos561
