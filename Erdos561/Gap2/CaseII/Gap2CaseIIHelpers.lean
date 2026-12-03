module

public import Erdos561.Gap3.Core.Gap3CaseII
public import Erdos561.Gap2.CaseII.Gap2CaseIISymm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Lightweight component certificate for `CaseIICtx` (requires only `OddDegDComp` + `α * b_K < D`,
without `LovaszComp`'s local coloring fields, so both Gap 2 and Gap 3 components inhabit it). -/
structure SmallBdryComp {N : ℕ} (G : SimpleGraph (Fin N)) (D α : ℕ) (K : Finset (Fin N)) : Prop
    extends OddDegDComp G D K where
  hab_lt : α * bdryDef G D K < D

lemma LovaszComp.toSmallBdryComp {N D α β : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (h : LovaszComp G D α β K) : SmallBdryComp G D α K :=
  { hconn := h.hconn, hodd := h.hodd, hge := h.hge, hge_odd := h.hge_odd
    hdeg_G := h.hdeg_G, hb_le := h.hb_le, hb_par := h.hb_par, hab_lt := h.hab_lt }

lemma smallBdryComp_bounds {N D α : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : SmallBdryComp G D α K) :
    3 * bdryDef G D K < D ∧
    max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 ∧
    2 ≤ (D - bdryDef G D K) / 2 ∧
    3 ≤ (K.card - 1) / 2 := by
  have hb_lt : 3 * bdryDef G D K < D := lt_of_le_of_lt (Nat.mul_le_mul_right _ hα) hK.hab_lt
  have hpar := hK.hb_par
  have hmax : max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 := by
    by_cases hb0 : bdryDef G D K = 0
    · rw [hb0, Nat.sub_zero, max_eq_left (Nat.zero_le 1)]; omega
    · rw [max_eq_right (by omega : 1 ≤ bdryDef G D K)]; omega
  have he2 : 2 ≤ (D - bdryDef G D K) / 2 := by omega
  have hw3 : 3 ≤ (K.card - 1) / 2 := by
    have hcard := oddDegDComp_card_eq hK.toOddDegDComp
    have hge := hK.hge
    by_cases hodd : Odd D
    · have := hK.hge_odd hodd; omega
    · omega
  exact ⟨hb_lt, hmax, he2, hw3⟩

lemma smallBdryComp_Ks_sum_bounds {N D α : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K) :
    (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    2 * Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    3 * Ks.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := smallBdryComp_bounds hD hα (hcomp K (List.mem_cons_self ..))
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- For any `K ∈ Ks` with `SmallBdryComp G D α K`,
`∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K`. -/
lemma sum_degree_delIntEdgesList_le_bdryDef {N D α : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hcomp : SmallBdryComp G D α K) :
    ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := by
  unfold bdryDef
  refine Finset.sum_le_sum (fun v hv => ?_)
  have hle1 : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree,
        ← (delIntEdges G K).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw
    rw [mem_neighborFinset, delIntEdges_adj]
    exact ⟨hw.1, hw.2 K hK⟩
  have hsp := delIntEdges_degree_inside G K v hv
  have hdegD := hcomp.hdeg_G v hv
  omega

/-- Generic `sum_layerW_le_targetLFam` helper for any `1 ≤ D`. -/
lemma sum_layerW_Icc_le_targetLFam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (D : ℕ) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ targetLFam F := by
  rw [targetLFam_eq_sum_layerW hF]
  set A := (Finset.Icc 1 D).filter (fun h => h ≤ ellFam F 2)
  have hEq : ∑ h ∈ Finset.Icc 1 D, layerW F h = ∑ h ∈ A, layerW F h := by
    rw [Finset.sum_subset (Finset.filter_subset ..)]
    intro h hh hnot
    have hgt : ellFam F 2 < h := by
      by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hh, hle⟩)
    exact layerW_eq_zero_of_ellFam_lt hF hgt
  rw [hEq]
  exact Finset.sum_le_sum_of_subset (fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩)

/-- Close via `L(F') ≤ e(H)`. -/
lemma close_by_LFp {N D L_bound Δ E_const need : ℕ} {G H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d d' k : ℕ}
    {S S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hF'_lt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (he_tot : D * Δ + E_const + H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * Δ + E_const + ∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d' S' k) h) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  have h1 := sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d' S' k) D
  have h2 := hIH le_rfl hn hm hS' hH hF'_lt
  omega

/-- Close via `degree_peel_sum_tauAB` at any `1 ≤ M` with `M + 1 ≤ D`. -/
lemma close_by_dpAB {N D M L_bound Δ E_const need : ℕ}
    (hM1 : 1 ≤ M) (hMD : M + 1 ≤ D)
    {G H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d d' k : ℕ}
    {S S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hF'_lt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (he_tot : D * Δ + E_const + H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) D, αf h + βf h = h - 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * Δ + E_const + (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
        ∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  have hdp := degree_peel_sum_tauAB hn hm hS' hH hIH hF'_lt hM1 hMD αf βf hsum
  omega

/-- Close via `degree_peel_sum_zeroOffset` at any `1 ≤ M ≤ D`. -/
lemma close_by_dpZ {N D M L_bound Δ E_const need : ℕ}
    (hM1 : 1 ≤ M) (hMD : M ≤ D)
    {G H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d d' k : ℕ}
    {S S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hF'_lt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (he_tot : D * Δ + E_const + H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * Δ + E_const + (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
        ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  have hdp := degree_peel_sum_zeroOffset hM1 hMD hn hm hS' hH hIH hF'_lt αf βf hspec
  omega

/-- Close via `F_blue_k(K*)` (`arrowsFam_exactRemQK_shiftFam_blue`). -/
lemma close_by_remBlue {N D L_bound α need : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k L_bound)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N))
    (he_tot : D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW (shiftFam n m d S k) h) →
      ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_sub → targetLFam F_sub < L_bound)
    (hmt_pos : 1 ≤ exactRemQKCount m (K_star.card / 2) (bdryDef G D K_star) k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ∑ h ∈ Finset.Icc 1 D, layerW
        (shiftFam n (exactRemQK m (K_star.card / 2) (bdryDef G D K_star) k)
          (d + (((Ks.erase K_star).map (fun K => K.card / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_star) X)) k) h) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  let Ks_rest := Ks.erase K_star
  let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
  let S_rest := finsetAdd S (achievableSet Ks_rest X)
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let mt := exactRemQK m (K_star.card / 2) (bdryDef G D K_star) k
  have hodd : K_star.card = 2 * (K_star.card / 2) + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK).toOddDegDComp; omega
  have hbstar := sum_degree_delIntEdgesList_le_bdryDef hK (hcomp K_star hK)
  have hArr : ArrowsFam H (shiftFam n mt (d + Δ_rest) S_rest k) :=
    arrowsFam_exactRemQK_shiftFam_blue hn hm hS hG Ks hnd hK X hodd hbstar
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQK m _ _ k hmt_pos
  have hS_rest : ∀ z ∈ S_rest, z ≤ d + Δ_rest := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta (hnd.erase K_star) hw; dsimp only [Δ_rest, Ks_rest]; omega
  have hS_rest_ex : ∀ z ∈ S_rest, ∃ x ∈ S, x ≤ z ∧ z - x ≤ Δ_rest := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := achievableSet_le_delta (hnd.erase K_star) hw
    exact ⟨x, hx, by omega, by dsimp only [Δ_rest, Ks_rest]; omega⟩
  have hle_W : ∀ h, 1 ≤ h → layerW (shiftFam n mt (d + Δ_rest) S_rest k) h ≤
      layerW (shiftFam n m d S k) h := fun h hh =>
    layerW_exactRemQK_blue_le hn hm hS hS_rest_ex hmt_pos hh
  have hlt := hFsub_lt _ (isValidFam_shiftFam hn hmt_val (d + Δ_rest) S_rest k) hle_W hArr
  have h1 := sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hmt_val (d + Δ_rest) S_rest k) D
  have h2 := hIH le_rfl hn hmt_val hS_rest hArr hlt
  dsimp only [H, mt, Δ_rest, S_rest, Ks_rest] at h1 h2
  omega

/-- Close via `F_red_k(K*)` (`arrowsFam_exactRemQK_shiftFam_red`). -/
lemma close_by_remRed {N D L_bound α need : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k L_bound)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N))
    (he_tot : D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW (shiftFam n m d S k) h) →
      ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_sub → targetLFam F_sub < L_bound)
    (hnt_pos : 1 ≤ exactRemQKCount n (K_star.card / 2) (bdryDef G D K_star) k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ∑ h ∈ Finset.Icc 1 D, layerW
        (shiftFam (exactRemQK n (K_star.card / 2) (bdryDef G D K_star) k) m
          (d + (((Ks.erase K_star).map (fun K => K.card / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_star) X)) k) h) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  let Ks_rest := Ks.erase K_star
  let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
  let S_rest := finsetAdd S (achievableSet Ks_rest X)
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let nt := exactRemQK n (K_star.card / 2) (bdryDef G D K_star) k
  have hodd : K_star.card = 2 * (K_star.card / 2) + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK).toOddDegDComp; omega
  have hbstar := sum_degree_delIntEdgesList_le_bdryDef hK (hcomp K_star hK)
  have hArr : ArrowsFam H (shiftFam nt m (d + Δ_rest) S_rest k) :=
    arrowsFam_exactRemQK_shiftFam_red hn hm hS hG Ks hnd hK X hodd hbstar
  have hnt_val : IsValidSeq nt := isValidSeq_exactRemQK n _ _ k hnt_pos
  have hS_rest : ∀ z ∈ S_rest, z ≤ d + Δ_rest := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta (hnd.erase K_star) hw; dsimp only [Δ_rest, Ks_rest]; omega
  have hle_W : ∀ h, 1 ≤ h → layerW (shiftFam nt m (d + Δ_rest) S_rest k) h ≤
      layerW (shiftFam n m d S k) h := by
    intro h hh
    have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
    have hS_rest_ex : ∀ z ∈ S_rest.image (fun y => d + Δ_rest - y),
        ∃ x ∈ S.image (fun y => d - y), x ≤ z ∧ z - x ≤ Δ_rest := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨_, hmem, rfl⟩
      rcases mem_finsetAdd_iff.mp hmem with ⟨x, hx, w, hw, rfl⟩
      have := hS x hx; have := achievableSet_le_delta (hnd.erase K_star) hw
      exact ⟨d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by dsimp only [Δ_rest, Ks_rest]; omega, by dsimp only [Δ_rest, Ks_rest]; omega⟩
    have h1 := layerW_exactRemQK_blue_le hm hn hS_sw hS_rest_ex hnt_pos hh
    rw [shiftFam_swap hS_rest, layerW_image_swap] at h1
    rw [shiftFam_swap hS, layerW_image_swap] at h1
    exact h1
  have hlt := hFsub_lt _ (isValidFam_shiftFam hnt_val hm (d + Δ_rest) S_rest k) hle_W hArr
  have h1 := sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hnt_val hm (d + Δ_rest) S_rest k) D
  have h2 := hIH le_rfl hnt_val hm hS_rest hArr hlt
  dsimp only [H, nt, Δ_rest, S_rest, Ks_rest] at h1 h2
  omega

/-- Any untrapped layer `h ∈ Icc 2 D \ T` satisfies `∃ α β, α + β = h - 1 ∧ layerW F h ≤ Δ + tauAB H α β`. -/
lemma untrapped_layer_tauAB_ge {N D Δ : ℕ} {H : SimpleGraph (Fin N)}
    {F F' : Finset (List ℕ × List ℕ)} (hF' : IsValidFam F') (hH : ArrowsFam H F')
    {h : ℕ} (hh : h ∈ Finset.Icc 2 D) (hnotT : h ∉ trappedLayers D Δ F F') :
    ∃ α β : ℕ, α + β = h - 1 ∧ layerW F h ≤ Δ + tauAB H α β := by
  have hle : layerW F h ≤ Δ + layerW F' h := by
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨hh, hgt⟩)
  by_cases h0 : layerW F' h = 0
  · exact ⟨h - 1, 0, by omega, by omega⟩
  · obtain ⟨α, β, hsum, htau⟩ :=
      layerW_le_tauAB_of_arrowsFam hF' hH (Finset.mem_Icc.mp hh).1 (by omega)
    exact ⟨α, β, hsum, by omega⟩

end Erdos561
