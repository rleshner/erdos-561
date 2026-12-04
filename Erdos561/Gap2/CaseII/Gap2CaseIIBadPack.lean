module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore
public import Erdos561.Gap2.CaseII.Gap2CaseIIMultiSmart
public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4Arith

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Untrapped `h ∈ Bad` Pack Obstruction -/

/-- The deficits from allocating each component to one color add up. They pay for the
degree-two deficit of any component other than the chosen one. -/
theorem component_partition_gain (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)}
    (star : K_star ∈ ctx.Ks) {P : Finset (Finset (Fin ctx.N))}
    (sub : P ⊆ ctx.Ks.toFinset.erase K_star) {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    let R := ctx.Ks.toFinset.erase K_star \ P
    let mass (S : Finset (Finset (Fin ctx.N))) := ∑ K ∈ S, K.card / 2
    let quota (S : Finset (Finset (Fin ctx.N))) (d : ℕ) :=
      ∑ K ∈ S, (K.card + bdryDef ctx.G ctx.D K) / (d + 1)
    let G := (mass P - quota P u) + (mass R - quota R v)
    quota P u ≤ mass P ∧ quota R v ≤ mass R ∧
      (∀ K ∈ ctx.Ks, K ≠ K_star →
        K.card / 2 - gap2Q (K.card / 2) (bdryDef ctx.G ctx.D K) 2 ≤ G) ∧
      (2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1) := by
  intro R mass quota G
  have bound {K : Finset (Fin ctx.N)} (mem : K ∈ ctx.Ks) {d : ℕ} (hd : 2 ≤ d) :
      (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    have size := ctx.hK_bounds mem
    have le := Nat.div_le_div_left (a := K.card + bdryDef ctx.G ctx.D K) (by omega : 3 ≤ d+1) (by decide)
    have odd := ctx.hodd K mem
    omega
  have subsetR : R ⊆ ctx.Ks.toFinset.erase K_star := Finset.sdiff_subset
  have member {S : Finset (Finset (Fin ctx.N))} (hs : S ⊆ ctx.Ks.toFinset.erase K_star)
      {K : Finset (Fin ctx.N)} (mem : K ∈ S) : K ∈ ctx.Ks :=
    List.mem_toFinset.mp (Finset.mem_of_mem_erase (hs mem))
  have entry {S : Finset (Finset (Fin ctx.N))} (hs : S ⊆ ctx.Ks.toFinset.erase K_star)
      {d : ℕ} (hd : 2 ≤ d) {K : Finset (Fin ctx.N)} (mem : K ∈ S) :
      K.card / 2 - gap2Q (K.card / 2) (bdryDef ctx.G ctx.D K) 2 ≤ mass S - quota S d := by
    have rest := Finset.sum_le_sum (s := S.erase K) (fun L h => bound (member hs (Finset.mem_of_mem_erase h)) hd)
    have left := Finset.sum_erase_add S (fun L => L.card / 2) mem
    have right := Finset.sum_erase_add S (fun L => (L.card + bdryDef ctx.G ctx.D L) / (d + 1)) mem
    have atTwo : (K.card + bdryDef ctx.G ctx.D K) / (d+1) ≤ gap2Q (K.card/2) (bdryDef ctx.G ctx.D K) 2 := by
      unfold gap2Q
      rw [← ctx.hodd K (member hs mem)]
      exact Nat.div_le_div_left (by omega) (by decide)
    dsimp only [mass, quota]
    omega
  have each (K : Finset (Fin ctx.N)) (mem : K ∈ ctx.Ks) (ne : K ≠ K_star) :
      K.card / 2 - gap2Q (K.card/2) (bdryDef ctx.G ctx.D K) 2 ≤ G := by
    by_cases left : K ∈ P
    · exact (entry sub hu left).trans (Nat.le_add_right ..)
    · have right : K ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr mem⟩,left⟩
      exact (entry subsetR hv right).trans (Nat.le_add_left ..)
  refine ⟨Finset.sum_le_sum fun _ h => bound (member sub h) hu,
    Finset.sum_le_sum fun _ h => bound (member subsetR h) hv, each, ?_⟩
  intro two
  have positive : 0 < (ctx.Ks.toFinset.erase K_star).card := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr star), List.toFinset_card_of_nodup ctx.hnd]
    omega
  obtain ⟨L,mem⟩ := Finset.card_pos.mp positive
  obtain ⟨ne,inside⟩ := Finset.mem_erase.mp mem
  have lm := List.mem_toFinset.mp inside
  have saved := each L lm ne
  have cost := (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds star).1 (ctx.hK_bounds lm).2.2.2 (ctx.hK_bounds lm).1).2
  unfold gap2Q at saved
  omega

/-- Every untrapped bad layer has an interior split. When another component is present,
its packing surplus also bounds the boundary deficit of the chosen component. -/
private theorem untrapped_bad_component_gain (ctx : CaseIICtx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ∃ u v G : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u + v = h + 1 ∧ ¬ (Even (u - 1) ∧ Even (v - 1)) ∧
      (2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1) ∧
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
    set G := ((∑ K ∈ Ks₁, K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have gains := component_partition_gain ctx hK hKs₁_sub hu2 hv2
    have hQ₁_bound : Q₁ ≤ ∑ K ∈ Ks₁, K.card / 2 := gains.1
    have hQ₂_bound : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := gains.2.1
    have hbG : 2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 := gains.2.2.2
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
    set G := ((∑ K ∈ Ks₁', K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have gains := component_partition_gain ctx hK hKs₁_sub hu2 hv2
    have hQ₁_bound : Q₁ ≤ ∑ K ∈ Ks₁', K.card / 2 := gains.1
    have hQ₂_bound : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := gains.2.1
    have hbG : 2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 := gains.2.2.2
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
  obtain ⟨u, v, G, hu, hv, huv, parity, budget, width⟩ :=
    untrapped_bad_component_gain ctx hh hnotT hnotZO hK
  exact ⟨u, v, G, hu, hv, huv, parity, budget hKs2, width⟩

/-- Every untrapped layer `h ∈ Icc 2 D \ T` that is NOT `IsZOCovered` has an interior pair
`(u, v)` (`2 ≤ u, 2 ≤ v, u + v = h + 1, ¬ (Even (u - 1) ∧ Even (v - 1))`) with full `w_K - gap2Q`
surplus for ANY `K* ∈ ctx.Ks`! -/
theorem untrapped_bad_pack_obstruction (ctx : CaseIICtx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u + v = h + 1 ∧ ¬ (Even (u - 1) ∧ Even (v - 1)) ∧
      ((layerW ctx.F h - ctx.Δ) + (K_star.card / 2 - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u) ≤
          tauAB ctx.H (u - 1) (v - 1) ∨
       (layerW ctx.F h - ctx.Δ) + (K_star.card / 2 - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v) ≤
          tauAB ctx.H (u - 1) (v - 1)) := by
  obtain ⟨u, v, G, hu, hv, huv, parity, _, width⟩ :=
    untrapped_bad_component_gain ctx hh hnotT hnotZO hK
  refine ⟨u, v, hu, hv, huv, parity, ?_⟩
  rcases width with red | blue
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private lemma list_headD_eq_getElem0 (l : List ℕ) (hl : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at hl
  | cons _ _ => rfl

lemma F_red_dominates_UV (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    {y₀ U₀ V₀ : ℕ} (hy₀ : y₀ ∈ ctx.S_rest K_star)
    (hred_pos : y₀ < exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U₀)
    (hblue_pos : ctx.d + ctx.Δ_rest K_star - y₀ < countGe ctx.m V₀)
    {h U V : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U + V = h + ctx.k + 1)
    (hU_le : U ≤ U₀) (hV_le : V ≤ V₀) :
    countGe ctx.n U + countGe ctx.m V +
      (K_star.card / 2 - if U ≤ ctx.k then K_star.card / 2 else
        min (K_star.card / 2) (gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) (U - ctx.k))) ≤
      ctx.d + ctx.Δ + 1 + layerW (ctx.F_red K_star) h := by
  have hU_pos : y₀ < exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U :=
    lt_of_lt_of_le hred_pos (exactRemQKCount_antitone ctx.n _ _ _ hU_le)
  have hV_pos : ctx.d + ctx.Δ_rest K_star - y₀ < countGe ctx.m V :=
    lt_of_lt_of_le hblue_pos (countGe_antitone_val ctx.m hV_le)
  have hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1 :=
    lt_of_le_of_lt (Nat.zero_le y₀) (lt_of_lt_of_le hU_pos (exactRemQKCount_antitone ctx.n _ _ _ hU1))
  have hge := layerW_shiftFam_ge_of_UV (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm (ctx.hS_rest K_star)
    hy₀ hh hU1 hV1 hUV (by rw [countGe_exactRemQK _ _ _ _ hU1]; exact hU_pos) hV_pos
  rw [countGe_exactRemQK _ _ _ _ hU1] at hge
  have hsub : countGe ctx.n U - (if U ≤ ctx.k then K_star.card / 2 else
        min (K_star.card / 2) (gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) (U - ctx.k))) ≤
      exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U := by
    by_cases hUhd : U ≤ ctx.n.headD 0
    · exact exactRemQKCount_ge_sub ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k le_rfl hUhd
    · have h0 : countGe ctx.n U = 0 := by
        rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hi0 : ctx.n[i] ≤ ctx.n[0]'(isValidSeq_length_pos ctx.hn) :=
          isValidSeq_antitone ctx.hn
            (show (⟨0, isValidSeq_length_pos ctx.hn⟩ : Fin ctx.n.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hhd := list_headD_eq_getElem0 ctx.n (isValidSeq_length_pos ctx.hn)
        omega
      omega
  have hΔ := ctx.Δ_eq_Δ_rest_add hK
  have hy_le := ctx.hS_rest K_star y₀ hy₀
  change _ ≤ layerW (ctx.F_red K_star) h at hge
  split_ifs at hsub ⊢ <;> omega

end Erdos561
