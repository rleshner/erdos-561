module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub2BridgeCore
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Common
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelComps
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitNoD
public import Erdos561.Gap2.CaseII.Gap2CaseIIMultiSmart
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Layer
public import Erdos561.Gap3.Core.Gap3DominatingEndpoint

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma d4_sum_Icc_1_4 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 4, f h = f 1 + f 2 + f 3 + f 4 := by
  have h1 : Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 ({4} : Finset ℕ))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private lemma d4_sum_Icc_1_3 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 3, f h = f 1 + f 2 + f 3 := by
  have h1 : Finset.Icc 1 3 = insert 1 (insert 2 ({3} : Finset ℕ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private lemma d4_sum_Icc_1_2 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 2, f h = f 1 + f 2 := by
  have h1 : Finset.Icc 1 2 = insert 1 ({2} : Finset ℕ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma d4_sum_Icc_3_4 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 3 4, f h = f 3 + f 4 := by
  have h1 : Finset.Icc 3 4 = insert 3 ({4} : Finset ℕ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma d4_countGe2_le_excessSum (a : List ℕ) :
    countGe a 2 ≤ excessSum a := by
  unfold excessSum
  rw [countGe_eq_card_fin]
  set S := Finset.univ.filter (fun i : Fin a.length => 2 ≤ a[i])
  calc S.card = ∑ _i ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ S, (a[i] - 1) := Finset.sum_le_sum (fun i hi => by
        have := (Finset.mem_filter.mp hi).2; omega)
    _ ≤ ∑ i : Fin a.length, (a[i] - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)

private lemma d4_le_headD_of_countGe_pos {l : List ℕ} (hl : IsValidSeq l) {u : ℕ}
    (hpos : 1 ≤ countGe l u) : u ≤ l.headD 0 := by
  by_contra hgt; push Not at hgt
  have h0 : countGe l u = 0 := by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hi0 : l[i] ≤ l[0]'(isValidSeq_length_pos hl) :=
      isValidSeq_antitone hl
        (show (⟨0, isValidSeq_length_pos hl⟩ : Fin l.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhd : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons _ _ => rfl
    omega
  omega

/-- The top blue endpoint at degree four is below the singleton shift budget. -/
lemma singleton_d4_blue_endpoint_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 4)
    {K X : Finset (Fin N)} (hK : OddDegDComp G 4 K)
    (hH : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K) X).degree v ≤ 3)
    {a b : List ℕ} (ha : IsValidSeq a) (hab : Arrows G (starForestL a) (starForestL b))
    (hb : 1 ≤ countGe b 4) : a.length + countGe b 4 - 1 < K.card / 2 + X.card := by
  have hc : ∀ J ∈ [K], OddDegDComp G 4 J := fun J hJ => (List.mem_singleton.mp hJ) ▸ hK
  have h := gap3_top_star_endpoint (by decide : 4 ≤ 4) hdeg (List.nodup_singleton K) hc
    (X := X) hH ha hab hb
  simp only [List.length_singleton, one_mul, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at h
  omega

private lemma sub2_d4_no_u1_v4 (ctx : Sub2Ctx) (hD4 : ctx.D = 4)
    {x : ℕ}
    (hmem_x : (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (hcb4_pos : 1 ≤ countGe (ctx.m.drop (ctx.d - x)) 4)
    (hge : ctx.Δ + 1 ≤ (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d - x)) 4 - 1) :
    False := by
  have h := singleton_d4_blue_endpoint_bound (hD4 ▸ ctx.hdeg) (hD4 ▸ ctx.hK)
    (X := ctx.X) (fun v => by simpa only [hD4] using ctx.hHdeg v)
    ((isValidFam_shiftFam ctx.hn ctx.hm ctx.d ctx.S 0) _ hmem_x).1 (ctx.hG _ hmem_x) hcb4_pos
  change (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d-x)) 4 - 1 < ctx.Δ at h
  omega

set_option maxHeartbeats 400000 in
/-- Case 4C-Blue (`r + q3 < b3`) of `sub2_close_D4`: closes at single shift `z_4 = x₄ ∈ S_rest`
via `close_by_remBlue`. -/
private lemma sub2_d4_close_4C_blue (ctx : Sub2Ctx)
    (hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0)
    (hcomp_small : ∀ K ∈ ([ctx.K_star] : List (Finset (Fin ctx.N))), SmallBdryComp ctx.G 4 1 K)
    (F : Finset (List ℕ × List ℕ)) (hF_def : F = shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (hIH_le : IH_shift_le 0 (targetLFam F))
    (he_tot_list : 4 * ((([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => K.card / 2)).sum + ctx.X.card) +
      (([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => (4 - bdryDef ctx.G 4 K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList ctx.G [ctx.K_star]) ctx.X).edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) →
      ArrowsFam ctx.H F_sub → targetLFam F_sub < targetLFam F)
    (S_rest : Finset ℕ)
    (hS_rest_def : S_rest = finsetAdd ctx.S (achievableSet ([] : List (Finset (Fin ctx.N))) ctx.X))
    (hS_rest_le : ∀ z ∈ S_rest, z ≤ ctx.d + ctx.r)
    (q2 q3 : ℕ) (hq2_def : q2 = gap2Q ctx.w 0 2) (hq3_def : q3 = gap2Q ctx.w 0 3)
    (_hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1) (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (hW1_eq : layerW F 1 = ctx.a_top.length + ctx.b_top.length - 1)
    (hW2_eq : layerW F 2 = max (countGe ctx.a_top 2 + ctx.b_top.length - 1) ctx.a_top.length)
    (hW3_2w : layerW F 3 ≤ 2 * ctx.w - 1)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {x₄ : ℕ} (hx₄S : x₄ ∈ ctx.S) (hx4_le : x₄ ≤ ctx.d)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (x2 b3 : ℕ) (hb3_def : b3 = countGe b_4 3)
    (hca₄_pos : 1 ≤ x2) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1)
    (hant1 : countGe b_4 2 = (x₄ - ctx.x₀) + 1)
    (hant3 : a_4.length + (x₄ - ctx.x₀) = ctx.a_top.length)
    (hant4 : b_4.length = ctx.b_top.length + (x₄ - ctx.x₀))
    (hx2_n : x2 + x₄ = countGe ctx.n 2)
    (hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2)
    (hb3_gt : ctx.r + q3 < b3) :
    (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  obtain ⟨mt, hmt_def⟩ : ∃ mt, mt = exactRemQK ctx.m ctx.w 0 0 := ⟨_, rfl⟩
  obtain ⟨F_blue, hFblue_def⟩ : ∃ F_blue, F_blue = shiftFam ctx.n mt (ctx.d + ctx.r) S_rest 0 := ⟨_, rfl⟩
  have hz4_mem : x₄ ∈ S_rest := by
    rw [hS_rest_def]
    refine (mem_finsetAdd_iff ..).mpr ⟨x₄, hx₄S, 0, ?_, add_zero x₄⟩
    rw [mem_achievableSet_iff]
    exact ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hb3_m : b3 + (ctx.d - x₄) = countGe ctx.m 3 := by
    have h1 : b3 = countGe ctx.m 3 - (ctx.d - x₄) := by
      rw [hb3_def, hb4_def]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₄) 3
    omega
  have hmt3_ge : (ctx.d + ctx.r - x₄) + (b3 - ctx.r - q3) ≤ exactRemQKCount ctx.m ctx.w 0 0 3 := by
    have hhd : 3 ≤ ctx.m.headD 0 := d4_le_headD_of_countGe_pos ctx.hm (by omega : 1 ≤ countGe ctx.m 3)
    have hs := exactRemQKCount_ge_sub ctx.m ctx.w 0 0 (v := 3) (j := 3) le_rfl hhd
    simp only [Nat.not_le.mpr (by decide : 0 < 3), ↓reduceIte, Nat.sub_zero] at hs
    rw [← hq3_def, Nat.min_eq_right (by omega : q3 ≤ ctx.w)] at hs
    omega
  have hmt2_ge3 : exactRemQKCount ctx.m ctx.w 0 0 3 ≤ exactRemQKCount ctx.m ctx.w 0 0 2 :=
    exactRemQKCount_antitone ctx.m ctx.w 0 0 (by decide : 2 ≤ 3)
  have hmt1_ge3 : exactRemQKCount ctx.m ctx.w 0 0 3 ≤ exactRemQKCount ctx.m ctx.w 0 0 1 :=
    exactRemQKCount_antitone ctx.m ctx.w 0 0 (by decide : 1 ≤ 3)
  have hmt_pos : 1 ≤ exactRemQKCount ctx.m ctx.w 0 0 1 := by omega
  have hmt_val : IsValidSeq mt := hmt_def ▸ isValidSeq_exactRemQK ctx.m ctx.w 0 0 hmt_pos
  have hcg_m1 : countGe mt 1 = exactRemQKCount ctx.m ctx.w 0 0 1 := by
    rw [hmt_def]; exact countGe_exactRemQK ctx.m ctx.w 0 0 le_rfl
  have hcg_m2 : countGe mt 2 = exactRemQKCount ctx.m ctx.w 0 0 2 := by
    rw [hmt_def]; exact countGe_exactRemQK ctx.m ctx.w 0 0 (by decide)
  have hcg_m3 : countGe mt 3 = exactRemQKCount ctx.m ctx.w 0 0 3 := by
    rw [hmt_def]; exact countGe_exactRemQK ctx.m ctx.w 0 0 (by decide)
  have ha4_pos := isValidSeq_length_pos ha4_val
  have ha4_len_n : a_4.length + x₄ = countGe ctx.n 1 := by
    have h1 : a_4.length = ctx.n.length - x₄ := by rw [ha4_def, List.length_drop]
    have h2 : countGe ctx.n 1 = ctx.n.length := ns_countGe_one_eq_length ctx.hn
    omega
  have hb4_pos := isValidSeq_length_pos hb4_val
  have hb4_len_m : b_4.length + (ctx.d - x₄) = countGe ctx.m 1 := by
    have h1 : b_4.length = ctx.m.length - (ctx.d - x₄) := by rw [hb4_def, List.length_drop]
    have h2 : countGe ctx.m 1 = ctx.m.length := ns_countGe_one_eq_length ctx.hm
    omega
  have hcb4_2_m : countGe b_4 2 + (ctx.d - x₄) = countGe ctx.m 2 := by
    have h1 : countGe b_4 2 = countGe ctx.m 2 - (ctx.d - x₄) := by
      rw [hb4_def]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₄) 2
    omega
  have hFb_W1 : layerW F 1 ≤ ctx.Δ + layerW F_blue 1 := by
    by_cases hb4_big : ctx.Δ + 1 ≤ b_4.length
    · have hd := exactRemQKCount_ge_drop ctx.m ctx.hm ctx.w 0 0 (v := 1)
      rw [ns_countGe_drop_antitone ctx.hm.2.2 ctx.w 1] at hd
      have hm1_lb : (ctx.d + ctx.r - x₄) + (b_4.length - ctx.Δ) ≤ exactRemQKCount ctx.m ctx.w 0 0 1 := by omega
      have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
        le_rfl le_rfl le_rfl rfl (by omega) (by rw [hcg_m1]; omega)
      rw [← hFblue_def, hcg_m1] at hge; omega
    · have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
        le_rfl le_rfl le_rfl rfl (by omega) (by rw [hcg_m1]; omega)
      rw [← hFblue_def, hcg_m1] at hge; omega
  have hFb_W2 : layerW F 2 ≤ ctx.Δ + layerW F_blue 2 := by
    have hx4_lt_n2 : x₄ < countGe ctx.n 2 := by omega
    have hpart1 : countGe ctx.a_top 2 + ctx.b_top.length - 1 ≤ ctx.Δ + layerW F_blue 2 := by
      by_cases hb4_big : ctx.Δ + 1 ≤ b_4.length
      · have hd := exactRemQKCount_ge_drop ctx.m ctx.hm ctx.w 0 0 (v := 1)
        rw [ns_countGe_drop_antitone ctx.hm.2.2 ctx.w 1] at hd
        have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl rfl hx4_lt_n2 (by rw [hcg_m1]; omega)
        rw [← hFblue_def, hcg_m1] at hge; omega
      · have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl rfl hx4_lt_n2 (by rw [hcg_m1]; omega)
        rw [← hFblue_def, hcg_m1] at hge; omega
    have hpart2 : ctx.a_top.length ≤ ctx.Δ + layerW F_blue 2 := by
      have hx4_lt_n1 : x₄ < countGe ctx.n 1 := by omega
      by_cases hcb2_big : ctx.r + q2 + 1 ≤ countGe b_4 2
      · have hhd2 : 2 ≤ ctx.m.headD 0 := d4_le_headD_of_countGe_pos ctx.hm (by omega : 1 ≤ countGe ctx.m 2)
        have hs2 := exactRemQKCount_ge_sub ctx.m ctx.w 0 0 (v := 2) (j := 2) le_rfl hhd2
        simp only [Nat.not_le.mpr (by decide : 0 < 2), ↓reduceIte, Nat.sub_zero] at hs2
        rw [← hq2_def, Nat.min_eq_right (by omega : q2 ≤ ctx.w)] at hs2
        have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) le_rfl (by decide : 1 ≤ 2) rfl hx4_lt_n1 (by rw [hcg_m2]; omega)
        rw [← hFblue_def, hcg_m2] at hge; omega
      · have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) le_rfl (by decide : 1 ≤ 2) rfl hx4_lt_n1 (by rw [hcg_m2]; omega)
        rw [← hFblue_def, hcg_m2] at hge; omega
    rw [hW2_eq]; exact max_le hpart1 hpart2
  have hFb_W3 : x2 + (b3 - ctx.r - q3) - 1 ≤ layerW F_blue 3 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) rfl (by omega) (by rw [hcg_m2]; omega)
    rw [← hFblue_def, hcg_m2] at hge; omega
  have hFb_W4 : x2 + (b3 - ctx.r - q3) - 1 ≤ layerW F_blue 4 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
      (by decide : 1 ≤ 4) (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) rfl (by omega) (by rw [hcg_m3]; omega)
    rw [← hFblue_def, hcg_m3] at hge; omega
  have hgoal_blue : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
      4 * ctx.Δ + 2 + ∑ h ∈ Finset.Icc 1 4, layerW F_blue h := by
    rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]; omega
  have hcl := close_by_remBlue (D := 4) (L_bound := targetLFam F) (α := 1) (need := 1)
    ctx.hn ctx.hm ctx.hS ctx.hG hIH_le (Ks := [ctx.K_star]) (List.nodup_singleton _)
    hcomp_small (List.mem_singleton_self _) ctx.X he_tot_list
    (fun F_sub hFs hle hArr => hFsub_lt F_sub hFs (fun h hh => hF_def ▸ hle h hh) hArr)
    (by rw [hb0_4, ← hw_eq]; exact hmt_pos)
    (by
      subst hF_def; subst hFblue_def; subst hmt_def; subst hS_rest_def
      simp only [List.erase_cons_head, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, zero_add, hb0_4, hΔ_card, ← hr_eq, ← hw_eq]
      exact hgoal_blue)
  subst hF_def; exact hcl

set_option maxHeartbeats 400000 in
/-- `tauAB` obstruction at `h = 4` in Case 4C (`(2, 3)` at `x₄ > x₀`). -/
private lemma sub2_d4_case4C_W4_tau (ctx : Sub2Ctx)
    (hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0)
    (hsmall : SmallBdryComp ctx.G 4 1 ctx.K_star)
    (hKcard : ctx.K_star.card = 2 * ctx.w + 1)
    (hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1)
    (F : Finset (List ℕ × List ℕ)) (S' : Finset ℕ) (F' : Finset (List ℕ × List ℕ))
    (hS'_def : S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X))
    (hF'_def : F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0)
    (hF'_val : IsValidFam F') (hArr_F' : ArrowsFam ctx.H F')
    (q2 q3 : ℕ) (hq2_def : q2 = gap2Q ctx.w 0 2) (hq3_def : q3 = gap2Q ctx.w 0 3)
    (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {x₄ : ℕ} (hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4))
    (x2 b3 : ℕ) (hx2_def : x2 = countGe a_4 2) (hb3_def : b3 = countGe b_4 3)
    (hca₄_pos : 1 ≤ x2) (hcb₄_pos : 1 ≤ b3) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1) :
    ∃ α₀ β₀ : ℕ, α₀ + β₀ = 3 ∧ (α₀ = 1 ∨ β₀ = 1) ∧
      layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀ := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  by_cases h4_notT : layerW F 4 ≤ ctx.Δ + layerW F' 4
  · obtain ⟨α₀, β₀, hsum0, htau0⟩ :=
      layerW_le_tauAB_of_arrowsFam hF'_val hArr_F' (h := 4) (by decide) (by omega)
    have hone : α₀ = 1 ∨ β₀ = 1 := by
      by_cases hα0 : α₀ = 0
      · exfalso
        have hβ3 : β₀ = 3 := by omega
        have hc0 : tauAB ctx.H 0 3 = 0 :=
          tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_left hHdeg4)
        rw [hα0, hβ3, hc0] at htau0; omega
      · by_cases hβ0 : β₀ = 0
        · exfalso
          have hα3 : α₀ = 3 := by omega
          have hc0 : tauAB ctx.H 3 0 = 0 :=
            tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right hHdeg4)
          rw [hα3, hβ0, hc0] at htau0; omega
        · omega
    exact ⟨α₀, β₀, hsum0, hone, by omega⟩
  · push Not at h4_notT
    have htr4 := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
      (A := x2) (B := b3) hca₄_pos hcb₄_pos (by rw [hΔ_card]; omega)
      (fun y hyA hya hyb => by
        have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
          (K_star := ctx.K_star) (X := ctx.X) (h := 4) (u := 2) (v := 3) (y := y)
          (by decide) (by decide) (by decide) (by decide) hyA
          (ha4_def ▸ hx2_def ▸ hya) (hb4_def ▸ hb3_def ▸ hyb)
        rw [hΔ_card, ← hS'_def, ← hF'_def, ← ha4_def, ← hx2_def, ← hb4_def, ← hb3_def] at hd; omega)
    rw [← hw_eq, ← hr_eq] at htr4
    obtain ⟨y3, hy3_def⟩ : ∃ y3, y3 = countGe (b_4.drop ctx.r) 3 := ⟨_, rfl⟩
    have hy3_eq : y3 = b3 - ctx.r := by
      rw [hy3_def, hb3_def]; exact ns_countGe_drop_antitone hb4_val.2.2 ctx.r 3
    have hy3_ge2 : 2 ≤ y3 := by omega
    have hbstar_deg : ∑ v ∈ ctx.K_star, (delIntEdgesList ctx.G [ctx.K_star]).degree v ≤ 0 := by
      have hs := sum_degree_delIntEdgesList_le_bdryDef (List.mem_singleton_self _) hsmall
      rwa [hb0_4] at hs
    have hsdiff0 : (([ctx.K_star] : List (Finset (Fin ctx.N))).toFinset.erase ctx.K_star) \ ∅ = ∅ := by simp
    refine ⟨1, 2, rfl, Or.inl rfl, ?_⟩
    by_cases hx2_gt : q2 < x2
    · have hcap_le : starPackCapGe (a_4.drop 0) 2 (ctx.K_star.card - 0 + 0) ≤ q2 := by
        rw [hq2_def]
        simpa only [List.drop_zero, Nat.sub_zero, add_zero, hKcard, ← hw_eq] using
          starPackCapGe_le_gap2Q (a := a_4) 2 ctx.w 0
      have hl43 := lemma43_split_pack_obstruction ha4_val hb4_val hArr4
        (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
        (X := ctx.X) hbstar_deg (u := 2) (v := 3) (t := 0) (by decide) (by decide) (Nat.zero_le _)
        (by simpa [← hx2_def] using lt_of_le_of_lt hcap_le hx2_gt)
        (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq, ← hy3_def]; omega)
      dsimp only at hl43
      rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq, ← hx2_def, ← hy3_def] at hl43
      change x2 + y3 ≤ starPackCapGe a_4 2 (ctx.K_star.card - 0 + 0) + 0 + 1 + tauAB ctx.H 1 2 at hl43
      simp only [List.drop_zero] at hcap_le
      omega
    · by_cases hy3_gt : q3 < y3
      · have hcap_le : starPackCapGe (b_4.drop ctx.r) 3 (ctx.K_star.card - 0 + 0) ≤ q3 := by
          rw [hq3_def]
          simpa only [Nat.sub_zero, add_zero, hKcard] using
            starPackCapGe_le_gap2Q (a := b_4.drop ctx.r) 3 ctx.w 0
        have hl43 := lemma43_split_pack_obstruction_symm ha4_val hb4_val hArr4
          (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
          (X := ctx.X) hbstar_deg (u := 2) (v := 3) (t := 0) (by decide) (by decide) (Nat.zero_le _)
          (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq]; exact lt_of_le_of_lt hcap_le (hy3_def ▸ hy3_gt))
          (by simp only [Finset.sum_empty, List.drop_zero, ← hx2_def]; omega)
        dsimp only at hl43
        rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq, ← hx2_def, ← hy3_def] at hl43
        change x2 + y3 ≤ starPackCapGe (b_4.drop ctx.r) 3 (ctx.K_star.card - 0 + 0) + 0 + 1 + tauAB ctx.H 1 2 at hl43
        omega
      · obtain ⟨t0, ht0_def⟩ : ∃ t0, t0 = y3 - 1 := ⟨_, rfl⟩
        have ht0_le : t0 ≤ ctx.K_star.card := by omega
        have h2t0_le : 2 * t0 + 2 ≤ ctx.w := by omega
        have hcap_div : starPackCapGe a_4 2 (ctx.K_star.card - t0 + 0) ≤ (2 * ctx.w + 1 - t0) / 3 := by
          rw [add_zero, hKcard]; exact starPackCapGe_le_div a_4 2 _
        have hcap_lt : starPackCapGe a_4 2 (ctx.K_star.card - t0 + 0) < x2 := by omega
        have hl43 := lemma43_split_pack_obstruction ha4_val hb4_val hArr4
          (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
          (X := ctx.X) hbstar_deg (u := 2) (v := 3) (t := t0) (by decide) (by decide) ht0_le
          (by simpa [← hx2_def] using hcap_lt)
          (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq, ← hy3_def]; omega)
        dsimp only at hl43
        rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq, ← hx2_def, ← hy3_def] at hl43
        change x2 + y3 ≤ starPackCapGe a_4 2 (ctx.K_star.card - t0 + 0) + t0 + 1 + tauAB ctx.H 1 2 at hl43
        omega

private lemma sub2_d4_close_4C_red_3B (ctx : Sub2Ctx)
    (hKcard : ctx.K_star.card = 2 * ctx.w + 1)
    (hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1)
    (he_tot4 : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (F : Finset (List ℕ × List ℕ)) (hF_def : F = shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (S' : Finset ℕ) (hS' : ∀ z ∈ S', z ≤ ctx.d + ctx.Δ)
    (F' : Finset (List ℕ × List ℕ)) (hF'_def : F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0)
    (hArr_F' : ArrowsFam ctx.H F') (hF'_lt : targetLFam F' < targetLFam F)
    (h1_notT : layerW F 1 ≤ ctx.Δ + layerW F' 1) (h2_notT' : layerW F 2 ≤ ctx.Δ + layerW F' 2)
    (hIH_le : IH_shift_le 0 (targetLFam F))
    (q2 q3 : ℕ) (_hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1) (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (F_red : Finset (List ℕ × List ℕ))
    (hFred_W1 : layerW F 1 ≤ ctx.Δ + layerW F_red 1)
    (hFred_W2 : layerW F 2 ≤ ctx.Δ + layerW F_red 2)
    (hFred_W3_c2 : countGe ctx.a_top 2 - ctx.r - q2 ≤ layerW F_red 3)
    {α₀ β₀ : ℕ} (hW4_le_tau : layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀)
    (hdp_Fred : (layerW F_red 1 + layerW F_red 2 + layerW F_red 3) + tauAB ctx.H α₀ β₀ ≤
      ctx.H.edgeSet.ncard + 1)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {x₄ : ℕ} (hx4_le : x₄ ≤ ctx.d)
    (hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4))
    (x2 b3 : ℕ) (hx2_def : x2 = countGe a_4 2) (hb3_def : b3 = countGe b_4 3)
    (hcb₄_pos : 1 ≤ b3) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1)
    (hb3_le_diff : b3 ≤ x₄ - ctx.x₀)
    (hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2)
    (hb3_le : b3 ≤ ctx.r + q3)
    (h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3)
    (S'_eq : S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X))
    {x₃ : ℕ} (hx₃S : x₃ ∈ ctx.S)
    (ha3_lo : ctx.r + 2 ≤ (ctx.n.drop x₃).length)
    (hb3x_lo : ctx.r + 2 ≤ countGe (ctx.m.drop (ctx.d - x₃)) 3)
    (hW3_ub : layerW F 3 ≤ (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1) :
    (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  have hsum34_eq : (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 = a_4.length + b3 := by
    have hx3_le := ctx.hS x₃ hx₃S
    have h1 : (ctx.n.drop x₃).length = ctx.n.length - x₃ := List.length_drop ..
    have h2 : countGe (ctx.m.drop (ctx.d - x₃)) 3 = countGe ctx.m 3 - (ctx.d - x₃) :=
      ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₃) 3
    have h3 : a_4.length = ctx.n.length - x₄ := by rw [ha4_def, List.length_drop]
    have h4 : b3 = countGe ctx.m 3 - (ctx.d - x₄) := by
      rw [hb3_def, hb4_def]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₄) 3
    have ha4_pos := isValidSeq_length_pos ha4_val
    omega
  have hc1a4 : countGe a_4 1 = a_4.length := ns_countGe_one_eq_length ha4_val
  have htr4_3 := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
    (A := a_4.length) (B := b3) (isValidSeq_length_pos ha4_val) hcb₄_pos
    (by rw [hΔ_card]; omega)
    (fun y hyA hya hyb => by
      have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
        (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
        (by decide) le_rfl (by decide) (by decide) hyA
        (by rw [← ha4_def, hc1a4]; exact hya) (hb4_def ▸ hb3_def ▸ hyb)
      rw [hΔ_card, ← S'_eq, ← hF'_def, ← ha4_def, hc1a4, ← hb4_def, ← hb3_def] at hd; omega)
  rw [← hw_eq, ← hr_eq] at htr4_3
  have hb3_ge_r2 : ctx.r + 2 ≤ b3 := by omega
  by_cases hfit_or_hi : q2 ≤ x2 + 1 ∨ excessSum a_4 + 2 * a_4.length ≤ ctx.K_star.card
  · rcases hfit_or_hi with hhi | hfitA
    · rw [d4_sum_Icc_1_4]; omega
    · have hx2_le_ex : x2 ≤ excessSum a_4 := hx2_def ▸ d4_countGe2_le_excessSum a_4
      rw [d4_sum_Icc_1_4]; omega
  · push Not at hfit_or_hi
    obtain ⟨hx2_lt, hnotfitA⟩ := hfit_or_hi
    have hsdiff0 : (([ctx.K_star] : List (Finset (Fin ctx.N))).toFinset.erase ctx.K_star) \ ∅ = ∅ := by simp
    have hy3_pos : 1 ≤ countGe (b_4.drop ctx.r) 3 := by
      rw [ns_countGe_drop_antitone hb4_val.2.2, ← hb3_def]; omega
    have hu43 := caseII_u43_m_obstruction_symm ha4_val hb4_val hArr4
      (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
      (X := ctx.X) (h := 3) (by decide)
      (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq]; exact hy3_pos)
      (by simpa using hnotfitA)
    dsimp only at hu43
    rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq] at hu43
    change a_4.length + countGe (b_4.drop ctx.r) 3 ≤
      starPackCap a_4 ctx.K_star.card + 1 + tauAB ctx.H 0 2 at hu43
    rw [ns_countGe_drop_antitone hb4_val.2.2 ctx.r 3, ← hb3_def] at hu43
    have hcap_tier := starPackCap_two_tier_one_two ha4_val ctx.K_star.card
    rw [← hx2_def] at hcap_tier
    have htau03_0 : tauAB ctx.H 0 3 = 0 :=
      tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_left hHdeg4)
    have hgoal_dpZ : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
        4 * ctx.Δ + 2 + (∑ h ∈ Finset.Icc 1 2, layerW F' h) +
        ∑ h ∈ Finset.Icc (2 + 1) 4, tauAB ctx.H 0 (h - 1) := by
      rw [d4_sum_Icc_1_4, d4_sum_Icc_1_2, d4_sum_Icc_3_4]
      change _ ≤ 4 * ctx.Δ + 2 + (layerW F' 1 + layerW F' 2) + (tauAB ctx.H 0 2 + tauAB ctx.H 0 3)
      omega
    have hcl := close_by_dpZ (D := 4) (M := 2) (by decide) (by decide)
      ctx.hn ctx.hm hS' (hF'_def ▸ hArr_F') hIH_le (hF'_def ▸ hF'_lt) he_tot4
      (fun _ => 0) (fun h => h - 1)
      (fun h hh => ⟨by omega, Or.inl rfl⟩)
      (by subst hF_def; subst hF'_def; exact hgoal_dpZ)
    subst hF_def; exact hcl

set_option maxHeartbeats 400000 in
/-- Case 4C-Red (`b3 ≤ r + q3`) of `sub2_close_D4`. -/
private lemma sub2_d4_close_4C_red (ctx : Sub2Ctx)
    (hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0)
    (hKcard : ctx.K_star.card = 2 * ctx.w + 1)
    (hsmall : SmallBdryComp ctx.G 4 1 ctx.K_star)
    (hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1)
    (he_tot4 : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (F : Finset (List ℕ × List ℕ)) (hF_def : F = shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (S' : Finset ℕ) (hS'_def : S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X))
    (hS' : ∀ z ∈ S', z ≤ ctx.d + ctx.Δ)
    (F' : Finset (List ℕ × List ℕ)) (hF'_def : F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0)
    (hArr_F' : ArrowsFam ctx.H F') (hF'_lt : targetLFam F' < targetLFam F)
    (h1_notT : layerW F 1 ≤ ctx.Δ + layerW F' 1) (h2_notT' : layerW F 2 ≤ ctx.Δ + layerW F' 2)
    (hIH_le : IH_shift_le 0 (targetLFam F))
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) →
      ArrowsFam ctx.H F_sub → targetLFam F_sub < targetLFam F)
    (S_rest : Finset ℕ)
    (hS_rest_def : S_rest = finsetAdd ctx.S (achievableSet ([] : List (Finset (Fin ctx.N))) ctx.X))
    (hS_rest_le : ∀ z ∈ S_rest, z ≤ ctx.d + ctx.r)
    (hz0_mem : ctx.x₀ + ctx.r ∈ S_rest)
    (q2 q3 : ℕ) (hq3_def : q3 = gap2Q ctx.w 0 3)
    (_hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1) (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (hx₀_le : ctx.x₀ ≤ ctx.d) (hb_len_m : ctx.b_top.length + (ctx.d - ctx.x₀) = countGe ctx.m 1)
    (hc3_n : countGe ctx.a_top 3 = countGe ctx.n 3 - ctx.x₀)
    (nt : List ℕ) (hnt_def : nt = exactRemQK ctx.n ctx.w 0 0)
    (hnt_pos : 1 ≤ exactRemQKCount ctx.n ctx.w 0 0 1) (hnt_val : IsValidSeq nt)
    (F_red : Finset (List ℕ × List ℕ)) (hFred_def : F_red = shiftFam nt ctx.m (ctx.d + ctx.r) S_rest 0)
    (hFred_W1 : layerW F 1 ≤ ctx.Δ + layerW F_red 1)
    (hFred_W2 : layerW F 2 ≤ ctx.Δ + layerW F_red 2 ∧
      (countGe ctx.a_top 2 - ctx.r - q2) + ctx.b_top.length - 1 ≤ layerW F_red 2)
    (hFred_W3_c2 : countGe ctx.a_top 2 - ctx.r - q2 ≤ layerW F_red 3)
    (hW2_eq : layerW F 2 = max (countGe ctx.a_top 2 + ctx.b_top.length - 1) ctx.a_top.length)
    (h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {α₀ β₀ : ℕ} (hsum0 : α₀ + β₀ = 3) (hone : α₀ = 1 ∨ β₀ = 1)
    (hW4_le_tau : layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀)
    {x₄ : ℕ} (hx4_le : x₄ ≤ ctx.d)
    (hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4))
    (x2 b3 : ℕ) (hx2_def : x2 = countGe a_4 2) (hb3_def : b3 = countGe b_4 3)
    (hcb₄_pos : 1 ≤ b3) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1)
    (hant3 : a_4.length + (x₄ - ctx.x₀) = ctx.a_top.length)
    (hb3_le_diff : b3 ≤ x₄ - ctx.x₀)
    (hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2)
    (hb3_le : b3 ≤ ctx.r + q3)
    (h3_cases :
      (ctx.r + 2 ≤ countGe ctx.a_top 3 ∧ countGe ctx.a_top 3 ≤ ctx.w ∧
        ctx.r + 2 ≤ ctx.b_top.length ∧ ctx.b_top.length ≤ ctx.w ∧
        layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1) ∨
      (∃ x₃ ∈ ctx.S, ctx.x₀ < x₃ ∧ (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ F ∧
        ctx.r + 2 ≤ (ctx.n.drop x₃).length ∧ (ctx.n.drop x₃).length ≤ ctx.w ∧
        ctx.r + 2 ≤ countGe (ctx.m.drop (ctx.d - x₃)) 3 ∧ countGe (ctx.m.drop (ctx.d - x₃)) 3 ≤ ctx.w ∧
        layerW F 3 ≤ (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1)) :
    (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  have hbt2 : 2 ≤ ctx.b_top.length := ctx.hbt_ge2
  have hbig_c2 : ctx.Δ + 1 ≤ countGe ctx.a_top 2 := ctx.hbig_c2
  have hle_s : countGe ctx.a_top 2 ≤ ctx.a_top.length := List.length_filter_le ..
  have ht_le_Δ : ctx.b_top.length ≤ ctx.Δ :=
    sub2_t_le_Delta ctx.hHdeg ctx.ha_val ctx.hb_val ctx.haD (ctx.hG _ ctx.hmem)
  have hArr_Fred : ArrowsFam ctx.H F_red := by
    rw [hFred_def, hnt_def, hS_rest_def]
    have hs_deg : ∑ x ∈ ctx.K_star, (delIntEdgesList ctx.G [ctx.K_star]).degree x ≤ 0 := by
      have hs := sum_degree_delIntEdgesList_le_bdryDef (List.mem_singleton_self _) hsmall
      rwa [hb0_4] at hs
    have h1 := arrowsFam_exactRemQK_shiftFam_red ctx.hn ctx.hm ctx.hS ctx.hG
      [ctx.K_star] (List.nodup_singleton _) (List.mem_singleton_self _) ctx.X (bstar := 0)
      (by omega) hs_deg
    simpa only [List.erase_cons_head, List.map_nil, List.sum_nil, zero_add, delIntEdgesList, Sub2Ctx.H,
      ← hw_eq, ← hr_eq] using h1
  have hS_rest_ex : ∀ z ∈ S_rest.image (fun y => ctx.d + ctx.r - y),
      ∃ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ z ∧ z - x ≤ ctx.r := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨_, hmem, rfl⟩
    rw [hS_rest_def] at hmem
    rcases mem_finsetAdd_iff.mp hmem with ⟨x, hx, y, hy, rfl⟩
    have := ctx.hS x hx
    have hy_le := achievableSet_le_delta (Ks := []) List.nodup_nil hy
    simp only [List.map_nil, List.sum_nil, zero_add] at hy_le
    exact ⟨ctx.d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by omega, by omega⟩
  have hFred_le_F : ∀ h, 1 ≤ h → layerW F_red h ≤ layerW F h := fun h hh => by
    rw [hFred_def, hnt_def, hF_def]
    have hS_sw : ∀ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ ctx.d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
    have h1 := layerW_exactRemQK_blue_le ctx.hm ctx.hn hS_sw hS_rest_ex hnt_pos hh
    rw [shiftFam_swap hS_rest_le, layerW_image_swap] at h1
    rw [shiftFam_swap ctx.hS, layerW_image_swap] at h1
    exact h1
  have hFred_lt : targetLFam F_red < targetLFam F :=
    hFsub_lt F_red (hFred_def ▸ isValidFam_shiftFam hnt_val ctx.hm (ctx.d + ctx.r) S_rest 0)
      hFred_le_F hArr_Fred
  have hdp_Fred : (layerW F_red 1 + layerW F_red 2 + layerW F_red 3) + tauAB ctx.H α₀ β₀ ≤
      ctx.H.edgeSet.ncard + 1 := by
    subst hFred_def
    have hraw := degree_peel_sum_topTau_zero_alpha1 (D := 4) (M := 3) le_rfl hsum0 hone
      hnt_val ctx.hm hS_rest_le hArr_Fred hIH_le hFred_lt
      (fun _ => 0) (fun _ => 0)
      (fun h hh => by exfalso; have := Finset.mem_Icc.mp hh; omega)
    have hemp : Finset.Icc (3 + 2) 4 = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, add_zero, if_pos rfl, d4_sum_Icc_1_3] at hraw
    exact hraw
  have hc2_ge_xb : x2 + b3 ≤ countGe ctx.a_top 2 := by omega
  rcases h3_cases with ⟨hc3_lo, hc3_hi, ht_lo, ht_hi, hW3_ub⟩ |
      ⟨x₃, hx₃S, _hlt₃, _hmem₃, ha3_lo, _ha3_hi, hb3x_lo, _hb3x_hi, hW3_ub⟩
  · by_cases hc3_gt_q : ctx.r + q3 < countGe ctx.a_top 3
    · have hc3_n' : countGe ctx.a_top 3 + ctx.x₀ = countGe ctx.n 3 := by omega
      have hnt3_ge : ctx.x₀ + ctx.r + (countGe ctx.a_top 3 - ctx.r - q3) ≤ exactRemQKCount ctx.n ctx.w 0 0 3 := by
        have hhd : 3 ≤ ctx.n.headD 0 := d4_le_headD_of_countGe_pos ctx.hn (by omega : 1 ≤ countGe ctx.n 3)
        have hs := exactRemQKCount_ge_sub ctx.n ctx.w 0 0 (v := 3) (j := 3) le_rfl hhd
        simp only [Nat.not_le.mpr (by decide : 0 < 3), ↓reduceIte, Nat.sub_zero] at hs
        rw [← hq3_def, Nat.min_eq_right (by omega : q3 ≤ ctx.w)] at hs
        omega
      have hcg_nt3 : countGe nt 3 = exactRemQKCount ctx.n ctx.w 0 0 3 := by
        rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 (by decide)
      have hFred_W3_c3 : (countGe ctx.a_top 3 - ctx.r - q3) + ctx.b_top.length - 1 ≤ layerW F_red 3 := by
        have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
          (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl rfl (by rw [hcg_nt3]; omega) (by omega)
        rw [← hFred_def, hcg_nt3] at hge; omega
      rw [d4_sum_Icc_1_4]
      omega
    · have hs_le_c2t : ctx.a_top.length ≤ countGe ctx.a_top 2 + ctx.b_top.length - 1 := by
        by_contra hgt_s; push Not at hgt_s
        have hx2_t_le : x2 + ctx.b_top.length ≤ a_4.length := by omega
        have ha4_gt_w : ctx.w < a_4.length := by omega
        have hc1a4 : countGe a_4 1 = a_4.length := ns_countGe_one_eq_length ha4_val
        by_cases hb3_gt_r : ctx.r < b3
        · have hyA : ctx.w ∈ achievableSet [ctx.K_star] ctx.X := by
            rw [mem_achievableSet_iff]
            exact ⟨{ctx.K_star}, by simp, 0, Nat.zero_le _, by simp [hw_eq]⟩
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := ctx.w)
            (by decide) le_rfl (by decide) (by decide) hyA
            (by rw [← ha4_def, hc1a4]; exact ha4_gt_w) (by rw [← hb4_def, ← hb3_def, hΔ_card]; omega)
          rw [hΔ_card, ← hS'_def, ← hF'_def, ← ha4_def, hc1a4, ← hb4_def, ← hb3_def] at hd; omega
        · obtain ⟨y, hy_def⟩ : ∃ y, y = ctx.Δ + 1 - b3 := ⟨_, rfl⟩
          have hyA : y ∈ achievableSet [ctx.K_star] ctx.X := by
            rw [mem_achievableSet_iff]
            refine ⟨{ctx.K_star}, by simp, y - ctx.w, ?_, ?_⟩
            · omega
            · simp only [Finset.sum_singleton]; omega
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
            (by decide) le_rfl (by decide) (by decide) hyA
            (by rw [← ha4_def, hc1a4]; omega) (by rw [← hb4_def, ← hb3_def, hΔ_card]; omega)
          rw [hΔ_card, ← hS'_def, ← hF'_def, ← ha4_def, hc1a4, ← hb4_def, ← hb3_def] at hd; omega
      have hW2_eq_left : layerW F 2 = countGe ctx.a_top 2 + ctx.b_top.length - 1 := by
        rw [hW2_eq, max_eq_left hs_le_c2t]
      rw [d4_sum_Icc_1_4]
      omega
  · exact sub2_d4_close_4C_red_3B ctx hKcard hHdeg4 he_tot4 F hF_def S' hS' F' hF'_def hArr_F' hF'_lt
      h1_notT h2_notT' hIH_le q2 q3 _hq2_mul hq3_mul F_red hFred_W1 hFred_W2.1 hFred_W3_c2
      hW4_le_tau hdp_Fred hW4_gt hx4_le hmem₄' a_4 b_4 ha4_def hb4_def ha4_val hb4_val hArr4
      x2 b3 hx2_def hb3_def hcb₄_pos hW4_ub hb3_le_diff hx2_add_diff hb3_le h3_in_T hS'_def hx₃S
      ha3_lo hb3x_lo hW3_ub

set_option maxHeartbeats 400000 in
/-- **Gap 3 Leaf 2 Subgoal 2 `D = 4` Master Closure (`sub2_close_D4`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` on `Sub2Ctx` when `D = 4`, `bdryDef G D K_star = 0`,
`r + 2 ≤ w`, `2 ∉ T`, and none of `hpure_core`, `hD1b`, `hD2` hold. -/
theorem sub2_close_D4 (ctx : Sub2Ctx) (hD4 : ctx.D = 4)
    (hb0 : bdryDef ctx.G ctx.D ctx.K_star = 0)
    (hr_lt_w : ctx.r + 2 ≤ ctx.w)
    (hIH : IH_shift_k0 (targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0)))
    (hG_lb : ctx.D * (ctx.K_star.card / 2 + ctx.X.card) + (ctx.D - bdryDef ctx.G ctx.D ctx.K_star) / 2 +
      ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (hW1' : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) (ctx.D + 1) ≤ 1)
    (h2_notT : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 2 ≤ ctx.Δ +
      layerW (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ)
        (finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X)) 0) 2)
    (hnot_pure_core : ¬ ((∀ h ∈ Finset.Icc 4 ctx.D,
        layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ ctx.Δ) ∧
      layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 ≤ countGe ctx.a_top 2))
    (hnot_D1b : ¬ ∃ (T_1b : Finset ℕ) (E3_n : ℕ),
      T_1b ⊆ Finset.Icc 4 (ctx.D - 1) ∧
      ctx.r + 1 ≤ ctx.t_m2_nat + 2 ∧ ctx.t_m2_nat + 2 ≤ ctx.w ∧
      (∀ h ∈ T_1b, ctx.w + ctx.r - ctx.t_m2_nat ≤ countGe ctx.a_top h ∧ countGe ctx.a_top h ≤ ctx.w) ∧
      (∀ h ∈ T_1b, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ countGe ctx.a_top h + ctx.b_top.length - 1) ∧
      (∀ h ∈ Finset.Icc 4 ctx.D \ T_1b, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ ctx.Δ) ∧
      (E3_n = 0 ∨ (countGe ctx.a_top 3 ≤ ctx.w ∧ 1 ≤ E3_n ∧
        E3_n + (ctx.w + ctx.r - ctx.t_m2_nat - 2) + 2 + ctx.c2_ex_nat = countGe ctx.a_top 3)) ∧
      (layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 : ℤ) - (ctx.Δ : ℤ) ≤
        (ctx.c2_ex_nat : ℤ) + 1 + (E3_n : ℤ))
    (hnot_D2 : ¬ ∃ (x : ℕ) (T_4 : Finset ℕ) (E3 : ℕ),
      x ∈ ctx.S ∧ ctx.x₀ < x ∧
      (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 ∧
      (ctx.n.drop x).length ≤ ctx.w ∧
      T_4 ⊆ Finset.Icc 4 ctx.D ∧
      (T_4 = ∅ ∨ (∀ h ∈ T_4,
        ctx.r + (ctx.w - (ctx.n.drop x).length) + 2 ≤ countGe (ctx.m.drop (ctx.d - x)) h ∧
        countGe (ctx.m.drop (ctx.d - x)) h ≤ ctx.w)) ∧
      (∀ h ∈ T_4, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤
        (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d - x)) h - 1) ∧
      (∀ h ∈ Finset.Icc 4 ctx.D \ T_4, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ ctx.Δ) ∧
      (E3 = 0 ∨
        (E3 = countGe (ctx.m.drop (ctx.d - x)) 3 - (ctx.r + (ctx.w - (ctx.n.drop x).length) + ctx.c2_ex_nat + 2) ∧
         1 ≤ E3 ∧ countGe (ctx.m.drop (ctx.d - x)) 3 ≤ ctx.w)) ∧
      (layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 : ℤ) - (ctx.Δ : ℤ) ≤
        (ctx.c2_ex_nat : ℤ) + 1 + (E3 : ℤ)) :
    targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0) ≤ ctx.G.edgeSet.ncard := by
  -- Use opaque bindings for shift families and `gap2Q` so `omega` never unfolds `shiftFam`:
  obtain ⟨F, hF_def⟩ : ∃ F, F = shiftFam ctx.n ctx.m ctx.d ctx.S 0 := ⟨_, rfl⟩
  obtain ⟨S', hS'_def⟩ : ∃ S', S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X) := ⟨_, rfl⟩
  obtain ⟨F', hF'_def⟩ : ∃ F', F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0 := ⟨_, rfl⟩
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  have h1_notT : layerW F 1 ≤ ctx.Δ + layerW F' 1 := by
    have h1 := ctx.h1T
    rw [hΔ_card, ← hS'_def, ← hF'_def, ← hF_def] at h1
    exact h1
  have h2_notT' : layerW F 2 ≤ ctx.Δ + layerW F' 2 := by
    rw [← hS'_def, ← hF'_def, ← hF_def] at h2_notT
    exact h2_notT
  have hF_val : IsValidFam F := hF_def ▸ isValidFam_shiftFam ctx.hn ctx.hm ctx.d ctx.S 0
  have hS' : ∀ z ∈ S', z ≤ ctx.d + ctx.Δ := by
    rw [hS'_def]; intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := ctx.hS x hx
    have hy_le := achievableSet_le_delta (Ks := [ctx.K_star]) (List.nodup_singleton _) hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hy_le
    omega
  have hF'_val : IsValidFam F' := hF'_def ▸ isValidFam_shiftFam ctx.hn ctx.hm (ctx.d + ctx.Δ) S' 0
  have hArr_F' : ArrowsFam ctx.H F' := by
    rw [hF'_def, hS'_def]
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract ctx.hn ctx.hm ctx.hS ctx.hG [ctx.K_star]
      (List.nodup_singleton _) (List.pairwise_singleton ..) ctx.X
    simpa [List.map_cons, List.map_nil, hw_eq, hr_eq, hΔ_eq, delIntEdgesList, Sub2Ctx.H] using h1
  have hKcard : ctx.K_star.card = 2 * ctx.w + 1 := by
    have := oddDegDComp_card_eq ctx.hK; omega
  have hw2 : 2 ≤ ctx.w := by omega
  have hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0 := hD4 ▸ hb0
  have hK4 : OddDegDComp ctx.G 4 ctx.K_star := hD4 ▸ ctx.hK
  have hW5_eq1 : layerW F 5 = 1 := by
    have h1 : 1 ≤ layerW F (4 + 1) := by rw [hF_def, ← hD4]; exact ctx.hWtop_lb
    have h2 : layerW F (4 + 1) ≤ 1 := by rw [hF_def, ← hD4]; exact hW1'
    change 1 ≤ layerW F 5 at h1
    change layerW F 5 ≤ 1 at h2
    omega
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 := by
    have hell4 : ellFam F 2 = 4 + 1 := by rw [hF_def, ← hD4]; exact ctx.hell
    rw [targetLFam_eq_sum_layerW_D hF_val hell4]
    have hsp : Finset.Icc 1 (4 + 1) = insert 5 (Finset.Icc 1 4) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), hW5_eq1, add_comm]
  suffices hgoal_tot : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard by
    rw [← hLF_eq] at hgoal_tot
    exact hF_def ▸ hgoal_tot
  have he_tot4 : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := by
    have h := hG_lb; rw [hD4, hb0_4, hΔ_card] at h
    change 4 * ctx.Δ + (4 - 0) / 2 + ctx.H.edgeSet.ncard ≤ _ at h; omega
  have hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1 := fun v => hD4 ▸ ctx.hHdeg v
  have hell4 : ellFam F 2 = 4 + 1 := by rw [hF_def, ← hD4]; exact ctx.hell
  have hF'_lt : targetLFam F' < targetLFam F := by
    rw [hF'_def, hS'_def, hF_def]
    have hlt := targetLFam_shiftFam_extract_lt (D := 4) (by decide) ctx.hn ctx.hm ctx.hS
      (hF_def ▸ hell4) (Ks_sub := [ctx.K_star]) (List.nodup_singleton _)
      (fun K hK => by rw [List.mem_singleton] at hK; subst hK; exact hK4)
      (X := ctx.X) (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega)
    have hcard_eq : (ctx.K_star.card - 1) / 2 = ctx.K_star.card / 2 := by omega
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcard_eq, hΔ_card] using hlt
  have hIH_le : IH_shift_le 0 (targetLFam F) := hF_def ▸ hIH
  have hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) →
      ArrowsFam ctx.H F_sub → targetLFam F_sub < targetLFam F :=
    fun F_sub hFs hle hArr => targetLFam_lt_of_deg_lt_ell (by decide : 2 ≤ 4) hHdeg4 hF_val hFs hArr hell4 hle
  have hsmall : SmallBdryComp ctx.G 4 1 ctx.K_star :=
    { toOddDegDComp := hK4
      hab_lt := by rw [hb0_4]; decide }
  have hcomp_small : ∀ K ∈ ([ctx.K_star] : List (Finset (Fin ctx.N))), SmallBdryComp ctx.G 4 1 K := by
    intro K hK; rw [List.mem_singleton] at hK; subst hK; exact hsmall
  have he_tot_list : 4 * ((([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => K.card / 2)).sum + ctx.X.card) +
      (([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => (4 - bdryDef ctx.G 4 K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList ctx.G [ctx.K_star]) ctx.X).edgeSet.ncard ≤ ctx.G.edgeSet.ncard := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hb0_4, hΔ_card]
    exact he_tot4
  have ht_le_Δ : ctx.b_top.length ≤ ctx.Δ :=
    sub2_t_le_Delta ctx.hHdeg ctx.ha_val ctx.hb_val ctx.haD (ctx.hG _ ctx.hmem)
  have hbt2 : 2 ≤ ctx.b_top.length := ctx.hbt_ge2
  have hbig_c2 : ctx.Δ + 1 ≤ countGe ctx.a_top 2 := ctx.hbig_c2
  have hle_s : countGe ctx.a_top 2 ≤ ctx.a_top.length := List.length_filter_le ..
  have hW1_eq : layerW F 1 = ctx.a_top.length + ctx.b_top.length - 1 := hF_def ▸ ctx.hW1_eq
  have hW2_eq : layerW F 2 = max (countGe ctx.a_top 2 + ctx.b_top.length - 1) ctx.a_top.length :=
    hF_def ▸ ctx.hW2_eq
  have hc2_le_W'3 : countGe ctx.a_top 2 ≤ ctx.Δ + layerW F' 3 := by
    have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
      (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 2) (v := 2) (y := ctx.Δ)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← hΔ_card]; exact sub3_delta_mem_achievable ctx.K_star ctx.X)
      (by omega) (by rw [ctx.hcb2, hΔ_card]; omega)
    rw [hΔ_card, ← hS'_def, ← hF'_def, ctx.hcb2, Nat.add_sub_cancel] at hd
    exact hd
  have hd4_cases : ∀ (h : ℕ), 3 ≤ h →
      layerW F h ≤ max (countGe ctx.a_top h + ctx.b_top.length - 1) (countGe ctx.a_top (h - 1)) ∨
      (∃ x ∈ ctx.S, ctx.x₀ < x ∧ (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ F ∧
        1 ≤ countGe (ctx.m.drop (ctx.d - x)) h ∧
        layerW F h ≤ (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d - x)) h - 1) ∨
      (∃ x ∈ ctx.S, ∃ u v : ℕ, ctx.x₀ < x ∧ (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ F ∧
        2 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
        1 ≤ countGe (ctx.n.drop x) u ∧ 1 ≤ countGe (ctx.m.drop (ctx.d - x)) v ∧
        layerW F h ≤ countGe (ctx.n.drop x) u + countGe (ctx.m.drop (ctx.d - x)) v - 1) := by
    intro h hh3
    subst hF_def
    exact shiftFam_layerW_h_cases ctx.hn ctx.hm ctx.hS ctx.hx₀S ctx.ha_eq ctx.hb_eq
      ctx.hb_val ctx.hb2 ctx.hcb2 hh3
  -- Closure wrapper 1: `LF'` (`∑_{1..4} W_h ≤ 4 * Δ + 1 + ∑_{1..4} W'_h`):
  by_cases hLFp : ∑ h ∈ Finset.Icc 1 4, layerW F h ≤ 4 * ctx.Δ + 1 + ∑ h ∈ Finset.Icc 1 4, layerW F' h
  · have hgoal_lfp : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
        4 * ctx.Δ + 2 + ∑ h ∈ Finset.Icc 1 4, layerW F' h := by omega
    have hcl := close_by_LFp (D := 4) (need := 1) ctx.hn ctx.hm hS' (hF'_def ▸ hArr_F')
      hIH_le (hF'_def ▸ hF'_lt) he_tot4
      (by subst hF_def; subst hF'_def; exact hgoal_lfp)
    subst hF_def; exact hcl
  -- Closure wrapper 2: `topTau` at `M = 3` on `F'`:
  by_cases htop3 : ∃ α₀ β₀ : ℕ, α₀ + β₀ = 3 ∧ (α₀ = 1 ∨ β₀ = 1) ∧
      layerW F 3 ≤ ctx.Δ + layerW F' 3 ∧ layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀
  · obtain ⟨α₀, β₀, hsum0, hone, hW3_le, hW4_tau⟩ := htop3
    have hdp : (layerW F' 1 + layerW F' 2 + layerW F' 3) + tauAB ctx.H α₀ β₀ ≤
        ctx.H.edgeSet.ncard + 1 := by
      subst hF'_def
      have hraw := degree_peel_sum_topTau_zero_alpha1 (D := 4) (M := 3) le_rfl hsum0 hone
        ctx.hn ctx.hm hS' hArr_F' hIH_le hF'_lt
        (fun _ => 0) (fun _ => 0)
        (fun h hh => by exfalso; have := Finset.mem_Icc.mp hh; omega)
      have hemp : Finset.Icc (3 + 2) 4 = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, add_zero, if_pos rfl, d4_sum_Icc_1_3] at hraw
      exact hraw
    rw [d4_sum_Icc_1_4]
    omega
  -- Step 1: Prove `ctx.Δ + 1 ≤ layerW F 4` (otherwise `3 ∈ T` contradicts `¬ hpure_core`, `¬ hD1b`, `¬ hD2`):
  have hW4_gt : ctx.Δ + 1 ≤ layerW F 4 := by
    by_contra hle4; push Not at hle4
    have hW4_le : layerW F 4 ≤ ctx.Δ := by omega
    have h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra hle3; push Not at hle3
      apply hLFp
      rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]
      omega
    have hc2_lt_W3 : countGe ctx.a_top 2 < layerW F 3 := by
      by_contra hle_c2; push Not at hle_c2
      apply hnot_pure_core
      refine ⟨fun h hh => ?_, hF_def ▸ hle_c2⟩
      have heq : h = 4 := by omega
      subst heq; exact hF_def ▸ hW4_le
    have hcases3 := hd4_cases 3 le_rfl
    rcases hcases3 with h3A | ⟨x₃, hx₃S, hlt₃, hmem₃, hcb3_pos, hW3_ub⟩ |
        ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
    · -- 3A (`layerW F 3 ≤ countGe a_top 3 + t - 1`): contradicts `¬ hD1b` with `T_1b = ∅`!
      have h3m1 : (3 : ℕ) - 1 = 2 := rfl
      rw [h3m1] at h3A
      have hW3_ub : layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 := by
        rcases le_max_iff.mp h3A with h | h <;> omega
      have hc1b : countGe ctx.b_top 1 = ctx.b_top.length := ns_countGe_one_eq_length ctx.hb_val
      have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
        (A := countGe ctx.a_top 3) (B := ctx.b_top.length) (by omega) (by omega)
        (by rw [hΔ_card]; omega)
        (fun y hyA hya hyb => by
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 3) (v := 1) (y := y)
            (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
          rw [hΔ_card, ← hS'_def, ← hF'_def, hc1b] at hd; omega)
      rw [← hw_eq, ← hr_eq] at htr
      apply hnot_D1b
      refine ⟨∅, countGe ctx.a_top 3 + ctx.b_top.length - 1 - countGe ctx.a_top 2,
        Finset.empty_subset _, ?_, ?_, by simp, by simp, ?_, Or.inr ⟨htr.2.1, ?_, ?_⟩, ?_⟩
      · dsimp only [Sub2Ctx.t_m2_nat]; omega
      · dsimp only [Sub2Ctx.t_m2_nat]; omega
      · intro h hh; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1; rw [hD4] at this
        have heq : h = 4 := by omega
        subst heq; exact hF_def ▸ hW4_le
      · omega
      · have htd : ctx.t_m2_nat = ctx.b_top.length - 2 := rfl
        have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        omega
      · have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        have hW3_s : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 :=
          hF_def ▸ hW3_ub
        omega
    · -- 3B (`(1, 3)` at `x₃ > x₀`): contradicts `¬ hD2` with `T_4 = ∅`!
      have hmem₃' : (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
        hF_def ▸ hmem₃
      have ha3_val := (hF_val _ hmem₃).1
      have hc1a3 : countGe (ctx.n.drop x₃) 1 = (ctx.n.drop x₃).length := ns_countGe_one_eq_length ha3_val
      have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
        (A := (ctx.n.drop x₃).length) (B := countGe (ctx.m.drop (ctx.d - x₃)) 3)
        (isValidSeq_length_pos ha3_val) hcb3_pos (by rw [hΔ_card]; omega)
        (fun y hyA hya hyb => by
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₃'
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
            (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a3]; exact hya) hyb
          rw [hΔ_card, ← hS'_def, ← hF'_def, hc1a3] at hd; omega)
      rw [← hw_eq, ← hr_eq] at htr
      apply hnot_D2
      refine ⟨x₃, ∅, countGe (ctx.m.drop (ctx.d - x₃)) 3 -
          (ctx.r + (ctx.w - (ctx.n.drop x₃).length) + ctx.c2_ex_nat + 2),
        hx₃S, hlt₃, hmem₃', htr.2.1, Finset.empty_subset _, Or.inl rfl, by simp, ?_,
        Or.inr ⟨rfl, ?_, htr.2.2.2⟩, ?_⟩
      · intro h hh; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1; rw [hD4] at this
        have heq : h = 4 := by omega
        subst heq; exact hF_def ▸ hW4_le
      · have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        omega
      · have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        have hW3_s : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 ≤
            (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1 := hF_def ▸ hW3_ub
        omega
    · omega
  -- Helper: setup `F_red` (`exactRemQK n w 0 0`) bounds at `z_0 = x₀ + r ∈ S_rest`:
  obtain ⟨S_rest, hS_rest_def⟩ : ∃ S_rest,
      S_rest = finsetAdd ctx.S (achievableSet ([] : List (Finset (Fin ctx.N))) ctx.X) := ⟨_, rfl⟩
  have hS_rest_le : ∀ z ∈ S_rest, z ≤ ctx.d + ctx.r := by
    rw [hS_rest_def]; intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := ctx.hS x hx
    have hy_le := achievableSet_le_delta (Ks := []) List.nodup_nil hy
    simp only [List.map_nil, List.sum_nil, zero_add] at hy_le
    omega
  have hz0_mem : ctx.x₀ + ctx.r ∈ S_rest := by
    rw [hS_rest_def]
    refine (mem_finsetAdd_iff ..).mpr ⟨ctx.x₀, ctx.hx₀S, ctx.r, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    exact ⟨∅, Finset.empty_subset _, ctx.r, le_rfl, by simp [hr_eq]⟩
  obtain ⟨q2, hq2_def⟩ : ∃ q2, q2 = gap2Q ctx.w 0 2 := ⟨_, rfl⟩
  obtain ⟨q3, hq3_def⟩ : ∃ q3, q3 = gap2Q ctx.w 0 3 := ⟨_, rfl⟩
  have hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1 := hq2_def ▸ gap2Q_mul_le ctx.w 0 2
  have hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1 := hq3_def ▸ gap2Q_mul_le ctx.w 0 3
  have hq2_lt_w : q2 + 1 ≤ ctx.w := by omega
  have hq3_le_q2 : q3 ≤ q2 := by rw [hq2_def, hq3_def]; exact gap2Q_anti ctx.w 0 (by decide : 2 ≤ 3)
  have hx₀_le := ctx.hS ctx.x₀ ctx.hx₀S
  have ha_len_pos : 1 ≤ ctx.a_top.length := isValidSeq_length_pos ctx.ha_val
  have ha_len_n : ctx.a_top.length + ctx.x₀ = countGe ctx.n 1 := by
    have h1 : ctx.a_top.length = ctx.n.length - ctx.x₀ := by rw [ctx.ha_eq, List.length_drop]
    have h2 : countGe ctx.n 1 = ctx.n.length := ns_countGe_one_eq_length ctx.hn
    omega
  have hb_len_m : ctx.b_top.length + (ctx.d - ctx.x₀) = countGe ctx.m 1 := by
    have h1 : ctx.b_top.length = ctx.m.length - (ctx.d - ctx.x₀) := by rw [ctx.hb_eq, List.length_drop]
    have h2 : countGe ctx.m 1 = ctx.m.length := ns_countGe_one_eq_length ctx.hm
    omega
  have hc2_n : countGe ctx.a_top 2 + ctx.x₀ = countGe ctx.n 2 := by
    have h1 : countGe ctx.a_top 2 = countGe ctx.n 2 - ctx.x₀ := by
      rw [ctx.ha_eq]; exact ns_countGe_drop_antitone ctx.hn.2.2 ctx.x₀ 2
    omega
  have hc3_n : countGe ctx.a_top 3 = countGe ctx.n 3 - ctx.x₀ := by
    rw [ctx.ha_eq]; exact ns_countGe_drop_antitone ctx.hn.2.2 ctx.x₀ 3
  have hcb2_1 : countGe ctx.b_top 2 = 1 := ctx.hcb2
  have hcb2_m : 1 + (ctx.d - ctx.x₀) = countGe ctx.m 2 := by
    have h1 : countGe ctx.b_top 2 = countGe ctx.m 2 - (ctx.d - ctx.x₀) := by
      rw [ctx.hb_eq]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - ctx.x₀) 2
    omega
  obtain ⟨nt, hnt_def⟩ : ∃ nt, nt = exactRemQK ctx.n ctx.w 0 0 := ⟨_, rfl⟩
  obtain ⟨F_red, hFred_def⟩ : ∃ F_red, F_red = shiftFam nt ctx.m (ctx.d + ctx.r) S_rest 0 := ⟨_, rfl⟩
  have hnt1_ge : ctx.x₀ + ctx.r + (ctx.a_top.length - ctx.Δ) ≤ exactRemQKCount ctx.n ctx.w 0 0 1 := by
    have hd := exactRemQKCount_ge_drop ctx.n ctx.hn ctx.w 0 0 (v := 1)
    rw [ns_countGe_drop_antitone ctx.hn.2.2 ctx.w 1] at hd
    omega
  have hnt_pos : 1 ≤ exactRemQKCount ctx.n ctx.w 0 0 1 := by omega
  have hnt_val : IsValidSeq nt := hnt_def ▸ isValidSeq_exactRemQK ctx.n ctx.w 0 0 hnt_pos
  have hnt2_ge : ctx.x₀ + ctx.r + (countGe ctx.a_top 2 - ctx.r - q2) ≤ exactRemQKCount ctx.n ctx.w 0 0 2 := by
    have hhd : 2 ≤ ctx.n.headD 0 := d4_le_headD_of_countGe_pos ctx.hn (by omega : 1 ≤ countGe ctx.n 2)
    have hs := exactRemQKCount_ge_sub ctx.n ctx.w 0 0 (v := 2) (j := 2) le_rfl hhd
    simp only [Nat.not_le.mpr (by decide : 0 < 2), ↓reduceIte, Nat.sub_zero] at hs
    rw [← hq2_def, Nat.min_eq_right (by omega : q2 ≤ ctx.w)] at hs
    omega
  have hcg_nt1 : countGe nt 1 = exactRemQKCount ctx.n ctx.w 0 0 1 := by
    rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 le_rfl
  have hcg_nt2 : countGe nt 2 = exactRemQKCount ctx.n ctx.w 0 0 2 := by
    rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 (by decide)
  have hFred_W1 : layerW F 1 ≤ ctx.Δ + layerW F_red 1 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      le_rfl le_rfl le_rfl rfl (by rw [hcg_nt1]; omega) (by omega)
    rw [← hFred_def, hcg_nt1] at hge
    omega
  have hFred_W2 : layerW F 2 ≤ ctx.Δ + layerW F_red 2 ∧
      (countGe ctx.a_top 2 - ctx.r - q2) + ctx.b_top.length - 1 ≤ layerW F_red 2 := by
    have hge21 := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl rfl (by rw [hcg_nt2]; omega) (by omega)
    have hge12 := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      (by decide : 1 ≤ 2) le_rfl (by decide : 1 ≤ 2) rfl (by rw [hcg_nt1]; omega) (by omega)
    rw [← hFred_def, hcg_nt2] at hge21
    rw [← hFred_def, hcg_nt1] at hge12
    rw [hW2_eq]
    exact ⟨max_le (by omega) (by omega), by omega⟩
  have hFred_W3_c2 : countGe ctx.a_top 2 - ctx.r - q2 ≤ layerW F_red 3 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) rfl (by rw [hcg_nt2]; omega) (by omega)
    rw [← hFred_def, hcg_nt2] at hge
    omega
  -- Step 2: Classify `layerW F 4 ≥ ctx.Δ + 1` via `hd4_cases` at `h = 4`:
  have hcases4 := hd4_cases 4 (by decide)
  rcases hcases4 with h4A |
      ⟨x₄, hx₄S, _, hmem₄, hcb4_pos, hW4_ub⟩ |
      ⟨x₄, hx₄S, u₄, v₄, hlt₄, hmem₄, hu₄2, hv₄3, huv₄, hca₄_pos, hcb₄_pos, hW4_ub⟩
  · -- Case 4A (`4 ∉ C_hit`): `ctx.Δ + 1 ≤ layerW F 4 ≤ countGe a_top 3`, close via `close_by_remRed`!
    have h4m1 : (4 : ℕ) - 1 = 3 := rfl
    have hca4_1 : countGe ctx.a_top 4 = 1 := hD4 ▸ ctx.hcaD1
    rw [h4m1, hca4_1] at h4A
    have hW4_c3 : layerW F 4 ≤ countGe ctx.a_top 3 := by
      rcases le_max_iff.mp h4A with h | h <;> omega
    have hc3_big : ctx.Δ + 1 ≤ countGe ctx.a_top 3 := by omega
    have hW4_notT : layerW F 4 ≤ ctx.Δ + layerW F' 4 := by
      have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
        (K_star := ctx.K_star) (X := ctx.X) (h := 4) (u := 3) (v := 2) (y := ctx.Δ)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← hΔ_card]; exact sub3_delta_mem_achievable ctx.K_star ctx.X)
        (by omega) (by rw [ctx.hcb2, hΔ_card]; omega)
      rw [hΔ_card, ← hS'_def, ← hF'_def, ctx.hcb2, Nat.add_sub_cancel] at hd
      omega
    have h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra hle3; push Not at hle3
      apply hLFp; rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]; omega
    have hW3_2w : layerW F 3 ≤ 2 * ctx.w - 1 := by
      have hcases3 := hd4_cases 3 le_rfl
      rcases hcases3 with h3A | ⟨x₃, _, _, hmem₃, hcb3_pos, hW3_ub⟩ |
          ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
      · exfalso
        have h3m1' : (3 : ℕ) - 1 = 2 := rfl
        rw [h3m1'] at h3A
        have h3A' : layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 := by
          rcases le_max_iff.mp h3A with h | h <;> omega
        have hc1b : countGe ctx.b_top 1 = ctx.b_top.length := ns_countGe_one_eq_length ctx.hb_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := countGe ctx.a_top 3) (B := ctx.b_top.length) (by omega) (by omega)
          (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 3) (v := 1) (y := y)
              (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1b] at hd; omega)
        rw [← hw_eq] at htr; omega
      · have hmem₃' : (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
          hF_def ▸ hmem₃
        have ha3_val := (hF_val _ hmem₃).1
        have hc1a3 : countGe (ctx.n.drop x₃) 1 = (ctx.n.drop x₃).length := ns_countGe_one_eq_length ha3_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := (ctx.n.drop x₃).length) (B := countGe (ctx.m.drop (ctx.d - x₃)) 3)
          (isValidSeq_length_pos ha3_val) hcb3_pos (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₃'
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
              (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a3]; exact hya) hyb
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1a3] at hd; omega)
        rw [← hw_eq] at htr; omega
      · omega
    have hc3_n' : countGe ctx.a_top 3 + ctx.x₀ = countGe ctx.n 3 := by omega
    have hnt3_ge : ctx.x₀ + ctx.r + (countGe ctx.a_top 3 - ctx.r - q3) ≤ exactRemQKCount ctx.n ctx.w 0 0 3 := by
      have hhd : 3 ≤ ctx.n.headD 0 := d4_le_headD_of_countGe_pos ctx.hn (by omega : 1 ≤ countGe ctx.n 3)
      have hs := exactRemQKCount_ge_sub ctx.n ctx.w 0 0 (v := 3) (j := 3) le_rfl hhd
      simp only [Nat.not_le.mpr (by decide : 0 < 3), ↓reduceIte, Nat.sub_zero] at hs
      rw [← hq3_def, Nat.min_eq_right (by omega : q3 ≤ ctx.w)] at hs
      omega
    have hcg_nt3 : countGe nt 3 = exactRemQKCount ctx.n ctx.w 0 0 3 := by
      rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 (by decide)
    have hFred_W3 : (countGe ctx.a_top 3 - ctx.r - q3) + ctx.b_top.length - 1 ≤ layerW F_red 3 := by
      have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
        (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl rfl (by rw [hcg_nt3]; omega) (by omega)
      rw [← hFred_def, hcg_nt3] at hge; omega
    have hFred_W4 : countGe ctx.a_top 3 - ctx.r - q3 ≤ layerW F_red 4 := by
      have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
        (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) rfl (by rw [hcg_nt3]; omega) (by omega)
      rw [← hFred_def, hcg_nt3] at hge; omega
    have hgoal_red : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
        4 * ctx.Δ + 2 + ∑ h ∈ Finset.Icc 1 4, layerW F_red h := by
      rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]; omega
    have hcl := close_by_remRed (D := 4) (L_bound := targetLFam F) (α := 1) (need := 1)
      ctx.hn ctx.hm ctx.hS ctx.hG hIH_le (Ks := [ctx.K_star]) (List.nodup_singleton _)
      hcomp_small (List.mem_singleton_self _) ctx.X he_tot_list
      (fun F_sub hFs hle hArr => hFsub_lt F_sub hFs (fun h hh => hF_def ▸ hle h hh) hArr)
      (by rw [hb0_4, ← hw_eq]; exact hnt_pos)
      (by
        subst hF_def; subst hFred_def; subst hnt_def; subst hS_rest_def
        simp only [List.erase_cons_head, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, zero_add, hb0_4, hΔ_card, ← hr_eq, ← hw_eq]
        exact hgoal_red)
    subst hF_def; exact hcl
  · -- Case 4B (`(1, 4)` at `x₄ > x₀`): impossible by `sub2_d4_no_u1_v4`!
    exact absurd (le_trans hW4_gt hW4_ub)
      (sub2_d4_no_u1_v4 ctx hD4 (hF_def ▸ hmem₄) hcb4_pos)
  · -- Case 4C (`(2, 3)` at `x₄ > x₀`):
    have hu₄_eq : u₄ = 2 := by omega
    have hv₄_eq : v₄ = 3 := by omega
    subst hu₄_eq; subst hv₄_eq
    have hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
      hF_def ▸ hmem₄
    obtain ⟨a_4, ha4_def⟩ : ∃ a_4, a_4 = ctx.n.drop x₄ := ⟨_, rfl⟩
    obtain ⟨b_4, hb4_def⟩ : ∃ b_4, b_4 = ctx.m.drop (ctx.d - x₄) := ⟨_, rfl⟩
    have ha4_val : IsValidSeq a_4 := ha4_def ▸ (hF_val _ hmem₄).1
    have hb4_val : IsValidSeq b_4 := hb4_def ▸ (hF_val _ hmem₄).2
    have hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4) :=
      ha4_def ▸ hb4_def ▸ ctx.hG _ hmem₄'
    obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = countGe a_4 2 := ⟨_, rfl⟩
    obtain ⟨b3, hb3_def⟩ : ∃ b3, b3 = countGe b_4 3 := ⟨_, rfl⟩
    rw [← ha4_def, ← hx2_def] at hca₄_pos hW4_ub
    rw [← hb4_def, ← hb3_def] at hcb₄_pos hW4_ub
    have hx4_le := ctx.hS x₄ hx₄S
    obtain ⟨hant1, hant2, hant3, hant4⟩ := shiftFam_gt_x0_antitone ctx.hn ctx.hm
      hx₀_le hx4_le hlt₄ ctx.ha_eq ctx.hb_eq ctx.hb_val ctx.hb2 ctx.hcb2
      (ha4_def ▸ isValidSeq_length_pos ha4_val)
    rw [← ha4_def] at hant3
    rw [← hb4_def] at hant1 hant2 hant4
    have hb3_le_diff : b3 ≤ x₄ - ctx.x₀ := hb3_def ▸ hant2 3 le_rfl
    have hx2_n : x2 + x₄ = countGe ctx.n 2 := by
      have h1 : x2 = countGe ctx.n 2 - x₄ := by
        rw [hx2_def, ha4_def]; exact ns_countGe_drop_antitone ctx.hn.2.2 x₄ 2
      omega
    have hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2 := by omega
    obtain ⟨α₀, β₀, hsum0, hone, hW4_le_tau⟩ :=
      sub2_d4_case4C_W4_tau ctx hb0_4 hsmall hKcard hHdeg4 F S' F' hS'_def hF'_def hF'_val hArr_F'
        q2 q3 hq2_def hq3_def hq3_mul hW4_gt hmem₄' a_4 b_4 ha4_def hb4_def ha4_val hb4_val hArr4
        x2 b3 hx2_def hb3_def hca₄_pos hcb₄_pos hW4_ub
    have h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra hle3; push Not at hle3
      exact htop3 ⟨α₀, β₀, hsum0, hone, hle3, hW4_le_tau⟩
    have hc2_lt_W3 : countGe ctx.a_top 2 < layerW F 3 := by omega
    have h3_cases :
        (ctx.r + 2 ≤ countGe ctx.a_top 3 ∧ countGe ctx.a_top 3 ≤ ctx.w ∧
          ctx.r + 2 ≤ ctx.b_top.length ∧ ctx.b_top.length ≤ ctx.w ∧
          layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1) ∨
        (∃ x₃ ∈ ctx.S, ctx.x₀ < x₃ ∧ (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ F ∧
          ctx.r + 2 ≤ (ctx.n.drop x₃).length ∧ (ctx.n.drop x₃).length ≤ ctx.w ∧
          ctx.r + 2 ≤ countGe (ctx.m.drop (ctx.d - x₃)) 3 ∧ countGe (ctx.m.drop (ctx.d - x₃)) 3 ≤ ctx.w ∧
          layerW F 3 ≤ (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1) := by
      have hcases3 := hd4_cases 3 le_rfl
      rcases hcases3 with h3A | ⟨x₃, hx₃S, hlt₃, hmem₃, hcb3_pos, hW3_ub⟩ |
          ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
      · left
        have h3m1' : (3 : ℕ) - 1 = 2 := rfl
        rw [h3m1'] at h3A
        have hW3_ub : layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 := by
          rcases le_max_iff.mp h3A with h | h <;> omega
        have hc1b : countGe ctx.b_top 1 = ctx.b_top.length := ns_countGe_one_eq_length ctx.hb_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := countGe ctx.a_top 3) (B := ctx.b_top.length) (by omega) (by omega)
          (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 3) (v := 1) (y := y)
              (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1b] at hd; omega)
        rw [← hw_eq, ← hr_eq] at htr
        exact ⟨by omega, htr.2.1, by omega, htr.2.2.2, hW3_ub⟩
      · right
        have hmem₃' : (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
          hF_def ▸ hmem₃
        have ha3_val := (hF_val _ hmem₃).1
        have hc1a3 : countGe (ctx.n.drop x₃) 1 = (ctx.n.drop x₃).length := ns_countGe_one_eq_length ha3_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := (ctx.n.drop x₃).length) (B := countGe (ctx.m.drop (ctx.d - x₃)) 3)
          (isValidSeq_length_pos ha3_val) hcb3_pos (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₃'
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
              (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a3]; exact hya) hyb
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1a3] at hd; omega)
        rw [← hw_eq, ← hr_eq] at htr
        exact ⟨x₃, hx₃S, hlt₃, hmem₃, by omega, htr.2.1, by omega, htr.2.2.2, hW3_ub⟩
      · omega
    have hW3_2w : layerW F 3 ≤ 2 * ctx.w - 1 := by
      rcases h3_cases with ⟨_, hc3w, _, htw, hub⟩ | ⟨_, _, _, _, _, haw, _, hbw, hub⟩ <;> omega
    by_cases hb3_gt : ctx.r + q3 < b3
    · exact sub2_d4_close_4C_blue ctx hb0_4 hcomp_small F hF_def hIH_le he_tot_list hFsub_lt
        S_rest hS_rest_def hS_rest_le q2 q3 hq2_def hq3_def hq2_mul hq3_mul
        hW1_eq hW2_eq hW3_2w hW4_gt hx₄S hx4_le a_4 b_4 ha4_def hb4_def ha4_val hb4_val
        x2 b3 hb3_def hca₄_pos hW4_ub hant1 hant3 hant4 hx2_n hx2_add_diff hb3_gt
    · exact sub2_d4_close_4C_red ctx hb0_4 hKcard hsmall hHdeg4 he_tot4 F hF_def S' hS'_def hS'
        F' hF'_def hArr_F' hF'_lt h1_notT h2_notT' hIH_le hFsub_lt S_rest hS_rest_def hS_rest_le hz0_mem
        q2 q3 hq3_def hq2_mul hq3_mul hx₀_le hb_len_m hc3_n nt hnt_def hnt_pos hnt_val F_red hFred_def
        hFred_W1 hFred_W2 hFred_W3_c2 hW2_eq h3_in_T hW4_gt hsum0 hone hW4_le_tau hx4_le hmem₄'
        a_4 b_4 ha4_def hb4_def ha4_val hb4_val hArr4 x2 b3 hx2_def hb3_def hcb₄_pos hW4_ub
        hant3 hb3_le_diff hx2_add_diff (by omega) h3_cases

end Erdos561
