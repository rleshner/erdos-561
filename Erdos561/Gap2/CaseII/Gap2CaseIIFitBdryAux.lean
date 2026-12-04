module

public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelCore
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma list_sum_eq_len_add_excessSum {l : List ℕ} (hl : IsValidSeq l) :
    l.sum = l.length + excessSum l := by
  unfold excessSum
  have h1 : l.sum = ∑ r : Fin l.length, l[r] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.sum_ofFn]; rfl
  rw [h1]
  have h2 : ∑ r : Fin l.length, l[r] = ∑ r : Fin l.length, (1 + (l[r] - 1)) :=
    Finset.sum_congr rfl (fun r _ => by
      have hr : 1 ≤ l[r] := hl.2.1 _ (List.getElem_mem r.isLt)
      omega)
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]

lemma sum_Icc_countGe_eq_sum {l : List ℕ} (hl : IsValidSeq l) {M : ℕ}
    (hM1 : 1 ≤ M) (hle : ∀ x ∈ l, x ≤ M) :
    ∑ u ∈ Finset.Icc 1 M, countGe l u = l.sum := by
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), ns_countGe_one_eq_length hl,
      ← excessAbove_eq_sum_countGe l 1 M hle, excessAbove_one_eq_excessSum,
      list_sum_eq_len_add_excessSum hl]

private lemma card_stars_hitting_set_le' {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (J : Finset (Fin l.length)) (S : Finset (Fin N))
    (hhit : ∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ S) : J.card ≤ S.card := by
  let f : Fin l.length → Fin N := fun i =>
    if hi : i ∈ J then c ⟨i, (hhit i hi).choose⟩ else ⟨0, hN⟩
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
  · have hi' : i ∈ J := Finset.mem_coe.mp hi
    simp only [f, dif_pos hi']; exact (hhit i hi').choose_spec
  · have hi₁' : i₁ ∈ J := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ J := Finset.mem_coe.mp hi₂
    simp only [f, dif_pos hi₁', dif_pos hi₂'] at heq
    exact (Sigma.mk.inj (c.injective heq)).1

private lemma card_stars_using_Ks_le' {N : ℕ} {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (Ks_sub : Finset (Finset (Fin N))) :
    (Finset.univ.filter (fun i : Fin l.length =>
      ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, K.card / 2 := by
  set J := Finset.univ.filter (fun i : Fin l.length =>
    ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have hsub : J ⊆ Ks_sub.biUnion (fun K => Finset.univ.filter (fun i : Fin l.length =>
      ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, j, h0, hj⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h0, hj⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum (fun K _ => ?_)
  set J_K := Finset.univ.filter (fun i : Fin l.length => ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have h2 : 2 * J_K.card ≤ K.card := by
    let g : Fin l.length → Finset (Fin N) := fun i =>
      if hi : i ∈ J_K then {c ⟨i, 0⟩, c ⟨i, (Finset.mem_filter.mp hi).2.choose.succ⟩} else ∅
    have hdisj : (J_K : Set (Fin l.length)).PairwiseDisjoint g := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi₁' : i₁ ∈ J_K := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ J_K := Finset.mem_coe.mp hi₂
      change Disjoint (g i₁) (g i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, dif_pos hi₁', dif_pos hi₂', Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hne (Sigma.mk.inj (c.injective h)).1
    have hcard_g : ∀ i ∈ J_K, (g i).card = 2 := fun i hi => by
      simp only [g, dif_pos hi]
      rw [Finset.card_pair]
      intro heq
      exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2).symm
    have hbiU : J_K.biUnion g ⊆ K := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [g, dif_pos hi, Finset.mem_insert, Finset.mem_singleton] at hxi
      have hsp := (Finset.mem_filter.mp hi).2.choose_spec
      rcases hxi with rfl | rfl <;> [exact hsp.1; exact hsp.2]
    have hc := Finset.card_le_card hbiU
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_g,
        Finset.sum_const, smul_eq_mul, mul_comm] at hc
    exact hc
  omega

private lemma ctx_N_pos' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : 0 < ctx.N := by
  have h1 := w.hK_card
  have h2 : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
  omega

private lemma sum_drop_le_sum_subset {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {W : ℕ}
    {J_sub : Finset (Fin l.length)} (hJ_card : J_sub.card = (l.drop W).length) :
    (l.drop W).sum ≤ ∑ i ∈ J_sub, l[i] := by
  by_cases hlen0 : (l.drop W).length = 0
  · have hnil : l.drop W = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil]; simp
  let e : Fin (l.drop W).length ↪o Fin l.length := J_sub.orderEmbOfFin hJ_card
  have he_le : ∀ r : Fin (l.drop W).length, (e r).val ≤ W + r.val := by
    intro r
    have hstep : ∀ d : ℕ, ∀ (q : Fin (l.drop W).length), r.val + d = q.val → (e r).val + d ≤ (e q).val := by
      intro d; induction d with
      | zero => intro q hq; have : r = q := Fin.ext (by omega); subst this; simp
      | succ d ih =>
        intro q hq
        let q' : Fin (l.drop W).length := ⟨r.val + d, by omega⟩
        have h1 := ih q' rfl
        have h2 : (e q').val < (e q).val := e.strictMono (show q' < q by simp [Fin.lt_def, q']; omega)
        omega
    let q_last : Fin (l.drop W).length := ⟨(l.drop W).length - 1, by omega⟩
    have hst := hstep ((l.drop W).length - 1 - r.val) q_last (by dsimp [q_last]; omega)
    have hlt := (e q_last).isLt
    have hlen : (l.drop W).length = l.length - W := List.length_drop ..
    omega
  have hdrop_sum : (l.drop W).sum = ∑ r : Fin (l.drop W).length, (l.drop W)[r] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l.drop W)]
    rw [List.sum_ofFn]; rfl
  rw [hdrop_sum]
  have hJ_sum : ∑ i ∈ J_sub, l[i] = ∑ r : Fin (l.drop W).length, l[e r] := by
    have himg : Finset.univ.image e = J_sub := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem J_sub hJ_card r, fun hi => by
        have := Finset.range_orderEmbOfFin J_sub hJ_card
        have hm : i ∈ Set.range e := by rw [this]; exact hi
        exact hm⟩
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  rw [hJ_sum]
  refine Finset.sum_le_sum (fun r _ => ?_)
  have hltWr : W + r.val < l.length := by
    have h1 := r.isLt; have h2 : (l.drop W).length = l.length - W := List.length_drop ..; omega
  have hget : (l.drop W)[r] = l[W + r.val]'hltWr := by simp
  rw [hget]
  by_cases heq : (e r).val = W + r.val
  · exact le_of_eq (by congr 1; exact heq.symm)
  · exact List.pairwise_iff_getElem.mp hl (e r).val (W + r.val) (e r).isLt hltWr (by have := he_le r; omega)

/-! ### 1. `countGe w.b' h ≤ w.w_star` for Every Non-ZO Boundary Layer -/

lemma fitBdry_countGe_le_wstar_of_not_ZO {ctx : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness ctx h₀)
    (hh2 : 2 ≤ h) (hnotZO : ¬ IsZOCovered ctx h)
    (hWh : layerW ctx.F h ≤ ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length))) :
    countGe w.b' h ≤ w.w_star := by
  by_contra hgt; push Not at hgt
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha_eq hb_eq
  have hx₀d := ctx.hS x₀ hx₀S
  have hW₁_mem : w.W₁ ∈ achievableSet ctx.Ks ctx.X :=
    mem_achievableSet_iff.mpr ⟨w.Ks₁, Finset.Subset.trans w.hKs₁ (Finset.erase_subset ..), 0, Nat.zero_le _, by
      simp [TrappedWitness.W₁]⟩
  have hzx : x₀ + w.W₁ ∈ ctx.S' := mem_finsetAdd_iff.mpr ⟨x₀, hx₀S, w.W₁, hW₁_mem, rfl⟩
  have hsumΔ := w.hsumΔ
  have hrem : ctx.d + ctx.Δ - (x₀ + w.W₁) = (ctx.d - x₀) + (w.W₂ + ctx.X.card + w.w_star) := by
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star]; omega
  set a1 := dropSeqIter (ctx.n.drop (x₀ + w.W₁)) c₀
  set b1 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - (x₀ + w.W₁))) (ctx.k - c₀)
  have hca1 : countGe a1 1 = w.a'.length := by
    dsimp only [a1]
    rw [caseII_countGe_dropSeqIter _ c₀ 1 le_rfl, ns_countGe_drop_antitone ctx.hn.2.2]
    have h2 : w.a'.length = countGe (w.a.drop w.W₁) 1 := (ns_countGe_one_eq_length w.ha').symm
    rw [h2, ha_eq, ns_countGe_drop_antitone (by rw [← ha_eq]; exact w.ha.2.2),
        caseII_countGe_dropSeqIter _ c₀ 1 le_rfl, ns_countGe_drop_antitone ctx.hn.2.2]
    omega
  have hcb1 : countGe b1 h = countGe w.b' h - w.w_star := by
    dsimp only [b1, TrappedWitness.b']
    rw [hrem, caseII_countGe_dropSeqIter _ (ctx.k - c₀) h (by omega), ns_countGe_drop_antitone ctx.hm.2.2,
        hb_eq, ns_countGe_drop_antitone (by rw [← hb_eq]; exact w.hb.2.2),
        caseII_countGe_dropSeqIter _ (ctx.k - c₀) h (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
    omega
  have ha1_ne : a1 ≠ [] := fun hnil => by
    have h0 : countGe a1 1 = 0 := by rw [hnil]; simp [countGe]
    have := isValidSeq_length_pos w.ha'; omega
  have hb1_ne : b1 ≠ [] := fun hnil => by
    have h0 : countGe b1 h = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmem : (a1, b1) ∈ ctx.F' := by
    rw [CaseIICtx.F', mem_shiftFam_iff]
    exact ⟨⟨ha1_ne, hb1_ne⟩, x₀ + w.W₁, hzx, c₀, hc₀, rfl, rfl⟩
  have htau := tauAB_ge_of_arrows (ctx.hH_arr (a1, b1) hmem) (u := 1) (v := h)
    le_rfl (by omega) (by rw [hca1]; exact isValidSeq_length_pos w.ha') (by rw [hcb1]; omega)
  rw [hca1, hcb1] at htau
  simp only [Nat.sub_self] at htau
  exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by
    have := isValidSeq_length_pos w.ha'; omega⟩

/-! ### 2. `bothFit` Edge Bounds (`left` and `right`) -/

theorem fitBdry_bothFit_edge_bound_left {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) :
    w.a'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + ctx.H.edgeSet.ncard := by
  have hsumA : w.a'.sum + w.a'.length = excessSum w.a' + 2 * w.a'.length := by
    have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := w.a'.sum + w.a'.length - 1) (by omega)
  let R : SimpleGraph (Fin ctx.N) :=
    { Adj := fun u v => ctx.G.Adj u v ∧
        ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ (u ∈ U_R ∧ v ∈ U_R))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr ⟨hv, hu⟩⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩ }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le' cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR : w.a'.length ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    let V_i : Fin w.a.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.a[i] + 1))).image (fun j => cR ⟨i, j⟩)
    have hV_sub : J_R.biUnion V_i ⊆ U_R := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
          cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.a[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
          cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨_, hl⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_R : Set (Fin w.a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_R, (V_i i).card = w.a[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.a[i] + 1) => cR ⟨i, j⟩) := fun _ _ heq =>
        eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i ∈ J_R, (w.a[i] + 1) ≤ U_R.card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    obtain ⟨J_sub, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJR
    have hge_drop : w.a'.sum ≤ ∑ i ∈ J_sub, w.a[i] := sum_drop_le_sum_subset w.ha.2.2 hJ_card
    have hsum_sub : w.a'.sum + w.a'.length ≤ ∑ i ∈ J_sub, (w.a[i] + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hJ_card, smul_eq_mul, mul_one]; omega
    have hsub_le : ∑ i ∈ J_sub, (w.a[i] + 1) ≤ ∑ i ∈ J_R, (w.a[i] + 1) :=
      Finset.sum_le_sum_of_subset hJ_sub
    omega
  obtain ⟨cB⟩ : (starForestL w.b).IsContained (ctx.G \ R) := by
    rcases w.hArr R hR_le with hR | hB
    · exact absurd hR hnoR
    · exact hB
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_good := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le' (ctx_N_pos' w) cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le' cB Ks₂
  have hJgood_ge : w.b'.length ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le J_X J_K2
    have hlen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    dsimp only [J_good]; omega
  let J_KU := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ w.K_star \ U_R)
  let J_H := J_good \ J_KU
  have hJKU_le : J_KU.card ≤ (w.K_star \ U_R).card :=
    card_stars_hitting_set_le' (ctx_N_pos' w) cB J_KU (w.K_star \ U_R) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH_le : J_H.card ≤ ctx.H.edgeSet.ncard := by
    let f : Fin w.b.length → Sym2 (Fin ctx.N) := fun i =>
      s(cB ⟨i, 0⟩, cB ⟨i, (⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩ : Fin w.b[i]).succ⟩)
    have hinj : Set.InjOn f (J_H : Set (Fin w.b.length)) := by
      intro i₁ _ i₂ _ heq; dsimp only [f] at heq
      have hm : cB ⟨i₁, 0⟩ ∈ s(cB ⟨i₂, 0⟩, cB ⟨i₂, (⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩ : Fin w.b[i₂]).succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact congrArg Sigma.fst (cB.injective h)
    have hsub : J_H.image f ⊆ ctx.H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [mem_edgeFinset]
      have hi_g := (Finset.mem_sdiff.mp hi).1
      let l0 : Fin w.b[i] := ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
        cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l0)
      have h0nX : cB ⟨i, 0⟩ ∉ ctx.X := fun hx =>
        (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
      have hlnX : cB ⟨i, l0.succ⟩ ∉ ctx.X := fun hx =>
        (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hx⟩))
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hK h => ?_⟩, h0nX, hlnX⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        have h0U : cB ⟨i, 0⟩ ∈ U_R := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, 0, Finset.mem_sdiff.mpr ⟨h.1, hno⟩⟩)
        have hlU : cB ⟨i, l0.succ⟩ ∈ U_R := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, l0.succ, Finset.mem_sdiff.mpr ⟨h.2, hno⟩⟩)
        exact hBadj.2 ⟨hBadj.1, Or.inr ⟨h0U, hlU⟩⟩
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hK⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h.1, h.2⟩⟩
        · exact (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l0, h.1, h.2⟩))
    rw [← Finset.card_image_of_injOn hinj]
    have hc := Finset.card_le_card hsub
    have hnc : ctx.H.edgeFinset.card = ctx.H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hUR_sub
  have hsplit : J_H.card + J_KU.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ w.K_star \ U_R) J_good)
  omega

theorem fitBdry_bothFit_edge_bound_right {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    w.b'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + ctx.H.edgeSet.ncard := by
  have hsumB : w.b'.sum + w.b'.length = excessSum w.b' + 2 * w.b'.length := by
    have := list_sum_eq_len_add_excessSum w.hb'; omega
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  obtain ⟨U_B, hUB_sub, hUB_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := w.b'.sum + w.b'.length - 1) (by omega)
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let B : SimpleGraph (Fin ctx.N) :=
    { Adj := fun u v => ctx.G.Adj u v ∧
        ((∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ ctx.X ∨ v ∈ ctx.X) ∨ (u ∈ U_B ∧ v ∈ U_B))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | hX | ⟨hu, hv⟩
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr (Or.inl hX.symm)
        · exact Or.inr (Or.inr ⟨hv, hu⟩)⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩ }
  have hB_le : B ≤ ctx.G := fun _ _ h => h.1
  have hnoB : ¬ (starForestL w.b).IsContained B := by
    rintro ⟨cB⟩
    let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
      ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
    let J_X := Finset.univ.filter (fun i : Fin w.b.length =>
      ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
    have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le' cB Ks₂
    have hJX : J_X.card ≤ ctx.X.card :=
      card_stars_hitting_set_le' (ctx_N_pos' w) cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
    let J_B := Finset.univ \ (J_K2 ∪ J_X)
    have hJB : w.b'.length ≤ J_B.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_K2 ∪ J_X))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hu := Finset.card_union_le J_K2 J_X
      have hlen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
      dsimp only [J_B]; omega
    let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun j => cB ⟨i, j⟩)
    have hV_sub : J_B.biUnion V_i ⊆ U_B := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.b[i] := ⟨0, hpos⟩
        have hadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
          cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l0)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | (h0 | hl) | ⟨h0, _⟩
        · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.b[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
          cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | (h0 | hl) | ⟨_, hl⟩
        · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_B : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_B, (V_i i).card = w.b[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.b[i] + 1) => cB ⟨i, j⟩) := fun _ _ heq =>
        eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i ∈ J_B, (w.b[i] + 1) ≤ U_B.card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    obtain ⟨J_sub, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJB
    have hge_drop : w.b'.sum ≤ ∑ i ∈ J_sub, w.b[i] := sum_drop_le_sum_subset w.hb.2.2 hJ_card
    have hsum_sub : w.b'.sum + w.b'.length ≤ ∑ i ∈ J_sub, (w.b[i] + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hJ_card, smul_eq_mul, mul_one]; omega
    have hsub_le : ∑ i ∈ J_sub, (w.b[i] + 1) ≤ ∑ i ∈ J_B, (w.b[i] + 1) :=
      Finset.sum_le_sum_of_subset hJ_sub
    omega
  obtain ⟨cR⟩ : (starForestL w.a).IsContained (ctx.G \ B) := by
    rcases (arrows_symm w.hArr) B hB_le with hB | hR
    · exact absurd hB hnoB
    · exact hR
  let J_K1 := Finset.univ.filter (fun i : Fin w.a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  let J_good := Finset.univ \ J_K1
  have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le' cR w.Ks₁
  have hJgood_ge : w.a'.length ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K1)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hlen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    dsimp only [J_good]; omega
  let J_KU := J_good.filter (fun i => ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ w.K_star \ U_B)
  let J_H := J_good \ J_KU
  have hJKU_le : J_KU.card ≤ (w.K_star \ U_B).card :=
    card_stars_hitting_set_le' (ctx_N_pos' w) cR J_KU (w.K_star \ U_B) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH_le : J_H.card ≤ ctx.H.edgeSet.ncard := by
    let f : Fin w.a.length → Sym2 (Fin ctx.N) := fun i =>
      s(cR ⟨i, 0⟩, cR ⟨i, (⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩ : Fin w.a[i]).succ⟩)
    have hinj : Set.InjOn f (J_H : Set (Fin w.a.length)) := by
      intro i₁ _ i₂ _ heq; dsimp only [f] at heq
      have hm : cR ⟨i₁, 0⟩ ∈ s(cR ⟨i₂, 0⟩, cR ⟨i₂, (⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩ : Fin w.a[i₂]).succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact congrArg Sigma.fst (cR.injective h)
    have hsub : J_H.image f ⊆ ctx.H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [mem_edgeFinset]
      have hi_g := (Finset.mem_sdiff.mp hi).1
      let l0 : Fin w.a[i] := ⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩
      have hRadj : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
      have h0nX : cR ⟨i, 0⟩ ∉ ctx.X := fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inl hx))⟩
      have hlnX : cR ⟨i, l0.succ⟩ ∉ ctx.X := fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inr hx))⟩
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hRadj.1, fun K hK h => ?_⟩, h0nX, hlnX⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        have h0U : cR ⟨i, 0⟩ ∈ U_B := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, 0, Finset.mem_sdiff.mpr ⟨h.1, hno⟩⟩)
        have hlU : cR ⟨i, l0.succ⟩ ∈ U_B := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, l0.succ, Finset.mem_sdiff.mpr ⟨h.2, hno⟩⟩)
        exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr ⟨h0U, hlU⟩)⟩
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hK⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, h1, l0, h.1, h.2⟩)
        · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h.1, h.2⟩⟩
    rw [← Finset.card_image_of_injOn hinj]
    have hc := Finset.card_le_card hsub
    have hnc : ctx.H.edgeFinset.card = ctx.H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hUB_sub
  have hsplit : J_H.card + J_KU.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i => ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ w.K_star \ U_B) J_good)
  omega

end Erdos561
