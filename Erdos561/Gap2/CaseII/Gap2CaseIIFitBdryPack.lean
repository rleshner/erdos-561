module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryAux
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryDom

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma countGe_tail_sum_eq {l : List ℕ} (hl : IsValidSeq l) {D : ℕ} (hD2 : 2 ≤ D)
    (hle : ∀ x ∈ l, x ≤ D) :
    3 * countGe l 2 + ∑ h ∈ Finset.Icc 3 D, countGe l h =
      ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => 2 ≤ l[i]), (l[i] + 1) := by
  have hsum_all : ∑ h ∈ Finset.Icc 1 D, countGe l h = l.sum :=
    sum_Icc_countGe_eq_sum hl (by omega) hle
  have hsplit1 : ∑ h ∈ Finset.Icc 1 D, countGe l h = countGe l 1 + ∑ h ∈ Finset.Icc 2 D, countGe l h := by
    have : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
  have hsplit2 : ∑ h ∈ Finset.Icc 2 D, countGe l h = countGe l 2 + ∑ h ∈ Finset.Icc 3 D, countGe l h := by
    have : Finset.Icc 2 D = insert 2 (Finset.Icc 3 D) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
  have h1 : countGe l 1 = l.length := ns_countGe_one_eq_length hl
  have hfin : l.sum = ∑ i : Fin l.length, l[i] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.sum_ofFn]; rfl
  let J2 := Finset.univ.filter (fun i : Fin l.length => 2 ≤ l[i])
  have hJ2_card : J2.card = countGe l 2 := (countGe_eq_card_fin l 2).symm
  have hsum_split : ∑ i : Fin l.length, l[i] = (∑ i ∈ J2, l[i]) + ∑ i ∈ Finset.univ \ J2, l[i] := by
    have := Finset.sum_sdiff (f := fun i : Fin l.length => l[i]) (Finset.subset_univ J2); omega
  have hones : ∑ i ∈ Finset.univ \ J2, l[i] = (Finset.univ \ J2).card := by
    rw [Finset.sum_congr rfl (fun i hi => by
      have h1' : 1 ≤ l[i] := hl.2.1 _ (List.getElem_mem i.isLt)
      have hlt : ¬ (2 ≤ l[i]) := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      show l[i] = 1; omega), Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_sp : (Finset.univ \ J2).card + J2.card = l.length := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J2)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hrhs : ∑ i ∈ J2, (l[i] + 1) = (∑ i ∈ J2, l[i]) + J2.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  change _ = ∑ i ∈ J2, (l[i] + 1)
  omega

/-- Every element of every pair `(a, b) ∈ ctx.F` is `≤ ctx.D` (since `∀ v, ctx.G.degree v ≤ ctx.D`). -/
theorem caseII_seq_le_D (ctx : CaseIICtx) {a b : List ℕ} (hmem : (a, b) ∈ ctx.F) :
    (∀ x ∈ a, x ≤ ctx.D) ∧ (∀ y ∈ b, y ≤ ctx.D) := by
  have hArr := ctx.hG (a, b) hmem
  have hval := ctx.hF_val (a, b) hmem
  constructor
  · intro x hx; by_contra hgt; push Not at hgt
    rcases hArr ctx.G le_rfl with ⟨cR⟩ | ⟨cB⟩
    · rcases cR with ⟨cR⟩
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      let L := (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => cR ⟨⟨i, hi⟩, l.succ⟩)
      have hL_card : a[i] = L.card := by
        have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨⟨i, hi⟩, l.succ⟩) := fun l₁ l₂ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cR.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hL_sub : L ⊆ ctx.G.neighborFinset (cR ⟨⟨i, hi⟩, 0⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        exact cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hle := Finset.card_le_card hL_sub
      rw [ctx.G.card_neighborFinset_eq_degree] at hle
      have := ctx.hdegG (cR ⟨⟨i, hi⟩, 0⟩); omega
    · rcases cB with ⟨cB⟩
      have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hval.2.1
      have h0_pos : 0 < b[0] := hval.2.2.1 _ (List.getElem_mem hb_pos)
      have hadj : (ctx.G \ ctx.G).Adj (cB ⟨⟨0, hb_pos⟩, 0⟩) (cB ⟨⟨0, hb_pos⟩, (⟨0, h0_pos⟩ : Fin b[0]).succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hadj.2 hadj.1
  · intro y hy; by_contra hgt; push Not at hgt
    rcases hArr ⊥ bot_le with ⟨cR⟩ | ⟨cB⟩
    · rcases cR with ⟨cR⟩
      have ha_pos : 0 < a.length := List.length_pos_of_ne_nil hval.1.1
      have h0_pos : 0 < a[0] := hval.1.2.1 _ (List.getElem_mem ha_pos)
      have hadj : (⊥ : SimpleGraph (Fin ctx.N)).Adj (cR ⟨⟨0, ha_pos⟩, 0⟩) (cR ⟨⟨0, ha_pos⟩, (⟨0, h0_pos⟩ : Fin a[0]).succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hadj
    · rcases cB with ⟨cB⟩
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      let L := (Finset.univ : Finset (Fin b[i])).image (fun l : Fin b[i] => cB ⟨⟨i, hi⟩, l.succ⟩)
      have hL_card : b[i] = L.card := by
        have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨⟨i, hi⟩, l.succ⟩) := fun l₁ l₂ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hL_sub : L ⊆ ctx.G.neighborFinset (cB ⟨⟨i, hi⟩, 0⟩) := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        exact (cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)).1
      have hle := Finset.card_le_card hL_sub
      rw [ctx.G.card_neighborFinset_eq_degree] at hle
      have := ctx.hdegG (cB ⟨⟨i, hi⟩, 0⟩); omega

/-- Unconditional degree-`≥ 2` vertex packing of `w.b` inside `Ks₂ ∪ (K* \ U_R)` putting `X ∪ U_R`
in Red (ALWAYS valid since `ctx.X.card + 2 ≤ w.a'.length` by `w.hxu_lo`!), splitting off stars
centered outside `Ks₂ ∪ (K* \ U_R)` which are bounded per-layer by `z h` from `peel_deg_gt_1_layers`. -/
theorem fitBdry_deg2_pack_b_uncond {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (b : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G')
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (hs_le : w.a'.length ≤ w.w_star) :
    ∃ (Y_in Y_H : ℕ → ℕ),
      (∀ h ∈ Finset.Icc 2 ctx.D, countGe w.b h = Y_in h + Y_H h) ∧
      (∀ h ∈ Finset.Icc 2 ctx.D, Y_H h ≤ z h) ∧
      (∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → Y_in h₂ ≤ Y_in h₁) ∧
      3 * Y_in 2 + (∑ h ∈ Finset.Icc 3 ctx.D, Y_in h) ≤
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) +
          (w.w_star + 1 + (w.w_star + 1 - w.a'.length) + ctx.X.card + w.b_star) := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  set s := w.a'.length
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have hX_le : ctx.X.card + 2 ≤ s := by
    have h1 := w.hxu_lo
    have h2 : countGe w.a' w.u ≤ s := by
      dsimp only [s]; rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
    dsimp only [TrappedWitness.a', TrappedWitness.W₁] at h2; omega
  set r := s - 1 - ctx.X.card
  have hKcard := w.hK_card
  have hr_le : r ≤ w.K_star.card := by dsimp only [TrappedWitness.w_star] at hs_le; omega
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq hr_le
  let S_vc := ctx.X ∪ U_R
  have hSvc_le : S_vc.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ S_vc ∨ v ∈ S_vc)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl hv)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    have hhit : ∀ i ∈ J_R, ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ S_vc := fun i hi => by
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l0 : Fin w.a[i] := ⟨0, hpos⟩
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      rcases hadj.2 with ⟨K, hK, h0, hl⟩ | h0 | hl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
      · exact ⟨0, h0⟩
      · exact ⟨l0.succ, hl⟩
    have hle := card_stars_hitting_set_le_fb hNpos cR J_R S_vc hhit
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let V_avail : Finset (Fin ctx.N) := Ks₂.biUnion id ∪ (w.K_star \ U_R)
  have hV_avail_card : V_avail.card ≤ (∑ K ∈ Ks₂, K.card) + (w.K_star.card - r) := by
    have h1 := Finset.card_union_le (Ks₂.biUnion id) (w.K_star \ U_R)
    have h2 : (Ks₂.biUnion id).card ≤ ∑ K ∈ Ks₂, K.card := Finset.card_biUnion_le
    have h3 := Finset.card_sdiff_add_card_eq_card hUR_sub
    dsimp only [V_avail]; omega
  let J2 := Finset.univ.filter (fun i : Fin w.b.length => 2 ≤ w.b[i])
  let J2_in := J2.filter (fun i => cB ⟨i, 0⟩ ∈ V_avail)
  let J2_H := J2 \ J2_in
  let Y_in : ℕ → ℕ := fun h => (J2_in.filter (fun i => h ≤ w.b[i])).card
  let Y_H : ℕ → ℕ := fun h => (J2_H.filter (fun i => h ≤ w.b[i])).card
  refine ⟨Y_in, Y_H, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hh2 := (Finset.mem_Icc.mp hh).1
    rw [countGe_eq_card_fin]
    have hdisj : Disjoint (J2_in.filter (fun i => h ≤ w.b[i])) (J2_H.filter (fun i => h ≤ w.b[i])) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, J2, J2_in, J2_H]
    constructor
    · intro hle
      by_cases hV : cB ⟨i, 0⟩ ∈ V_avail
      · exact Or.inl ⟨⟨by omega, hV⟩, hle⟩
      · exact Or.inr ⟨⟨by omega, fun h => hV h.2⟩, hle⟩
    · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h hh
    refine hhit_le_z w.b (ctx.G \ R) cB J2_H (fun i hi l => ?_) (fun i hi => ?_) h hh
    · have hnotV : cB ⟨i, 0⟩ ∉ V_avail := fun hV =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hV⟩)
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have h0notS : cB ⟨i, 0⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inl h)⟩
      have hlnotS : cB ⟨i, l.succ⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr h)⟩
      refine ⟨(delIntEdgesList_adj_iff ..).mpr ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩,
        fun h => h0notS (Finset.mem_union_left _ h), fun h => hlnotS (Finset.mem_union_left _ h)⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0K, fun h => h0notS (Finset.mem_union_right _ h)⟩))
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩
        · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h0K⟩))
    · by_contra hnoZ; push Not at hnoZ
      have hbi2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotV : cB ⟨i, 0⟩ ∉ V_avail := fun hV =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hV⟩)
      let L : Finset (Fin ctx.N) := (Finset.univ : Finset (Fin w.b[i])).image (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩)
      have hL_card : 2 ≤ L.card := by
        have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
      have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        have h0notS : cB ⟨i, 0⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inl h)⟩
        have hlnotS : cB ⟨i, l.succ⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr h)⟩
        refine ⟨⟨(delIntEdgesList_adj_iff ..).mpr ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩,
          fun h => h0notS (Finset.mem_union_left _ h), fun h => hlnotS (Finset.mem_union_left _ h)⟩,
          hnoZ 0, hnoZ l.succ⟩
        by_cases hKe : K = w.K_star
        · subst hKe
          exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0K, fun h => h0notS (Finset.mem_union_right _ h)⟩))
        · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
          by_cases h1 : K ∈ w.Ks₁
          · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩
          · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h0K⟩))
      have hle := Finset.card_le_card hL_sub
      rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
      have := hH₀_deg (cB ⟨i, 0⟩); omega
  · intro h₁ h₂ _ hle
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  · have hsum_J2in : 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (w.b[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (w.b[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, if h ≤ w.b[i] then 1 else 0 := fun h _ => by
          dsimp only [Y_in]; rw [Finset.sum_boole, Nat.cast_id]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hleD : w.b[i] ≤ ctx.D := (caseII_seq_le_D ctx w.hmem).2 _ (List.getElem_mem i.isLt)
        have hge2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ w.b[i]) = Finset.Icc 3 w.b[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      have hY2 : Y_in 2 = J2_in.card := by
        dsimp only [Y_in]; congr 1
        exact Finset.filter_eq_self.mpr (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      rw [hswap, hY2]
      have h3 : 3 * J2_in.card = ∑ _i ∈ J2_in, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
    rw [hsum_J2in]
    let K_blue := insert w.K_star Ks₂
    have hKstar_not_Ks2 : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ V_avail
    let B_i : Fin w.b.length → Finset (Fin ctx.N × Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin w.b[i])).biUnion (fun l =>
        if cB ⟨i, l.succ⟩ ∉ V_avail then {(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)} else ∅)
    have hper_i : ∀ i ∈ J2_in, w.b[i] + 1 ≤ (V_i i).card + (B_i i).card := fun i hi => by
      let allL := (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
      have hall_card : allL.card = w.b[i] + 1 := by
        have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) := fun l₁ l₂ heq =>
          eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsd : (allL \ V_i i).card + (V_i i).card = allL.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := allL) (s₂ := V_avail))
      have hrest : (allL \ V_i i).card ≤ (B_i i).card := by
        refine Finset.card_le_card_of_injOn (fun y => (cB ⟨i, 0⟩, y)) (fun y hy => ?_) (fun _ _ _ _ h => (Prod.mk.inj h).2)
        have hy_m := Finset.mem_coe.mp hy
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hy_m).1 with ⟨t, _, rfl⟩
        have hnotV : cB ⟨i, t⟩ ∉ V_avail := fun hV => (Finset.mem_sdiff.mp hy_m).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy_m).1, hV⟩)
        have htne0 : t ≠ 0 := fun h0 => hnotV (h0 ▸ (Finset.mem_filter.mp hi).2)
        let l : Fin w.b[i] := ⟨t.val - 1, by have := t.isLt; have : t.val ≠ 0 := fun h => htne0 (Fin.ext h); omega⟩
        have hteq : t = l.succ := Fin.ext (by dsimp [l]; have : t.val ≠ 0 := fun h => htne0 (Fin.ext h); omega)
        rw [hteq] at hnotV ⊢
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by rw [if_pos hnotV]; exact Finset.mem_singleton_self _⟩
      omega
    have hsum_V : ∑ i ∈ J2_in, (V_i i).card ≤ V_avail.card := by
      have hd : (J2_in : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
        intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨_, _, heq⟩
        exact hne (congrArg Sigma.fst (cB.injective heq.symm))
      rw [← Finset.card_biUnion hd]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hsum_B : ∑ i ∈ J2_in, (B_i i).card ≤ (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
      let B_all := K_blue.biUnion (fun K => K.biUnion (fun x =>
        ((delIntEdgesList ctx.G ctx.Ks).neighborFinset x).image (fun y => (x, y))))
      have hBall_card : B_all.card ≤ (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
        calc B_all.card
            ≤ ∑ K ∈ K_blue, (K.biUnion (fun x => ((delIntEdgesList ctx.G ctx.Ks).neighborFinset x).image (fun y => (x, y)))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ K ∈ K_blue, ∑ x ∈ K, (((delIntEdgesList ctx.G ctx.Ks).neighborFinset x).image (fun y => (x, y))).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
          _ ≤ ∑ K ∈ K_blue, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x :=
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun x _ => by
                rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]; exact Finset.card_image_le))
          _ ≤ ∑ K ∈ K_blue, bdryDef ctx.G ctx.D K := Finset.sum_le_sum (fun K hK => by
              have hKm : K ∈ ctx.Ks := by
                rcases Finset.mem_insert.mp hK with rfl | hK2
                · exact w.hK
                · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
              exact sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
          _ = (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
              rw [Finset.sum_insert hKstar_not_Ks2, add_comm]; rfl
      have hdisj : (J2_in : Set (Fin w.b.length)).PairwiseDisjoint B_i := by
        intro i₁ _ i₂ _ hne; change Disjoint (B_i i₁) (B_i i₂); rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨l₁, _, hp1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨l₂, _, hp2⟩
        by_cases hc1 : cB ⟨i₁, l₁.succ⟩ ∉ V_avail
        · rw [if_pos hc1] at hp1
          by_cases hc2 : cB ⟨i₂, l₂.succ⟩ ∉ V_avail
          · rw [if_pos hc2] at hp2
            have heq := (Finset.mem_singleton.mp hp1).symm.trans (Finset.mem_singleton.mp hp2)
            exact hne (congrArg Sigma.fst (cB.injective (Prod.mk.inj heq).1))
          · rw [if_neg hc2] at hp2; exact absurd hp2 (Finset.notMem_empty _)
        · rw [if_neg hc1] at hp1; exact absurd hp1 (Finset.notMem_empty _)
      rw [← Finset.card_biUnion hdisj]
      refine le_trans (Finset.card_le_card (Finset.biUnion_subset.mpr (fun i hi p hp => ?_))) hBall_card
      rcases Finset.mem_biUnion.mp hp with ⟨l, _, hpl⟩
      by_cases hnotV : cB ⟨i, l.succ⟩ ∉ V_avail
      · rw [if_pos hnotV] at hpl
        rw [Finset.mem_singleton.mp hpl]
        have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        have h0V := (Finset.mem_filter.mp hi).2
        have h0_K : ∃ K ∈ K_blue, cB ⟨i, 0⟩ ∈ K := by
          rcases Finset.mem_union.mp h0V with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
            exact ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
          · exact ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩
        rcases h0_K with ⟨K0, hK0_blue, h0K0⟩
        have hK0_m : K0 ∈ ctx.Ks := by
          rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
          · exact w.hK
          · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
        have hadj_del : (delIntEdgesList ctx.G ctx.Ks).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
          rw [delIntEdgesList_adj_iff]
          refine ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
          have hKe : K = K0 := by
            by_contra hne
            exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm hK0_m hne) h0K h0K0
          subst hKe
          rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
          · have hlnotU : cB ⟨i, l.succ⟩ ∉ U_R := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
            exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlK, hlnotU⟩))
          · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK2, hlK⟩))
        exact Finset.mem_biUnion.mpr ⟨K0, hK0_blue, Finset.mem_biUnion.mpr ⟨cB ⟨i, 0⟩, h0K0,
          Finset.mem_image.mpr ⟨cB ⟨i, l.succ⟩, (mem_neighborFinset ..).mpr hadj_del, rfl⟩⟩⟩
      · rw [if_neg hnotV] at hpl; exact absurd hpl (Finset.notMem_empty _)
    have hsum_add : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) =
        (∑ K ∈ Ks₂, K.card) + ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := Finset.sum_add_distrib
    have htot : ∑ i ∈ J2_in, (w.b[i] + 1) ≤ (∑ i ∈ J2_in, (V_i i).card) + ∑ i ∈ J2_in, (B_i i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
    change ∑ i ∈ J2_in, (w.b[i] + 1) ≤ (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) +
        (w.w_star + 1 + (w.w_star + 1 - s) + ctx.X.card + w.b_star)
    omega

/-- Pure `w.b'` degree-`≥ 2` vertex packing inside `K* \ U_R` (requires ONLY `Z.card ≤ s - 1` and `s ≤ w*`). -/
theorem fitBdry_deg2_pack_b' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z : Finset (Fin ctx.N)) (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hs_le : w.a'.length ≤ w.w_star) (hZ_le : Z.card ≤ w.a'.length - 1) :
    3 * countGe w.b' 2 + (∑ h ∈ Finset.Icc 3 ctx.D, countGe w.b' h) ≤
      w.w_star + 1 + (w.w_star + 1 - w.a'.length) + w.b_star + Z.card := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  set s := w.a'.length
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  set r := s - 1 - Z.card
  have hKcard := w.hK_card
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (s := w.K_star) (n := r) (by omega)
  let S_vc := Z ∪ U_R
  have hSvc_le : S_vc.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ S_vc ∨ v ∈ S_vc)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl hv)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    have hhit : ∀ i ∈ J_R, ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ S_vc := fun i hi => by
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l0 : Fin w.a[i] := ⟨0, hpos⟩
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      rcases hadj.2 with ⟨K, hK, h0, hl⟩ | h0 | hl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
      · exact ⟨0, h0⟩
      · exact ⟨l0.succ, hl⟩
    have hle := card_stars_hitting_set_le_fb hNpos cR J_R S_vc hhit
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_good := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  let J2_g := J_good.filter (fun i => 2 ≤ w.b[i])
  have hsum_ge : 3 * countGe w.b' 2 + (∑ h ∈ Finset.Icc 3 ctx.D, countGe w.b' h) ≤
      ∑ i ∈ J2_g, (w.b[i] + 1) := by
    have hper_h : ∀ h : ℕ, countGe w.b' h ≤ (J_good.filter (fun i => h ≤ w.b[i])).card := fun h => by
      let Jh := Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i])
      have h1 := Finset.card_sdiff_add_card_inter Jh (J_X ∪ J_K2)
      have h1' : (Jh ∩ (J_X ∪ J_K2)).card ≤ (J_X ∪ J_K2).card := Finset.card_le_card Finset.inter_subset_right
      have h2 := Finset.card_union_le J_X J_K2
      have h3 : Jh.card = countGe w.b h := (countGe_eq_card_fin w.b h).symm
      have h4 : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have heq : Jh \ (J_X ∪ J_K2) = J_good.filter (fun i => h ≤ w.b[i]) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Jh, J_good]; tauto
      rw [heq] at h1; omega
    have hsum_J2g : 3 * (J_good.filter (fun i => 2 ≤ w.b[i])).card +
        ∑ h ∈ Finset.Icc 3 ctx.D, (J_good.filter (fun i => h ≤ w.b[i])).card =
        ∑ i ∈ J2_g, (w.b[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, (J_good.filter (fun i => h ≤ w.b[i])).card =
          ∑ i ∈ J2_g, (w.b[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, (J_good.filter (fun i => h ≤ w.b[i])).card =
            ∑ i ∈ J2_g, if h ≤ w.b[i] then 1 else 0 := fun h hh => by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i
          simp only [Finset.mem_filter, J2_g]
          have hh3 := (Finset.mem_Icc.mp hh).1
          constructor
          · rintro ⟨hg, hle⟩; exact ⟨⟨hg, by omega⟩, hle⟩
          · rintro ⟨⟨hg, _⟩, hle⟩; exact ⟨hg, hle⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hleD : w.b[i] ≤ ctx.D := (caseII_seq_le_D ctx w.hmem).2 _ (List.getElem_mem i.isLt)
        have hge2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ w.b[i]) = Finset.Icc 3 w.b[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      rw [hswap]
      have h3 : 3 * (J_good.filter (fun i => 2 ≤ w.b[i])).card = ∑ _i ∈ J2_g, 3 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega)
    rw [← hsum_J2g]
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 (hper_h 2)) (Finset.sum_le_sum (fun h _ => hper_h h))
  let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ (w.K_star \ U_R)
  let B_i : Fin w.b.length → Finset (Fin ctx.N × Fin ctx.N) := fun i =>
    (Finset.univ : Finset (Fin w.b[i])).biUnion (fun l =>
      if cB ⟨i, l.succ⟩ ∉ w.K_star \ U_R then {(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)} else ∅)
  have hcenter_in : ∀ i ∈ J2_g, cB ⟨i, 0⟩ ∈ w.K_star \ U_R := fun i hi => by
    have hig := (Finset.mem_filter.mp hi).1
    have hbi2 := (Finset.mem_filter.mp hi).2
    by_contra hnotV
    let L := (Finset.univ : Finset (Fin w.b[i])).image (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩)
    have hL_card : 2 ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have h0notS : cB ⟨i, 0⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inl h)⟩
      have hlnotS : cB ⟨i, l.succ⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr h)⟩
      have hnotX : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ ctx.X := fun t ht =>
        (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht⟩))
      refine ⟨⟨(delIntEdgesList_adj_iff ..).mpr ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩, hnotX 0, hnotX l.succ⟩,
        fun h => h0notS (Finset.mem_union_left _ h), fun h => hlnotS (Finset.mem_union_left _ h)⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        exact hnotV (Finset.mem_sdiff.mpr ⟨h0K, fun h => h0notS (Finset.mem_union_right _ h)⟩)
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩
        · exact (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩))
    have hle := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  have hper_i : ∀ i ∈ J2_g, w.b[i] + 1 ≤ (V_i i).card + (B_i i).card := fun i hi => by
    let allL := (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
    have hall_card : allL.card = w.b[i] + 1 := by
      have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) := fun l₁ l₂ heq =>
        eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsd : (allL \ V_i i).card + (V_i i).card = allL.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := allL) (s₂ := w.K_star \ U_R))
    have hrest : (allL \ V_i i).card ≤ (B_i i).card := by
      refine Finset.card_le_card_of_injOn (fun y => (cB ⟨i, 0⟩, y)) (fun y hy => ?_) (fun _ _ _ _ h => (Prod.mk.inj h).2)
      have hy_m := Finset.mem_coe.mp hy
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hy_m).1 with ⟨t, _, rfl⟩
      have hnotV : cB ⟨i, t⟩ ∉ w.K_star \ U_R := fun hV => (Finset.mem_sdiff.mp hy_m).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy_m).1, hV⟩)
      have htne0 : t ≠ 0 := fun h0 => hnotV (h0 ▸ hcenter_in i hi)
      let l : Fin w.b[i] := ⟨t.val - 1, by have := t.isLt; have : t.val ≠ 0 := fun h => htne0 (Fin.ext h); omega⟩
      have hteq : t = l.succ := Fin.ext (by dsimp [l]; have : t.val ≠ 0 := fun h => htne0 (Fin.ext h); omega)
      rw [hteq] at hnotV ⊢
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by rw [if_pos hnotV]; exact Finset.mem_singleton_self _⟩
    omega
  have hsum_V : ∑ i ∈ J2_g, (V_i i).card ≤ (w.K_star \ U_R).card := by
    have hd : (J2_g : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨_, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_B : ∑ i ∈ J2_g, (B_i i).card ≤ w.b_star := by
    let B_all := w.K_star.biUnion (fun x =>
      ((delIntEdgesList ctx.G ctx.Ks).neighborFinset x).image (fun y => (x, y)))
    have hBall_card : B_all.card ≤ w.b_star := by
      calc B_all.card
          ≤ ∑ x ∈ w.K_star, (((delIntEdgesList ctx.G ctx.Ks).neighborFinset x).image (fun y => (x, y))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x :=
            Finset.sum_le_sum (fun x _ => by
              rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]; exact Finset.card_image_le)
        _ ≤ w.b_star := w.hbstar_deg
    have hdisj : (J2_g : Set (Fin w.b.length)).PairwiseDisjoint B_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (B_i i₁) (B_i i₂); rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨l₁, _, hp1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨l₂, _, hp2⟩
      by_cases hc1 : cB ⟨i₁, l₁.succ⟩ ∉ w.K_star \ U_R
      · rw [if_pos hc1] at hp1
        by_cases hc2 : cB ⟨i₂, l₂.succ⟩ ∉ w.K_star \ U_R
        · rw [if_pos hc2] at hp2
          have heq := (Finset.mem_singleton.mp hp1).symm.trans (Finset.mem_singleton.mp hp2)
          exact hne (congrArg Sigma.fst (cB.injective (Prod.mk.inj heq).1))
        · rw [if_neg hc2] at hp2; exact absurd hp2 (Finset.notMem_empty _)
      · rw [if_neg hc1] at hp1; exact absurd hp1 (Finset.notMem_empty _)
    rw [← Finset.card_biUnion hdisj]
    refine le_trans (Finset.card_le_card (Finset.biUnion_subset.mpr (fun i hi p hp => ?_))) hBall_card
    rcases Finset.mem_biUnion.mp hp with ⟨l, _, hpl⟩
    by_cases hnotV : cB ⟨i, l.succ⟩ ∉ w.K_star \ U_R
    · rw [if_pos hnotV] at hpl
      rw [Finset.mem_singleton.mp hpl]
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have h0K := (Finset.mem_sdiff.mp (hcenter_in i hi)).1
      have hadj_del : (delIntEdgesList ctx.G ctx.Ks).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
        rw [delIntEdgesList_adj_iff]
        refine ⟨hBadj.1, fun K hKm ⟨h0Km, hlKm⟩ => ?_⟩
        by_cases hKe : K = w.K_star
        · subst hKe
          have hlnotU : cB ⟨i, l.succ⟩ ∉ U_R := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
          exact hnotV (Finset.mem_sdiff.mpr ⟨hlKm, hlnotU⟩)
        · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) h0Km h0K
      exact Finset.mem_biUnion.mpr ⟨cB ⟨i, 0⟩, h0K, Finset.mem_image.mpr ⟨cB ⟨i, l.succ⟩, (mem_neighborFinset ..).mpr hadj_del, rfl⟩⟩
    · rw [if_neg hnotV] at hpl; exact absurd hpl (Finset.notMem_empty _)
  have hsd := Finset.card_sdiff_add_card_eq_card hUR_sub
  have htot : ∑ i ∈ J2_g, (w.b[i] + 1) ≤ (∑ i ∈ J2_g, (V_i i).card) + ∑ i ∈ J2_g, (B_i i).card := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
  omega

end Erdos561
