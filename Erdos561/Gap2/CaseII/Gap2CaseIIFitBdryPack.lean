module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryDom

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Every element of every pair `(a, b) ∈ ctx.F` is `≤ ctx.D` (since `∀ v, ctx.G.degree v ≤ ctx.D`). -/
theorem caseII_seq_le_D (ctx : CaseIICtx) {a b : List ℕ} (hmem : (a, b) ∈ ctx.F) :
    (∀ x ∈ a, x ≤ ctx.D) ∧ (∀ y ∈ b, y ≤ ctx.D) := by
  obtain ⟨ha, hb⟩ := ctx.hF_val (a, b) hmem
  obtain ⟨hA, hB⟩ := head_le_of_arrows_deg_le ha hb ctx.hdegG (ctx.hG (a, b) hmem)
  have bounded {l : List ℕ} (hl : IsValidSeq l) (head : l[0]'(isValidSeq_length_pos hl) ≤ ctx.D) :
      ∀ x ∈ l, x ≤ ctx.D := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (isValidSeq_antitone hl (show (⟨0, isValidSeq_length_pos hl⟩ : Fin l.length) ≤ ⟨i, hi⟩ from Nat.zero_le _)).trans head
  exact ⟨bounded ha hA, bounded hb hB⟩

/-- Edges internal to one of the selected components or incident to a vertex of the cover. -/
def componentCoverEdges {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : Finset (Finset (Fin N))) (U : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ ((∃ K ∈ Ks, u ∈ K ∧ v ∈ K) ∨ u ∈ U ∨ v ∈ U)
  symm := ⟨fun _ _ ⟨edge, h⟩ => ⟨edge.symm, by
    rcases h with ⟨K, hK, hu, hv⟩ | hu | hv
    · exact Or.inl ⟨K, hK, hv, hu⟩
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inl hv)⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- Red-avoidance helper on `(a, b) ∈ ctx.F`: putting `E(w.Ks₁)` and any subgraph covered by `U_R`
(`U_R.card ≤ s - 1`) into Red `R` prevents `a` from embedding in `R` and yields a Blue copy `cB` of `b`
in `ctx.G \ R`. -/
lemma fitBdry_red_vc_gives_blue_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    {R : SimpleGraph (Fin ctx.N)} (hR_le : R ≤ ctx.G)
    {U_R : Finset (Fin ctx.N)} (hUR_le : U_R.card ≤ (a.drop w.W₁).length - 1)
    (hcov : ∀ u v, R.Adj u v → (∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ U_R ∨ v ∈ U_R) :
    (starForestL b).IsContained (ctx.G \ R) := by
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  rcases hArr R hR_le with ⟨⟨cR⟩⟩ | hB
  · exfalso
    let J_K1 := Finset.univ.filter (fun i : Fin a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    let J_U := Finset.univ.filter (fun i : Fin a.length =>
      ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ U_R)
    have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    have hJU : J_U.card ≤ U_R.card :=
      card_stars_hitting_set_le_fb hNpos cR J_U U_R (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hsub : (Finset.univ : Finset (Fin a.length)) ⊆ J_K1 ∪ J_U := fun i _ => by
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha_val i⟩
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      rcases hcov _ _ hadj with ⟨K, hK, h0, hl⟩ | h0 | hl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (a.drop w.W₁).length = a.length - w.W₁ := List.length_drop ..
    omega
  · exact hB

/-- Unconditional degree-`≥ 2` vertex packing of `b` inside `Ks₂ ∪ (w.K_star \ U_R)` for any
`(a, b) ∈ ctx.F` with `ctx.X.card + 1 ≤ (a.drop w.W₁).length ≤ w.w_star`. -/
lemma fitBdry_deg2_pack_b_uncond_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hX_s : ctx.X.card + 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (Y_in Y_H : ℕ → ℕ),
      (∀ h ∈ Finset.Icc 2 ctx.D, countGe b h = Y_in h + Y_H h) ∧
      (∀ h ∈ Finset.Icc 2 ctx.D, Y_H h ≤ z h) ∧
      (∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → Y_in h₂ ≤ Y_in h₁) ∧
      3 * Y_in 2 + (∑ h ∈ Finset.Icc 3 ctx.D, Y_in h) ≤
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) +
          (w.w_star + 1 + (w.w_star + 1 - (a.drop w.W₁).length) + ctx.X.card + w.b_star) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hb_le_D : ∀ y ∈ b, y ≤ ctx.D := (caseII_seq_le_D ctx hmem).2
  set s := (a.drop w.W₁).length
  have hs_pos : 1 ≤ s := by omega
  set r := s - 1 - ctx.X.card
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := r) (by omega)
  let S_vc := ctx.X ∪ U_R
  have hSvc_le : S_vc.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R := componentCoverEdges ctx.G w.Ks₁ S_vc
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hSvc_le
    (fun _ _ ⟨_, h⟩ => h)
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let V_avail : Finset (Fin ctx.N) := Ks₂.biUnion id ∪ (w.K_star \ U_R)
  have hV_avail_card : V_avail.card ≤ (∑ K ∈ Ks₂, K.card) + (w.K_star.card - r) := by
    have h1 := Finset.card_union_le (Ks₂.biUnion id) (w.K_star \ U_R)
    have h2 : (Ks₂.biUnion id).card ≤ ∑ K ∈ Ks₂, K.card := Finset.card_biUnion_le
    have h3 := Finset.card_sdiff_add_card_eq_card hUR_sub
    dsimp only [V_avail]; omega
  let J2 := Finset.univ.filter (fun i : Fin b.length => 2 ≤ b[i])
  let J2_in := J2.filter (fun i => cB ⟨i, 0⟩ ∈ V_avail)
  let J2_H := J2 \ J2_in
  let Y_in : ℕ → ℕ := fun h => (J2_in.filter (fun i => h ≤ b[i])).card
  let Y_H : ℕ → ℕ := fun h => (J2_H.filter (fun i => h ≤ b[i])).card
  have hJ2H_adj : ∀ i ∈ J2_H, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotV : cB ⟨i, 0⟩ ∉ V_avail := fun hV =>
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
  refine ⟨Y_in, Y_H, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hh2 := (Finset.mem_Icc.mp hh).1
    rw [countGe_eq_card_fin]
    have hdisj : Disjoint (J2_in.filter (fun i => h ≤ b[i])) (J2_H.filter (fun i => h ≤ b[i])) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, J2, J2_in, J2_H]
    constructor
    · intro hle
      by_cases hV : cB ⟨i, 0⟩ ∈ V_avail
      · exact Or.inl ⟨⟨by omega, hV⟩, hle⟩
      · exact Or.inr ⟨⟨by omega, fun h' => hV h'.2⟩, hle⟩
    · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h hh
    refine hhit_le_z b (ctx.G \ R) cB J2_H hJ2H_adj (fun i hi => ?_) h hh
    by_contra hnoZ; push Not at hnoZ
    have hbi2 : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    let L : Finset (Fin ctx.N) := (Finset.univ : Finset (Fin b[i])).image (fun l : Fin b[i] => cB ⟨i, l.succ⟩)
    have hL_card : 2 ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr ⟨hJ2H_adj i hi l, hnoZ 0, hnoZ l.succ⟩
    have hle := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  · intro h₁ h₂ _ hle
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  · have hsum_J2in : 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (b[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (b[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, if h ≤ b[i] then 1 else 0 := fun _ _ => by
          dsimp only [Y_in]; rw [Finset.sum_boole, Nat.cast_id]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hbi_le : b[i] ≤ ctx.D := hb_le_D b[i] (List.getElem_mem i.isLt)
        have hbi_ge : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i]) = Finset.Icc 3 b[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      have hY2 : Y_in 2 = J2_in.card := by
        dsimp only [Y_in]; congr 1; ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [hY2, hswap]
      have h3 : 3 * J2_in.card = ∑ _ ∈ J2_in, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
    rw [hsum_J2in]
    let V_i : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)).filter (· ∈ V_avail)
    let L_out : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).filter (· ∉ V_avail)
    have hper_i : ∀ i ∈ J2_in, b[i] + 1 ≤ (V_i i).card + (L_out i).card := fun i hi => by
      have hc0V : cB ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have hinj : Function.Injective (fun j : Fin (b[i] + 1) => cB ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)
      have hcard_all : S_all.card = b[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_i i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxV : cB ⟨i, j⟩ ∈ V_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxV⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxV⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxV; exact hxV hc0V
          let l : Fin b[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J2_in : Set (Fin b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J2_in, (V_i i).card ≤ V_avail.card := by
      rw [← Finset.card_biUnion hV_disj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    let K_blue := insert w.K_star Ks₂
    have hKstar_not_Ks2 : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hL_le_deg : ∀ i ∈ J2_in, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := fun i hi => by
      have hc0V : cB ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have h0_K : ∃ K ∈ K_blue, cB ⟨i, 0⟩ ∈ K := by
        rcases Finset.mem_union.mp hc0V with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
          exact ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
        · exact ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩
      rcases h0_K with ⟨K0, hK0_blue, h0K0⟩
      have hK0_m : K0 ∈ ctx.Ks := by
        rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
        · exact w.hK
        · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotV⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩)
      have hKe : K = K0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm hK0_m hne) h0K h0K0
      subst hKe
      rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
      · have hlnotU : cB ⟨i, l.succ⟩ ∉ U_R := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlK, hlnotU⟩))
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK2, hlK⟩))
    have hinj_c : Set.InjOn (fun i : Fin b.length => cB ⟨i, 0⟩) (J2_in : Set (Fin b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hsum_L : ∑ i ∈ J2_in, (L_out i).card ≤ (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
      calc ∑ i ∈ J2_in, (L_out i).card
          ≤ ∑ i ∈ J2_in, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J2_in.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ K_blue.biUnion id, (delIntEdgesList ctx.G ctx.Ks).degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
                exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
              · exact Finset.mem_biUnion.mpr ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩)
        _ = ∑ K ∈ K_blue, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := by
            refine Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne => ?_)
            have hm1 : K₁ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₁ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            have hm2 : K₂ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₂ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            exact ctx.hdisj.forall hm1 hm2 hne
        _ ≤ ∑ K ∈ K_blue, bdryDef ctx.G ctx.D K := Finset.sum_le_sum (fun K hK => by
            have hKm : K ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            exact sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
        _ = (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
            rw [Finset.sum_insert hKstar_not_Ks2, add_comm]; rfl
    have hsum_add : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) =
        (∑ K ∈ Ks₂, K.card) + ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := Finset.sum_add_distrib
    have htot : ∑ i ∈ J2_in, (b[i] + 1) ≤ (∑ i ∈ J2_in, (V_i i).card) + ∑ i ∈ J2_in, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
    change ∑ i ∈ J2_in, (b[i] + 1) ≤ (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) +
        (w.w_star + 1 + (w.w_star + 1 - s) + ctx.X.card + w.b_star)
    omega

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
  have hlen : countGe w.a' w.u ≤ w.a'.length := List.length_filter_le ..
  exact fitBdry_deg2_pack_b_uncond_ab w w.hmem ((Nat.le_of_lt w.hxu_lo).trans hlen)
    hs_le Z z hH₀_deg hhit_le_z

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
  let R := componentCoverEdges ctx.G w.Ks₁ S_vc
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w w.hmem hs_pos hR_le hSvc_le (fun _ _ h => h.2)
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
