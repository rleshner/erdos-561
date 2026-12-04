module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Simultaneous Red (`b_R`) and Blue (`b_B`) multi-component smart-`U_K` obstruction with
`b_R + b_B ≤ bf K_star`! -/
theorem lemma43_multi_smart_bRB {N u v : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    ∃ b_R b_B : ℕ, b_R + b_B ≤ bf K_star ∧
      (∀ t : ℕ, 2 ≤ u → t ≤ K_star.card →
        starPackCapGe a u (K_star.card - t + (b_R - t)) + Q₁ < countGe a u →
        Q₂ + X.card + t < countGe b v →
        countGe a u + countGe b v ≤
          starPackCapGe a u (K_star.card - t + (b_R - t)) + Q₁ + Q₂ + X.card + t + 1 + tauAB H (u - 1) (v - 1)) ∧
      (∀ t : ℕ, 2 ≤ v → t ≤ K_star.card →
        starPackCapGe (b.drop X.card) v (K_star.card - t + (b_B - t)) + Q₂ < countGe (b.drop X.card) v →
        Q₁ + t < countGe a u →
        countGe a u + countGe (b.drop X.card) v ≤
          starPackCapGe (b.drop X.card) v (K_star.card - t + (b_B - t)) + Q₁ + Q₂ + t + 1 + tauAB H (u - 1) (v - 1)) := by
  intro H Ks₂ Q₁ Q₂
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  rcases hUcol with ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  set B₀ := deleteVertsEdges H U \ R₀
  set b_R := ∑ x ∈ K_star, R₀.degree x
  set b_B := ∑ x ∈ K_star, B₀.degree x
  have hbRB : b_R + b_B ≤ bf K_star :=
    (coloring_degree_sum_le hR₀le ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)) K_star).trans (hbf K_star hK)
  refine ⟨b_R, b_B, hbRB, ?_, ?_⟩
  · intro t hu2 ht_le hgt_a hgt_b
    rw [← hUcard]
    exact multi_smart_of_coloring ha hArr hdisj hK hKs₁ hbf hR₀deg hB₀deg le_rfl hu2 hv1 ht_le hgt_a hgt_b
  · intro t hv2 ht_le hgt_b hgt_a
    have hXb : X.card < b.length := by
      by_contra hge; push Not at hge
      have h0 : countGe (b.drop X.card) v = 0 := by rw [List.drop_eq_nil_of_le hge]; simp [countGe]
      omega
    set G₁ := deleteVertsEdges G X
    set b₁ := b.drop X.card
    have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
    have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
      arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hKs₂_compl : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hbf1 : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G₁ Ks).degree x ≤ bf K := fun K hKm => by
      refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (hbf K hKm)
      rw [← (delIntEdgesList G₁ Ks).card_neighborFinset_eq_degree,
          ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
      exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
    have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
      ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
        not_false_eq_true, and_true]; tauto
    have hR₀_eq : deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀ = R₀ := by
      rw [hH_eq]; ext x y; simp only [B₀, SimpleGraph.sdiff_adj]
      constructor
      · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩
      · intro h; exact ⟨hR₀le h, fun h2 => h2.2 h⟩
    have hB₀deg' : ∀ x, B₀.degree x ≤ v - 1 := hB₀deg
    have hR₀deg' : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x ≤ u - 1 := fun x => by
      have heq : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x = R₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; rw [mem_neighborFinset, mem_neighborFinset, hR₀_eq]
      rw [heq]; exact hR₀deg x
    have hgt_a' : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, (K.card + bf K) / (u + 1)) +
        (∅ : Finset (Fin N)).card + t < countGe a u := by
      rw [hKs₂_compl, Finset.card_empty, add_zero]; exact hgt_a
    have hgt_b' : starPackCapGe b₁ v (K_star.card - t + ((∑ x ∈ K_star, B₀.degree x) - t)) +
        (∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)) < countGe b₁ v := by
      convert hgt_b using 1
    have hres := multi_smart_of_coloring hb₁_val hArr1 hdisj hK hKs₂_sub (X := ∅) (U := U)
      hbf1 (R₀ := B₀) (by convert hB₀deg') (by convert hR₀deg') le_rfl hv2 hu1 ht_le (by convert hgt_b') hgt_a'
    dsimp only at hres
    rw [hKs₂_compl, Finset.card_empty, add_zero, hUcard] at hres
    have hres' : countGe b₁ v + countGe a u ≤
        starPackCapGe b₁ v (K_star.card - t + (b_B - t)) + Q₂ + Q₁ + t + 1 + tauAB H (u - 1) (v - 1) := by
      dsimp only [b_B, Q₁, Q₂]; convert hres using 7
      congr 2; exact Finset.sum_congr rfl (fun x _ => by convert rfl)
    omega

/-- Unified `TrappedWitness` wrapper combining split `b_R + b_B ≤ w.b_star` AND multi-component
`G_R, G_B` gains (for both `|Ks| = 1` and `|Ks| ≥ 2`)! -/
lemma witness_multi_smart_bRB_full {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ w.b_star ∧
      (w.b_star = 0 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
    have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
    have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
    have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
    let G_R := w.W₁ - Q₁
    let G_B := w.W₂ - Q₂
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := gains.2.2.1
    have hb_G : w.b_star ≤ 6 * (G_R + G_B) + 1 := gains.2.2.2 hKs2
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    obtain ⟨hca, hcb⟩ := w.original_counts
    have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
      rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
    obtain ⟨b_R, b_B, hbRB, hRed, hBlue⟩ :=
      lemma43_multi_smart_bRB w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf w.hu1 w.hv1
    refine ⟨G_R, G_B, b_R, b_B, hbRB, Or.inr hb_G, hK₂_gap, ?_, ?_⟩
    · intro t ht hty hlt
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (b_R - t)) ≤
          (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a w.u _
      have hobs := hRed t hu2 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; dsimp only [G_R] at hlt; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; dsimp only [G_B] at hty; omega)
      change countGe w.a w.u + countGe w.b w.v ≤
        starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      dsimp only [G_R, G_B] at *; omega
    · intro t ht htx hlt
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - t + (b_B - t)) ≤
          (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
      have hobs := hBlue t hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; dsimp only [G_B] at hlt; omega)
        (by change Q₁ + t < countGe w.a w.u; dsimp only [G_R] at htx; omega)
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      dsimp only [G_R, G_B] at *; omega
  · have hb0 : w.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    obtain ⟨b_R, b_B, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hu2 hv2
    refine ⟨0, 0, b_R, b_B, hbRB, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_, ?_⟩
    · intro t ht hty hlt; simpa only [add_zero] using hRed t ht (by omega) (by omega)
    · intro t ht htx hlt; simpa only [add_zero] using hBlue t ht (by omega) (by omega)

end Erdos561
