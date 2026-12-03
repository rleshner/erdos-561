module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitCommon
public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2TBrAGraph
public import Erdos561.Gap3.Arith.Gap3Leaf3ChitArith

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Fundamental Boundary Drop (`achievable_zero_or_top_drop`)**:
For any sublist `Ks_sub` of `OddDegDComp`s (`Δ_sub = w_sub + X.card`), since both `0` and `Δ_sub`
lie in `achievableSet Ks_sub X`, any achiever `(x, u, v)` of `layerW F h` (`1 ≤ h`) with
`Δ_sub < countGe (n.drop x) u ∨ Δ_sub < countGe (m.drop (d - x)) v` forces
`layerW F h ≤ Δ_sub + layerW F_sub h`. -/
theorem achievable_zero_or_top_drop {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_sub : List (Finset (Fin N))} (hnd_s : Ks_sub.Nodup)
    (hcomp_s : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {x h u v : ℕ} (hh : 1 ≤ h)
    (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (huv : h + 1 ≤ u + v)
    (hcu : 1 ≤ countGe (n.drop x) u) (hcv : 1 ≤ countGe (m.drop (d - x)) v)
    (hWh_le : layerW (shiftFam n m d S 0) h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1)
    (hex : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) < countGe (n.drop x) u ∨
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) < countGe (m.drop (d - x)) v) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h := by
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ_sub := w_sub + X.card
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_s K hK); omega)
  rcases hex with hca_gt | hcb_gt
  · have hΔ_mem : Δ_sub ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
      ⟨Ks_sub.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_s, hw_eq]⟩
    have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_s (fun K hK => (hcomp_s K hK).hodd)
      hΔ_mem (h := h) (u := u) (v := v) hh huv hca_gt (by dsimp only [Δ_sub, w_sub]; omega)
    exact le_trans hWh_le hd
  · have h0_mem : 0 ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
      ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
    have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_s (fun K hK => (hcomp_s K hK).hodd)
      h0_mem (h := h) (u := u) (v := v) hh huv hcu (by dsimp only [Δ_sub, w_sub] at hcb_gt; omega)
    exact le_trans hWh_le hd

private lemma uncapped_greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1) (hHdeg : ∀ w : Fin N, H.degree w ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ v ∈ Finset.Icc h_min d_hi, Us (v + 1) ⊆ Us v) ∧
      (∀ v ∈ Finset.Icc h_min (d_hi + 1), ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  obtain ⟨Us, top, _, mono, deg, bound⟩ := capped_greedy_peel_all_cutoffs H h1 hle hHdeg (N + 1)
  refine ⟨Us, top, mono, ?_, bound⟩
  intro v hv
  exact (deg v hv).resolve_left (by
    have le : (Us v).card ≤ N := (Finset.card_le_univ _).trans_eq (by simp)
    omega)

/-- **Uncapped Downward Peel + `F_low` IH Bounds (`uncapped_peel_bounds`)**:
Peels `H := deleteVertsEdges (delIntEdgesList G Ks) X` downwards from `D - 1` down to `2`
(`Us D = ∅`), giving unconditional max-degree `v - 1` at every `v ∈ Icc 2 D` AND both
raw edge decomposition and `F_low` IH lower bounds at every cutoff `h₀ ∈ Icc 2 (D - 1)`. -/
theorem uncapped_peel_bounds {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    ∃ Us : ℕ → Finset (Fin N),
      Us D = ∅ ∧
      (∀ v ∈ Finset.Icc 2 (D - 1), Us (v + 1) ⊆ Us v) ∧
      (∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1) ∧
      (∀ h₀ ∈ Finset.Icc 2 (D - 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) ∧
      (∀ h₀ ∈ Finset.Icc 2 (D - 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
          (∑ h ∈ Finset.Icc 1 D, (layerW F' h - (Us h₀).card)) ≤ H.edgeSet.ncard) := by
  intro H Δ F'
  obtain ⟨Us, hUtop, hUmono, hUdeg, hUe⟩ :=
    uncapped_greedy_peel_downwards H (h_min := 2) (d_hi := D - 1) le_rfl (by omega) hHdeg
  have htop' : Us D = ∅ := by rwa [show D - 1 + 1 = D by omega] at hUtop
  have hdeg' : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1 := fun v hv =>
    hUdeg v (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, by have := (Finset.mem_Icc.mp hv).2; omega⟩)
  have he' : ∀ h₀ ∈ Finset.Icc 2 (D - 1),
      (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ (D - 1), (Us v).card) +
        (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard := fun h₀ hh₀ =>
    hUe h₀ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh₀).1, by have := (Finset.mem_Icc.mp hh₀).2; omega⟩)
  refine ⟨Us, htop', hUmono, hdeg', he', fun h₀ hh₀ => ?_⟩
  set S' := finsetAdd S (achievableSet Ks X); set U := Us h₀
  set F_low := shiftFam n m ((d + Δ) + U.card) (finsetAdd S' (Finset.range (U.card + 1))) 0
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hS' : ∀ z ∈ S', z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd hy; omega
  have hH_arr : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X; rwa [hw_eq] at h1
  have hFlow_arr : ArrowsFam (deleteVertsEdges H U) F_low := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS' hH_arr [] List.nodup_nil List.Pairwise.nil U
    have hach0 : achievableSet ([] : List (Finset (Fin N))) U = Finset.range (U.card + 1) := by
      ext z; simp only [mem_achievableSet_iff, List.toFinset_nil, Finset.subset_empty,
        exists_eq_left, Finset.sum_empty, zero_add, Finset.mem_range]
      exact ⟨fun ⟨r, hr, h⟩ => by omega, fun hz => ⟨z, by omega, rfl⟩⟩
    simpa only [delIntEdgesList, List.map_nil, List.sum_nil, zero_add, hach0] using h1
  have hS_low : ∀ z ∈ finsetAdd S' (Finset.range (U.card + 1)), z ≤ (d + Δ) + U.card := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := hS' x hx; have := Finset.mem_range.mp hy; omega
  have hFlow_eq : targetLFam F_low = ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm (d + Δ) 0 hS' U.card
  have hFlow_le_F' : targetLFam F_low ≤ targetLFam F' := by
    rw [hFlow_eq, targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm (d + Δ) S' 0)]
    exact Finset.sum_le_sum fun _ _ => Nat.sub_le ..
  have hF'_lt_F : targetLFam F' < targetLFam (shiftFam n m d S 0) :=
    targetLFam_shiftFam_extract_lt (by omega) hn hm hS hell hnd hcomp hΔ_pos
  have hFlow_IH : targetLFam F_low ≤ (deleteVertsEdges H U).edgeSet.ncard :=
    hIH le_rfl hn hm hS_low hFlow_arr (lt_of_le_of_lt hFlow_le_F' hF'_lt_F)
  have hsum_sub_le : ∑ h ∈ Finset.Icc 1 D, (layerW F' h - U.card) ≤ targetLFam F_low := by
    rw [hFlow_eq]
    by_cases hle : D ≤ ellFam F' 2
    · exact Finset.sum_le_sum_of_subset fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hle⟩
    · push Not at hle
      have hsplit : Finset.Icc 1 D = Finset.Icc 1 (ellFam F' 2) ∪ Finset.Icc (ellFam F' 2 + 1) D := by
        ext h; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_s : Disjoint (Finset.Icc 1 (ellFam F' 2)) (Finset.Icc (ellFam F' 2 + 1) D) :=
        Finset.disjoint_left.mpr fun h h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj_s]
      have hzero : ∑ h ∈ Finset.Icc (ellFam F' 2 + 1) D, (layerW F' h - U.card) = 0 :=
        Finset.sum_eq_zero fun h hh => by
          have hhgt := (Finset.mem_Icc.mp hh).1
          have hW0 : layerW F' h = 0 := by
            unfold layerW; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r hr; have hanti : ellFam F' r ≤ ellFam F' 2 :=
              ellFam_antitone (isValidFam_shiftFam hn hm (d + Δ) S' 0) le_rfl (Finset.mem_Icc.mp hr).1
            omega
          omega
      rw [hzero, add_zero]
  have he_h₀ := he' h₀ hh₀; dsimp only [U] at hFlow_IH hsum_sub_le; linarith only [he_h₀, hFlow_IH, hsum_sub_le]

private lemma pairwiseDisjoint_of_subset {N : ℕ} {Ks : List (Finset (Fin N))}
    (hdisj : Ks.Pairwise Disjoint) {S : Finset (Finset (Fin N))} (hsub : S ⊆ Ks.toFinset) :
    (S : Set (Finset (Fin N))).PairwiseDisjoint id :=
  fun _ h₁ _ h₂ hne => hdisj.forall (List.mem_toFinset.mp (hsub h₁)) (List.mem_toFinset.mp (hsub h₂)) hne

/-- **Combined Star-Cover & Red Degree-`≥ 2` Cover Bound (`red_star_and_deg2_cover_of_deg_v_pack`)**:
Whenever `K_blue ⊆ Ks.toFinset` has `∑ K ∈ K_blue, (K.card + bdryDef G D K) < (v + 1) * countGe b v`
(`2 ≤ v`) and `(deleteVertsEdges H U_v).degree ≤ v - 1`, `Arrows G (starForestL a) (starForestL b)`
forces BOTH `a.length ≤ (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + X.card + U_v.card` AND
`2 * a.length + countGe a 2 ≤ (∑ K ∈ Ks.toFinset \ K_blue, K.card) + 3 * (X.card + U_v.card)`. -/
theorem red_star_and_deg2_cover_of_deg_v_pack {N D v : ℕ} (hv : 2 ≤ v)
    {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (_hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_v : Finset (Fin N)}
    (hdeg_v : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).degree w ≤ v - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {K_blue : Finset (Finset (Fin N))} (hKb_sub : K_blue ⊆ Ks.toFinset)
    (hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < (v + 1) * countGe b v) :
    a.length ≤ (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + X.card + U_v.card ∧
    2 * a.length + countGe a 2 ≤
      (∑ K ∈ Ks.toFinset \ K_blue, K.card) + 3 * (X.card + U_v.card) := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H_B := deleteVertsEdges H U_v
  set K_red := Ks.toFinset \ K_blue
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_v ∨ y ∈ U_v)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩)
        (fun h => Or.inr (by tauto))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨
        x ∈ U_v ∨ y ∈ U_v ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
      rcases h.2 with hK | hxX | hyX | hxU | hyU
      · exact Or.inl hK
      · exact Or.inr (Or.inl hxX)
      · exact Or.inr (Or.inr (Or.inl hyX))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
    have h1 := blue_starForest_le_starCover (Ks₂ := K_red) (X := X) (U₂ := U_v) (H₂ := ⊥) ha hR_cov₁ cA
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at h1
    have hR_cov₂ : ∀ x y, R.Adj x y →
        (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∪ U_v ∨ y ∈ X ∪ U_v := fun _ _ h => by
      rcases h.2 with hK | hxX | hyX | hxU | hyU
      · exact Or.inl hK
      · exact Or.inr (Or.inl (Finset.mem_union_left _ hxX))
      · exact Or.inr (Or.inr (Finset.mem_union_left _ hyX))
      · exact Or.inr (Or.inl (Finset.mem_union_right _ hxU))
      · exact Or.inr (Or.inr (Finset.mem_union_right _ hyU))
    have h2 := red_cover_a_x_deg2_bound (pairwiseDisjoint_of_subset hdisj Finset.sdiff_subset) hR_cov₂ ha cA
    have hu := Finset.card_union_le X U_v
    exact ⟨h1, by dsimp only [K_red]; omega⟩
  · exfalso
    have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ K_blue, x ∈ K ∧ y ∈ K) ∨ H_B.Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hKb : K ∈ K_blue
        · exact Or.inl ⟨K, hKb, hxK, hyK⟩
        · exact absurd ⟨hGxy, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKb⟩, hxK, hyK⟩⟩ hnotR
      · have hGrem : (delIntEdgesList G Ks).Adj x y :=
          (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
        by_cases hxX : x ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inl hxX)⟩ hnotR
        by_cases hyX : y ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inl hyX))⟩ hnotR
        by_cases hxU : x ∈ U_v; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inl hxU)))⟩ hnotR
        by_cases hyU : y ∈ U_v; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inr hyU)))⟩ hnotR
        exact Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩
    have hHB_le : H_B ≤ delIntEdgesList G Ks :=
      le_trans (deleteVertsEdges_le H U_v) (deleteVertsEdges_le (delIntEdgesList G Ks) X)
    have hpack := deg_v_star_pack_bound hv hcomp hKb_sub (pairwiseDisjoint_of_subset hdisj hKb_sub)
      hHB_le hdeg_v hBR_cov cB
    omega

end Erdos561
