module

public import Erdos561.Engine.VDTutteBergeCore

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- For every `OddDegDComp G D K`, `D ≤ 2 * (K.card / 2)`. -/
lemma oddDegDComp_two_mul_w_ge_D {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) : D ≤ 2 * (K.card / 2) := by
  have hge := hK.hge
  have hodd := oddDegDComp_card_eq hK
  rcases Nat.even_or_odd D with ⟨k, hk⟩ | hDodd
  · omega
  · have hge2 := hK.hge_odd hDodd; omega

/-- Single-component budget: `K.card + bdryDef G D K ≤ 2 * (K.card / 2) + D - 1`. -/
lemma oddDegDComp_budget_le {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hD : 2 ≤ D) (hK : OddDegDComp G D K) :
    K.card + bdryDef G D K ≤ 2 * (K.card / 2) + D - 1 := by
  have hodd := oddDegDComp_card_eq hK
  have hb := hK.hb_le
  omega

/-- Red-set budget: `∑ K ∈ insert K_star Ks₁, (K.card + bdryDef G D K) ≤ 2 * w* + 4 * W₁ + D - 1`. -/
lemma oddDegDComp_red_budget_le {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star : Finset (Fin N)} {Ks₁ : Finset (Finset (Fin N))}
    (hD : 2 ≤ D) (hnot : K_star ∉ Ks₁)
    (hKstar : OddDegDComp G D K_star) (hKs₁ : ∀ K ∈ Ks₁, OddDegDComp G D K) :
    ∑ K ∈ insert K_star Ks₁, (K.card + bdryDef G D K) ≤
      2 * (K_star.card / 2) + 4 * (∑ K ∈ Ks₁, K.card / 2) + D - 1 := by
  rw [Finset.sum_insert hnot]
  have h1 := oddDegDComp_budget_le hD hKstar
  have h2 : ∑ K ∈ Ks₁, (K.card + bdryDef G D K) ≤ 4 * ∑ K ∈ Ks₁, K.card / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun K hK => ?_)
    have hb := oddDegDComp_budget_le hD (hKs₁ K hK)
    have hD2 := oddDegDComp_two_mul_w_ge_D (hKs₁ K hK)
    omega
  omega

/-- Exact adjacency characterization of `delIntEdgesList G L`. -/
lemma delIntEdgesList_adj_iff_l3 {N : ℕ} (G : SimpleGraph (Fin N)) (L : List (Finset (Fin N)))
    (u v : Fin N) :
    (delIntEdgesList G L).Adj u v ↔ G.Adj u v ∧ ∀ K ∈ L, ¬ (u ∈ K ∧ v ∈ K) := by
  induction L generalizing G with
  | nil => simp [delIntEdgesList]
  | cons K L ih =>
    simp only [delIntEdgesList, ih, delIntEdges_adj, List.mem_cons, forall_eq_or_imp]
    tauto

/-- If `Arrows G (starForestL a) (starForestL b)` and `Ks₂` is pairwise disjoint with
`∑_{K ∈ Ks₂} K.card / 2 < b.length`, then `delIntEdgesList G Ks₂` contains a copy of `starForestL a`. -/
lemma exists_copy_a_in_del_Ks2 {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (hb : IsValidSeq b) (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks₂ : List (Finset (Fin N))} (hnd : Ks₂.Nodup) (hdisj : Ks₂.Pairwise Disjoint)
    (hW2_lt : (Ks₂.map (fun K => K.card / 2)).sum < b.length) :
    Nonempty ((starForestL a).Copy (delIntEdgesList G Ks₂)) := by
  rcases hArr (delIntEdgesList G Ks₂) (delIntEdgesList_le G Ks₂) with hRed | hBlue
  · exact hRed
  · exfalso
    rcases hBlue with ⟨cB⟩
    have hB_adj : ∀ i : Fin b.length,
        ∃ K ∈ Ks₂, cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, ⟨1, Nat.succ_lt_succ (isValidSeq_pos hb i)⟩⟩ ∈ K := by
      intro i
      have h0 : 0 < b[i] := isValidSeq_pos hb i
      have hadj := cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i ⟨0, h0⟩)
      have hGadj : G.Adj (cB ⟨i, 0⟩) (cB ⟨i, ⟨1, Nat.succ_lt_succ h0⟩⟩) := hadj.1
      have hnotR : ¬ (delIntEdgesList G Ks₂).Adj (cB ⟨i, 0⟩) (cB ⟨i, ⟨1, Nat.succ_lt_succ h0⟩⟩) := hadj.2
      rw [delIntEdgesList_adj_iff_l3] at hnotR
      push Not at hnotR
      exact hnotR hGadj
    let pairVerts : Fin b.length → Finset (Fin N) := fun i =>
      {cB ⟨i, 0⟩, cB ⟨i, ⟨1, Nat.succ_lt_succ (isValidSeq_pos hb i)⟩⟩}
    have hpair_card : ∀ i : Fin b.length, (pairVerts i).card = 2 := fun i => by
      refine Finset.card_pair (fun hEq => ?_)
      have hfin := eq_of_heq (Sigma.ext_iff.mp (cB.injective hEq)).2
      exact absurd (congrArg Fin.val hfin) (by simp)
    have hpair_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (pairVerts i) (pairVerts j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun v hv1 hv2 => by
        simp only [pairVerts, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with hEq | hEq <;>
          exact hij (Sigma.ext_iff.mp (cB.injective hEq)).1)
    let fK : Finset (Fin N) → Finset (Fin b.length) := fun K =>
      Finset.univ.filter (fun i => cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, ⟨1, Nat.succ_lt_succ (isValidSeq_pos hb i)⟩⟩ ∈ K)
    have hfK_le : ∀ K ∈ Ks₂.toFinset, (fK K).card ≤ K.card / 2 := fun K _ => by
      have hsub : (fK K).biUnion pairVerts ⊆ K :=
        Finset.biUnion_subset.mpr (fun i hi v hv => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          simp only [pairVerts, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption)
      have hbi := Finset.card_biUnion (s := fK K) (t := pairVerts) (fun i _ j _ hij => hpair_disj i j hij)
      have hle := Finset.card_le_card hsub
      rw [hbi] at hle
      have hsum2 : ∑ i ∈ fK K, (pairVerts i).card = 2 * (fK K).card := by
        rw [Finset.sum_congr rfl (fun i _ => hpair_card i), Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have huniv_sub : (Finset.univ : Finset (Fin b.length)) ⊆ Ks₂.toFinset.biUnion fK := fun i _ => by
      rcases hB_adj i with ⟨K, hK, h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
    have hdisj_all : ∀ K1 ∈ Ks₂, ∀ K2 ∈ Ks₂, K1 ≠ K2 → Disjoint K1 K2 := by
      clear * - hdisj
      induction hdisj with
      | nil => simp
      | cons h _ ih =>
        intro K1 h1 K2 h2 hne
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl hne
        · exact h K2 h2
        · exact (h K1 h1).symm
        · exact ih K1 h1 K2 h2 hne
    have hdisj_fK : ∀ K1 ∈ Ks₂.toFinset, ∀ K2 ∈ Ks₂.toFinset, K1 ≠ K2 → Disjoint (fK K1) (fK K2) :=
      fun K1 h1 K2 h2 hne => Finset.disjoint_left.mpr (fun i hi1 hi2 => by
        have hK12 := hdisj_all K1 (List.mem_toFinset.mp h1) K2 (List.mem_toFinset.mp h2) hne
        exact Finset.disjoint_left.mp hK12 (Finset.mem_filter.mp hi1).2.1 (Finset.mem_filter.mp hi2).2.1)
    have hblen : b.length ≤ ∑ K ∈ Ks₂.toFinset, (fK K).card := by
      have h1 := Finset.card_le_card huniv_sub
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj_fK] at h1
      exact h1
    have hsum_le : ∑ K ∈ Ks₂.toFinset, (fK K).card ≤ (Ks₂.map (fun K => K.card / 2)).sum := by
      rw [← List.sum_toFinset _ hnd]
      exact Finset.sum_le_sum hfK_le
    omega

private lemma bdry_pairs_le_bdryDef_l3 {N D : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (K : Finset (Fin N)) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2)).card ≤
      bdryDef G D K := by
  have hfib : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2)).card =
      ∑ v ∈ K, (G.neighborFinset v \ K).card := by
    have hbi : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2) =
        K.biUnion (fun v => (G.neighborFinset v \ K).image (fun w => (v, w))) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hv, hw, hadj⟩; exact ⟨v, hv, w, ⟨hadj, hw⟩, rfl, rfl⟩
      · rintro ⟨v', hv', w', ⟨hadj, hw'⟩, rfl, rfl⟩; exact ⟨hv', hw', hadj⟩
    rw [hbi, Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_left.mpr (fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact huv (congrArg Prod.fst hEq).symm))]
    refine Finset.sum_congr rfl (fun v _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
  rw [hfib]; unfold bdryDef degIn
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) K
  rw [G.card_neighborFinset_eq_degree] at hpart
  have heq : (K.filter (fun w => G.Adj v w)).card = (G.neighborFinset v ∩ K).card := by
    congr 1; ext w; simp [mem_neighborFinset, and_comm]
  have := hdeg v; omega

/-- **Multi-Component Forced Absorption Bound**:
For any pairwise-disjoint `K_in, K_out` inside `R ≤ G` such that every edge of `R` lies inside some
`K ∈ K_in`, inside some `K ∈ K_out`, hits `X`, or lies in `H`, any copy `c : (starForestL a).Copy R`
yields `k_h : ℕ → ℕ` satisfying:
- `(T.card + h_min) * (∑ h ∈ T, k_h h) ≤ T.card * ∑ K ∈ K_in, (K.card + bdryDef G D K)` for all
  `T ⊆ Icc h_min (D - 1)`, and
- `countGe a h ≤ k_h h + (∑ K ∈ K_out, K.card / 2) + X.card + (Us h).card` for all `h ∈ Icc h_min D`. -/
lemma multi_K_forced_absorb_bound {N D h_min : ℕ} (hD : 4 ≤ D) (hmin : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    {G R H : SimpleGraph (Fin N)} (hRG : R ≤ G) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {K_in K_out : Finset (Finset (Fin N))}
    (hdisj_in : ∀ K1 ∈ K_in, ∀ K2 ∈ K_in, K1 ≠ K2 → Disjoint K1 K2)
    (hdisj_out : ∀ K1 ∈ K_out, ∀ K2 ∈ K_out, K1 ≠ K2 → Disjoint K1 K2)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ h ∈ Finset.Icc h_min D, ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1)
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ (∃ K ∈ K_out, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ H.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (ha_leD : ∀ i : Fin a.length, a[i] ≤ D)
    (c : (starForestL a).Copy R) :
    ∃ k_h : ℕ → ℕ,
      (∀ T ⊆ Finset.Icc h_min (D - 1),
        (T.card + h_min) * (∑ h ∈ T, k_h h) ≤ T.card * (∑ K ∈ K_in, (K.card + bdryDef G D K))) ∧
      (∀ h ∈ Finset.Icc h_min D,
        countGe a h ≤ k_h h + (∑ K ∈ K_out, K.card / 2) + X.card + (Us h).card) := by
  let starVerts : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let I_K := (Finset.univ : Finset (Fin a.length)).filter
    (fun i => ∃ K ∈ K_in, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  let k_h : ℕ → ℕ := fun h => (I_K.filter (fun i => h ≤ a[i])).card
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starVerts i) (starVerts j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, hEq⟩
      exact hij (Sigma.ext_iff.mp (c.injective hEq)).1.symm)
  have hSV_card : ∀ i : Fin a.length, (starVerts i).card = a[i] + 1 := fun i => by
    dsimp only [starVerts]
    rw [Finset.card_image_of_injective _ (f := fun l : Fin (a[i] + 1) => c ⟨i, l⟩)
          (fun l1 l2 h => eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2),
        Finset.card_univ, Fintype.card_fin]
  have hhit_le : ∀ (T : Finset (Fin N)),
      ((Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)).card ≤ T.card := fun T => by
    have hex : ∀ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T),
        ∃ v ∈ T, v ∈ starVerts i := fun i hi => by
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    choose f hfT hfSV using hex
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)
        then f i hi else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfT i hi')) ?_
    intro i hi j hj hEq
    have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
    dsimp only at hEq; rw [dif_pos hi', dif_pos hj'] at hEq
    by_contra hij
    exact Finset.disjoint_left.mp (hSV_disj i j hij) (hfSV i hi') (hEq ▸ hfSV j hj')
  -- 1. Total budget: `2 * I_K.card + ∑_{h=2}^D k_h h ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K)`
  have hbudget : 2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
    have hsum_kh : ∑ h ∈ Finset.Icc 2 D, k_h h = ∑ i ∈ I_K, (a[i] - 1) := by
      calc ∑ h ∈ Finset.Icc 2 D, (I_K.filter (fun i => h ≤ a[i])).card
          = ∑ h ∈ Finset.Icc 2 D, ∑ i ∈ I_K, (if h ≤ a[i] then 1 else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter ..)
        _ = ∑ i ∈ I_K, ∑ h ∈ Finset.Icc 2 D, (if h ≤ a[i] then 1 else 0) := Finset.sum_comm
        _ = ∑ i ∈ I_K, (a[i] - 1) := Finset.sum_congr rfl (fun i _ => by
            rw [← Finset.card_filter]
            have hfilt : (Finset.Icc 2 D).filter (fun h => h ≤ a[i]) = Finset.Icc 2 a[i] := by
              ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; have := ha_leD i; omega
            rw [hfilt, Nat.card_Icc]; have := isValidSeq_pos ha i; omega)
    have hsum_ai : 2 * I_K.card + ∑ i ∈ I_K, (a[i] - 1) = ∑ i ∈ I_K, (a[i] + 1) := by
      rw [show 2 * I_K.card = ∑ _i ∈ I_K, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm],
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    rw [hsum_kh, hsum_ai]
    let IK_part : Finset (Fin N) → Finset (Fin a.length) := fun K => I_K.filter (fun i => c ⟨i, 0⟩ ∈ K)
    have hIK_eq : I_K = K_in.biUnion IK_part := by
      ext i; simp only [Finset.mem_biUnion, IK_part, Finset.mem_filter]
      constructor
      · intro hi; rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, _, hcK, _⟩
        exact ⟨K, hK, hi, hcK⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    have hIK_disj : ∀ K1 ∈ K_in, ∀ K2 ∈ K_in, K1 ≠ K2 → Disjoint (IK_part K1) (IK_part K2) :=
      fun K1 h1 K2 h2 hne => Finset.disjoint_left.mpr (fun i hi1 hi2 =>
        Finset.disjoint_left.mp (hdisj_in K1 h1 K2 h2 hne) (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2)
    rw [hIK_eq, Finset.sum_biUnion hIK_disj]
    refine Finset.sum_le_sum (fun K _ => ?_)
    have hsplit_i : ∀ i ∈ IK_part K, (a[i] + 1) = (starVerts i ∩ K).card + (starVerts i \ K).card := fun i _ => by
      rw [← hSV_card i, add_comm]; exact (Finset.card_sdiff_add_card_inter ..).symm
    rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib]
    have hIn : ∑ i ∈ IK_part K, (starVerts i ∩ K).card ≤ K.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hOut : ∑ i ∈ IK_part K, (starVerts i \ K).card ≤ bdryDef G D K := by
      let bdryPairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K ∧ p.2 ∉ K ∧ G.Adj p.1 p.2)
      let f_i : Fin a.length → Finset (Fin N × Fin N) := fun i =>
        (starVerts i \ K).image (fun w => (c ⟨i, 0⟩, w))
      have hf_card : ∀ i, (f_i i).card = (starVerts i \ K).card := fun i =>
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      have hf_disj : ∀ i ∈ IK_part K, ∀ j ∈ IK_part K, i ≠ j → Disjoint (f_i i) (f_i j) := fun i _ j _ hij =>
        Finset.disjoint_left.mpr (fun p hp1 hp2 => by
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hij (Sigma.ext_iff.mp (c.injective (congrArg Prod.fst hEq))).1.symm)
      have hf_sub : (IK_part K).biUnion f_i ⊆ bdryPairs := by
        refine Finset.biUnion_subset.mpr (fun i hi p hp => ?_)
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        rcases Finset.mem_sdiff.mp hw with ⟨hwSV, hwNotK⟩
        rcases Finset.mem_image.mp hwSV with ⟨l, _, rfl⟩
        have hcK : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcK, hwNotK, ?_⟩
        cases l using Fin.cases with
        | zero => exact absurd hcK hwNotK
        | succ l' => exact hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l'))
      have hle := Finset.card_le_card hf_sub
      rw [Finset.card_biUnion hf_disj] at hle
      have heq_sum : ∑ i ∈ IK_part K, (f_i i).card = ∑ i ∈ IK_part K, (starVerts i \ K).card :=
        Finset.sum_congr rfl (fun i _ => hf_card i)
      exact le_trans (heq_sum ▸ hle) (bdry_pairs_le_bdryDef_l3 hdeg K)
    omega
  -- 2. Antitone sum bound `(T.card + h_min) * ∑_{h ∈ T} k_h h ≤ T.card * B`
  have hT_bound : ∀ T ⊆ Finset.Icc h_min (D - 1),
      (T.card + h_min) * (∑ h ∈ T, k_h h) ≤ T.card * (∑ K ∈ K_in, (K.card + bdryDef G D K)) := by
    intro T hT
    have hkh_anti : ∀ {h1 h2}, h1 ≤ h2 → k_h h2 ≤ k_h h1 := fun hle =>
      Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
    have hkh_le_I : k_h h_min ≤ I_K.card := Finset.card_le_card (Finset.filter_subset ..)
    have hT_le_hm : ∑ h ∈ T, k_h h ≤ T.card * k_h h_min := by
      calc ∑ h ∈ T, k_h h ≤ ∑ _h ∈ T, k_h h_min :=
            Finset.sum_le_sum (fun h hh => hkh_anti (Finset.mem_Icc.mp (hT hh)).1)
        _ = T.card * k_h h_min := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_lo : (Finset.Icc 2 (h_min - 1)).card = h_min - 2 := by rw [Nat.card_Icc]; omega
    have hlo_ge : (h_min - 2) * k_h h_min ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := by
      calc (h_min - 2) * k_h h_min
          = (Finset.Icc 2 (h_min - 1)).card * k_h h_min := by rw [hcard_lo]
        _ = ∑ _h ∈ Finset.Icc 2 (h_min - 1), k_h h_min := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h :=
            Finset.sum_le_sum (fun h hh => hkh_anti (by have := (Finset.mem_Icc.mp hh).2; omega))
    have hdisj_loT : Disjoint (Finset.Icc 2 (h_min - 1)) T := Finset.disjoint_left.mpr (fun h h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp (hT h2)).1; omega)
    have hunion_sub : Finset.Icc 2 (h_min - 1) ∪ T ⊆ Finset.Icc 2 D := fun h hh => by
      rcases Finset.mem_union.mp hh with h1 | h2
      · have := Finset.mem_Icc.mp h1; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · have := Finset.mem_Icc.mp (hT h2); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_sub : (∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h) + (∑ h ∈ T, k_h h) ≤
        ∑ h ∈ Finset.Icc 2 D, k_h h := by
      rw [← Finset.sum_union hdisj_loT]
      exact Finset.sum_le_sum_of_subset hunion_sub
    have hB_ge : h_min * k_h h_min + ∑ h ∈ T, k_h h ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
      have hsplit : h_min * k_h h_min = 2 * k_h h_min + (h_min - 2) * k_h h_min := by
        rw [← Nat.add_mul, show 2 + (h_min - 2) = h_min by omega]
      linarith only [hsplit, hkh_le_I, hlo_ge, hsum_sub, hbudget]
    have h1 := Nat.mul_le_mul_left T.card hB_ge
    have h2 : h_min * (∑ h ∈ T, k_h h) ≤ T.card * (h_min * k_h h_min) := by
      calc h_min * (∑ h ∈ T, k_h h) ≤ h_min * (T.card * k_h h_min) := Nat.mul_le_mul_left h_min hT_le_hm
        _ = T.card * (h_min * k_h h_min) := by ring
    have h3 : (T.card + h_min) * (∑ h ∈ T, k_h h) =
        T.card * (∑ h ∈ T, k_h h) + h_min * (∑ h ∈ T, k_h h) := Nat.add_mul ..
    have h4 : T.card * (h_min * k_h h_min + ∑ h ∈ T, k_h h) =
        T.card * (h_min * k_h h_min) + T.card * (∑ h ∈ T, k_h h) := Nat.mul_add ..
    linarith only [h1, h2, h3, h4]
  -- 3. Star lower bound: `countGe a h ≤ k_h h + ∑_{K ∈ K_out} K.card / 2 + X.card + (Us h).card`
  have hkh_lb : ∀ h ∈ Finset.Icc h_min D,
      countGe a h ≤ k_h h + (∑ K ∈ K_out, K.card / 2) + X.card + (Us h).card := by
    intro h hh
    let I_out := (Finset.univ : Finset (Fin a.length)).filter
      (fun i => ∃ K ∈ K_out, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    have hIout_le : I_out.card ≤ ∑ K ∈ K_out, K.card / 2 := by
      let Iout_part : Finset (Fin N) → Finset (Fin a.length) := fun K => I_out.filter (fun i => c ⟨i, 0⟩ ∈ K)
      have heq : I_out = K_out.biUnion Iout_part := by
        ext i; simp only [Finset.mem_biUnion, Iout_part, Finset.mem_filter]
        constructor
        · intro hi; rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, _, hcK, _⟩; exact ⟨K, hK, hi, hcK⟩
        · rintro ⟨_, _, hi, _⟩; exact hi
      have hd : ∀ K1 ∈ K_out, ∀ K2 ∈ K_out, K1 ≠ K2 → Disjoint (Iout_part K1) (Iout_part K2) :=
        fun K1 h1 K2 h2 hne => Finset.disjoint_left.mpr (fun i hi1 hi2 =>
          Finset.disjoint_left.mp (hdisj_out K1 h1 K2 h2 hne) (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2)
      rw [heq, Finset.card_biUnion hd]
      refine Finset.sum_le_sum (fun K hK => ?_)
      have hge2 : ∀ i ∈ Iout_part K, 2 ≤ (starVerts i ∩ K).card := fun i hi => by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 with ⟨K', hK', l, hcK', hlK'⟩
        have hcK : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
        have hKK' : K = K' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj_out K hK K' hK' hne) hcK hcK'
        subst hKK'
        have hne : c ⟨i, 0⟩ ≠ c ⟨i, l.succ⟩ := fun hEq =>
          Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2).symm
        have hsub2 : ({c ⟨i, 0⟩, c ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starVerts i ∩ K := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK'⟩
        have hc2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hne] at hc2; exact hc2
      have hbi := Finset.card_biUnion (s := Iout_part K) (t := fun i => starVerts i ∩ K)
        (fun i _ j _ hij => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))
      have hle := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right) :
        (Iout_part K).biUnion (fun i => starVerts i ∩ K) ⊆ K)
      rw [hbi] at hle
      have hsum2 : 2 * (Iout_part K).card ≤ ∑ i ∈ Iout_part K, (starVerts i ∩ K).card := by
        calc 2 * (Iout_part K).card = ∑ _i ∈ Iout_part K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Iout_part K, (starVerts i ∩ K).card := Finset.sum_le_sum hge2
      omega
    let T_h := X ∪ Us h
    have hcount_sub : (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i]) ⊆
        (I_K.filter (fun i => h ≤ a[i])) ∪ I_out ∪
        (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T_h) := by
      intro i hi
      have hai : h ≤ a[i] := (Finset.mem_filter.mp hi).2
      by_cases hhit : ¬ Disjoint (starVerts i) T_h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩)
      · push Not at hhit
        by_cases hout : i ∈ I_out
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hout)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hai⟩))
          by_contra hnotK
          push Not at hnotK
          have hdisj_X : Disjoint (starVerts i) X := Finset.disjoint_of_subset_right Finset.subset_union_left hhit
          have hdisj_U : Disjoint (starVerts i) (Us h) := Finset.disjoint_of_subset_right Finset.subset_union_right hhit
          set H_h := deleteVertsEdges H (Us h)
          have hsub_nbr : (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => c ⟨i, l.succ⟩) ⊆
              H_h.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            have h0_SV : c ⟨i, 0⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
            have hl_SV : c ⟨i, l.succ⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
            rcases hR_cov _ _ hRadj with ⟨K, hK, hcK, hlK⟩ | ⟨K, hK, hcK, hlK⟩ | hx | hy | hH
            · exact absurd hlK (hnotK K hK l hcK)
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, hcK, hlK⟩) hout
            · exact absurd hx (Finset.disjoint_left.mp hdisj_X h0_SV)
            · exact absurd hy (Finset.disjoint_left.mp hdisj_X hl_SV)
            · exact (mem_neighborFinset ..).mpr
                ⟨hH, Finset.disjoint_left.mp hdisj_U h0_SV, Finset.disjoint_left.mp hdisj_U hl_SV⟩
          have hinj_l : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 hEq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
          have hcard_l := Finset.card_le_card hsub_nbr
          rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin,
              H_h.card_neighborFinset_eq_degree] at hcard_l
          have hdeg_h : H_h.degree (c ⟨i, 0⟩) ≤ h - 1 := hUdeg h hh (c ⟨i, 0⟩)
          have hh1 : 1 ≤ h := le_trans (by omega : 1 ≤ h_min) (Finset.mem_Icc.mp hh).1
          omega
    rw [countGe_eq_card_fin]
    have h1 := le_trans (Finset.card_le_card hcount_sub) (Finset.card_union_le ..)
    have h2 := Finset.card_union_le (I_K.filter (fun i => h ≤ a[i])) I_out
    have h3 : ((Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T_h)).card ≤
        (X ∪ Us h).card := hhit_le T_h
    have h4 := Finset.card_union_le X (Us h)
    dsimp only [k_h]; omega
  exact ⟨k_h, hT_bound, hkh_lb⟩

end Erdos561
