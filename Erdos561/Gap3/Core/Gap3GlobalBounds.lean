module

public import Erdos561.Step3.NonShiftTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Deleting vertices of degree at most `d` removes at most `d` edges per vertex. -/
lemma edge_count_le_deg_mul_card_add_delete {N d : ℕ} (G : SimpleGraph (Fin N))
    (degrees : ∀ v, G.degree v ≤ d) (U : Finset (Fin N)) :
    G.edgeSet.ncard ≤ d * U.card + (deleteVertsEdges G U).edgeSet.ncard := by
  induction U using Finset.induction_on with
  | empty => simp [deleteVertsEdges_empty]
  | @insert v U fresh ih =>
    rw [Finset.card_insert_of_notMem fresh, deleteVertsEdges_insert, Nat.mul_succ]
    have step := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G U) v
    have degree : (deleteVertsEdges G U).degree v ≤ d := (degree_le_of_le (deleteVertsEdges_le G U)).trans (degrees v)
    omega

/-- Edge counts add over a subgraph and its complement in the host graph. -/
lemma edge_count_sdiff_add {N : ℕ} {H M : SimpleGraph (Fin N)} (sub : M ≤ H) :
    (H \ M).edgeSet.ncard + M.edgeSet.ncard = H.edgeSet.ncard := by
  simpa only [Nat.add_comm] using edgeSet_ncard_add_sdiff sub

/-- Removing a vertex set can lower the matching number by at most its cardinality. -/
lemma matchingNum_le_card_add_deleteVertsEdges {N : ℕ}
    (H_mid : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    matchingNum H_mid ≤ S.card + matchingNum (deleteVertsEdges H_mid S) := by
  induction S using Finset.induction_on with
  | empty => rw [deleteVertsEdges_empty]; simp
  | @insert a s has ihs =>
    rw [Finset.card_insert_of_notMem has, deleteVertsEdges_insert]
    have drop := matchingNum_le_deleteVertexEdges_succ (deleteVertsEdges H_mid s) a
    omega

lemma matchingNum_le_card_add_residual_edges {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    matchingNum G ≤ U.card + (deleteVertsEdges G U).edgeSet.ncard := by
  obtain ⟨M, hM, _, card⟩ := hasMatchingOfSize_matchingNum (deleteVertsEdges G U)
  have sub := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hM) (Set.toFinite _)
  have bound := matchingNum_le_card_add_deleteVertsEdges G U
  omega

/-- A component that contains a star edge spends one vertex on its center. The residual graph
accounts for the remaining edges and for the vertices outside the components. -/
theorem starForest_component_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_in : Finset (Finset (Fin N))}
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_in := K_in.biUnion id
    (a.length + excessSum a ≤ (∑ K ∈ K_in, (K.card - 1)) + H_R.edgeSet.ncard) ∧
    (2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard) := by
  intro V_in
  let S_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l : Fin a[i] => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let H_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l : Fin a[i] => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hpart_i : ∀ i : Fin a.length, (S_i i).card + (H_i i).card = a[i] := fun i => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change (H_i i).card + (S_i i).card = a[i] at h1; omega
  have hsum_ai : ∑ i : Fin a.length, a[i] = a.length + excessSum a := by
    have h1 : ∀ i : Fin a.length, a[i] = 1 + (a[i] - 1) := fun i => by
      have := isValidSeq_pos ha i; omega
    calc ∑ i : Fin a.length, a[i]
        = ∑ i : Fin a.length, (1 + (a[i] - 1)) := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = (∑ _i : Fin a.length, 1) + ∑ i : Fin a.length, (a[i] - 1) := Finset.sum_add_distrib
      _ = a.length + excessSum a := by simp [excessSum]
  have hH_le : ∑ i : Fin a.length, (H_i i).card ≤ H_R.edgeSet.ncard := by
    let P : Finset (Σ i : Fin a.length, Fin a[i]) :=
      Finset.univ.filter (fun p => H_R.Adj (c ⟨p.1, 0⟩) (c ⟨p.1, p.2.succ⟩))
    have hP_card : P.card = ∑ i : Fin a.length, (H_i i).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => p)
        (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun _ _ _ _ h => h)
        (fun p hp => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)
    rw [← hP_card, ← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn
      (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, p.2.succ⟩))
      (fun p hp => by
        rw [Finset.mem_coe, H_R.mem_edgeFinset]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := c.injective h1; have h2' := c.injective h2
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'
          subst hi
          have hl : l₁.succ = l₂.succ := eq_of_heq (Sigma.mk.inj h2').2
          exact congrArg (Sigma.mk i₁) (Fin.succ_injective _ hl)
        · have h1' := c.injective h1
          have hi : p₁.1 = p₂.1 := congrArg (fun q : Σ i : Fin a.length, Fin (a[i] + 1) => q.1) h1'
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          dsimp only at hi; subst hi
          have h0 : (0 : Fin (a[i₁] + 1)) = l₂.succ := eq_of_heq (Sigma.mk.inj h1').2
          exact absurd h0.symm (Fin.succ_ne_zero _))
  have hS_in_K : ∀ (i : Fin a.length) (l : Fin a[i]), l ∈ S_i i →
      ∃ K ∈ K_in, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun i l hl => by
    have hnotH : ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := (Finset.mem_filter.mp hl).2
    have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
        simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
    rcases hR_cov _ _ hRadj with hK | hH
    · exact hK
    · exact absurd hH hnotH
  let V_i (i : Fin a.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ V_in)
  have hVi_disj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint V_i := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1 with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Vi : ∑ i : Fin a.length, (V_i i).card ≤ V_in.card := by
    rw [← Finset.card_biUnion hVi_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ v hv => (Finset.mem_filter.mp hv).2))
  have hSi_le_Vi : ∀ i : Fin a.length, (S_i i).Nonempty → (S_i i).card + 1 ≤ (V_i i).card := fun i hne => by
    obtain ⟨l₀, hl₀⟩ := hne
    obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K i l₀ hl₀
    have h0V : c ⟨i, 0⟩ ∈ V_i i := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩⟩
    have hsub : insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ V_i i := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact h0V
      · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
        obtain ⟨K, hK, _, hlK⟩ := hS_in_K i l hl
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩⟩
    have hnotmem : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l, _, heq⟩
      have h0 : l.succ = (0 : Fin (a[i] + 1)) := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
      exact Fin.succ_ne_zero _ h0
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj] at hcard
    exact hcard
  have hsplit_a : ∑ i : Fin a.length, (S_i i).card + ∑ i : Fin a.length, (H_i i).card = a.length + excessSum a := by
    rw [← Finset.sum_add_distrib, ← hsum_ai]
    exact Finset.sum_congr rfl (fun i _ => hpart_i i)
  have hbound1 : a.length + excessSum a ≤ (∑ K ∈ K_in, (K.card - 1)) + H_R.edgeSet.ncard := by
    have hS_tot : ∑ i : Fin a.length, (S_i i).card ≤ (∑ K ∈ K_in, (K.card - 1)) := by
      let S_K (K : Finset (Fin N)) : Finset (Fin a.length) :=
        Finset.univ.filter (fun i => (S_i i).Nonempty ∧ c ⟨i, 0⟩ ∈ K)
      have hK_bd : ∀ K ∈ K_in, ∑ i ∈ S_K K, (S_i i).card ≤ K.card - 1 := fun K hK => by
        by_cases hSK_e : (S_K K).Nonempty
        · have hV_sub : ∀ i ∈ S_K K, insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ K := by
            intro i hi v hv
            have hi' := Finset.mem_filter.mp hi
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hi'.2.2
            · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
              obtain ⟨K', hK', h0K', hlK'⟩ := hS_in_K i l hl
              have hEq : K' = K := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj hK' hK hne) h0K' hi'.2.2
              exact hEq ▸ hlK'
          have hsum_le : ∑ i ∈ S_K K, ((S_i i).card + 1) ≤ K.card := by
            let f (i : Fin a.length) : Finset (Fin N) :=
              insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩))
            have hf_card : ∀ i ∈ S_K K, (f i).card = (S_i i).card + 1 := fun i _ => by
              have hnotmem : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := by
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, _, heq⟩
                exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
              have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ heq =>
                Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
              rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
            have hf_disj : (S_K K : Set (Fin a.length)).PairwiseDisjoint f := fun i₁ _ i₂ _ hne => by
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
              have hmem_star : ∀ i v, v ∈ f i → ∃ j : Fin (a[i] + 1), c ⟨i, j⟩ = v := fun i v hv => by
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact ⟨0, rfl⟩
                · rcases Finset.mem_image.mp hv' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
              obtain ⟨j₁, hj₁⟩ := hmem_star i₁ v hv₁
              obtain ⟨j₂, hj₂⟩ := hmem_star i₂ v hv₂
              exact hne (congrArg Sigma.fst (c.injective (hj₁.trans hj₂.symm)))
            calc ∑ i ∈ S_K K, ((S_i i).card + 1)
                = ∑ i ∈ S_K K, (f i).card := Finset.sum_congr rfl (fun i hi => (hf_card i hi).symm)
              _ = ((S_K K).biUnion f).card := (Finset.card_biUnion hf_disj).symm
              _ ≤ K.card := Finset.card_le_card (Finset.biUnion_subset.mpr hV_sub)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
          have h1 : 1 ≤ (S_K K).card := Finset.card_pos.mpr hSK_e
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hSK_e; rw [hSK_e]; simp
      have htot_eq : ∑ i : Fin a.length, (S_i i).card = ∑ K ∈ K_in, ∑ i ∈ S_K K, (S_i i).card := by
        rw [← Finset.sum_biUnion]
        · refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)).symm
          by_contra hne
          have hpos : (S_i i).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨l₀, hl₀⟩ := hpos
          obtain ⟨K, hK, h0K, _⟩ := hS_in_K i l₀ hl₀
          exact hnot (Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l₀, hl₀⟩, h0K⟩⟩)
        · intro K₁ hK₁ K₂ hK₂ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
          exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hne) (Finset.mem_filter.mp hi₁).2.2 (Finset.mem_filter.mp hi₂).2.2
      rw [htot_eq]
      exact Finset.sum_le_sum hK_bd
    omega
  have hbound2 : 2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard := by
    have hper_i : ∀ i : Fin a.length, 2 * (S_i i).card ≤ (V_i i).card + (a[i] - 1) := fun i => by
      by_cases hne : (S_i i).Nonempty
      · have hv := hSi_le_Vi i hne
        have hs : (S_i i).card ≤ a[i] := by have := hpart_i i; omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    have hsum_2S : 2 * ∑ i : Fin a.length, (S_i i).card ≤ V_in.card + excessSum a := by
      rw [Finset.mul_sum]
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
      rw [Finset.sum_add_distrib] at h1
      change ∑ i : Fin a.length, 2 * (S_i i).card ≤ (∑ i : Fin a.length, (V_i i).card) + excessSum a at h1
      omega
    omega
  have hbound3 : (∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard := fun hHR_deg => by
    have hper_i : ∀ i : Fin a.length,
        (S_i i).card + (if 2 ≤ a[i] then 1 else 0) ≤ (V_i i).card := fun i => by
      by_cases h2 : 2 ≤ a[i]
      · simp only [h2, ↓reduceIte]
        have hHi_le1 : (H_i i).card ≤ 1 := by
          have hsub : (H_i i).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
            exact (H_R.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (H_i i) := fun l₁ _ l₂ _ heq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg _)
        have hSi_pos : 1 ≤ (S_i i).card := by have := hpart_i i; omega
        exact hSi_le_Vi i (Finset.card_pos.mp hSi_pos)
      · simp only [h2, ↓reduceIte, add_zero]
        by_cases hne : (S_i i).Nonempty
        · have := hSi_le_Vi i hne; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    have hsum_ge2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 1 else 0) = countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter]
    have hsum_all := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    rw [Finset.sum_add_distrib, hsum_ge2] at hsum_all
    omega
  exact ⟨hbound1, hbound2, hbound3⟩

/-- **Degree-2 & Unconditional Vertex Bounds on `K* + H_R`**:
For any `c : (starForestL a).Copy R` with `R ⊆ E(Ks₁) ∪ E(K*) ∪ E(H_R)`:
1. Unconditionally (NO `Δ(H_R) ≤ 1` needed!): `excessSum a' + 2 * a'.length ≤ K*.card + 2 * H_R.edgeSet.ncard`.
2. If `Δ(H_R) ≤ 1`: `countGe a' 2 + excessSum a' + a'.length ≤ K*.card + H_R.edgeSet.ncard`! -/
theorem red_Kstar_HR_extra_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {K_star : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    (excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a' 2 + excessSum a' + a'.length ≤ K_star.card + H_R.edgeSet.ncard) := by
  intro W₁ a'
  let RK₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
  let I₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hI₁_le : I₁.card ≤ W₁ := by
    dsimp only [I₁, W₁]; convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
  by_cases nonempty : W₁ < a.length
  · let R' := inducedOn R K_star ⊔ H_R
    obtain ⟨copy⟩ := starForestL_drop_of_absorbed (R_H := R') ha W₁ nonempty c I₁ hI₁_le (by
      intro i hi l
      have adj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
      rcases hR_cov _ _ adj with absorbed | inside | residual
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, adj, absorbed⟩))
      · exact Or.inl ⟨inside.1, inside.2, adj⟩
      · exact Or.inr residual)
    have cover : ∀ x y, R'.Adj x y → (∃ K ∈ ({K_star} : Finset _), x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
      fun _ _ h => h.elim (fun e => Or.inl ⟨K_star, Finset.mem_singleton_self _, e.1, e.2.1⟩) Or.inr
    obtain ⟨_, vertices, matching⟩ := starForest_component_bounds (by simp) cover (isValidSeq_drop ha W₁ nonempty) copy
    exact ⟨by simpa only [a', Finset.singleton_biUnion, id_eq, Nat.add_comm] using vertices,
      fun h => by simpa only [a', Finset.singleton_biUnion, id_eq, Nat.add_right_comm] using matching h⟩
  · have gone : a' = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt nonempty)
    have empty : excessSum [] = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simp [gone, empty, countGe]

/-- **All-`Ks` Non-Boundary-First `U₁` Matching Bound**:
Given a matching graph `H₂ ≤ G` (`Δ(H₂) ≤ 1`), pairwise disjoint `Ks` with `ν(G[K]) = K.card / 2`,
and `k₁ ≤ e(H₂)`, picks non-`Ks`-touching edges FIRST into `U₁` (`|U₁| = k₁`) so `H_R := H₂ - U₁`
satisfies `e(H_R) + k₁ = e(H₂)` and EITHER:
- `w_tot + k₁ + e(H_R) - bdryEdgeCount H_R V_all ≤ matchingNum G`, OR
- `bdryEdgeCount H_R V_all = e(H_R)`! -/
theorem smart_u1_matching_bound_allKs {N : ℕ} {G H₂ : SimpleGraph (Fin N)}
    (hH₂_le : H₂ ≤ G) (hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = K.card / 2)
    {k₁ : ℕ} (hk₁ : k₁ ≤ H₂.edgeSet.ncard) :
    let V_all := Ks.toFinset.biUnion id
    ∃ U₁ : Finset (Fin N),
      U₁.card = k₁ ∧
      (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard ∧
      ((Ks.map (fun K => K.card / 2)).sum + k₁ + (deleteVertsEdges H₂ U₁).edgeSet.ncard -
          bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all ≤ matchingNum G ∨
        bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = (deleteVertsEdges H₂ U₁).edgeSet.ncard) := by
  intro V_all
  have hnu_all : (Ks.map (fun K => K.card / 2)).sum ≤ matchingNum (inducedOn G V_all) := by
    have hex : ∀ K : {K // K ∈ Ks.toFinset}, ∃ M : SimpleGraph (Fin N),
        M ≤ inducedOn G K.1 ∧ (∀ v, M.degree v ≤ 1) ∧ M.edgeSet.ncard = K.1.card / 2 := fun K => by
      obtain ⟨M, hM1, hM2, hM3⟩ := hasMatchingOfSize_matchingNum (inducedOn G K.1)
      exact ⟨M, hM1, hM2, hM3.trans (hnuK K.1 (List.mem_toFinset.mp K.2))⟩
    choose fM hfM using hex
    have hKs_disj : ∀ K₁ ∈ Ks.toFinset, ∀ K₂ ∈ Ks.toFinset, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro K₁ h1 K₂ h2 hne
      have h1' := List.mem_toFinset.mp h1; have h2' := List.mem_toFinset.mp h2
      rcases List.getElem_of_mem h1' with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem h2' with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact List.pairwise_iff_getElem.mp hdisj i j hi hj hlt
      · exact absurd rfl hne
      · exact (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt).symm
    let M_all : SimpleGraph (Fin N) :=
      { Adj := fun x y => ∃ K : {K // K ∈ Ks.toFinset}, (fM K).Adj x y
        symm := ⟨fun _ _ ⟨K, h⟩ => ⟨K, h.symm⟩⟩
        loopless := ⟨fun x ⟨K, h⟩ => (fM K).loopless.irrefl x h⟩ }
    have hM_le : M_all ≤ inducedOn G V_all := fun x y ⟨K, h⟩ => by
      have hK := (hfM K).1 h
      exact ⟨Finset.mem_biUnion.mpr ⟨K.1, K.2, hK.1⟩, Finset.mem_biUnion.mpr ⟨K.1, K.2, hK.2.1⟩, hK.2.2⟩
    have hM_deg : ∀ v : Fin N, M_all.degree v ≤ 1 := fun v => by
      by_cases hexv : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.1
      · obtain ⟨K0, hvK0⟩ := hexv
        have heq : M_all.neighborFinset v = (fM K0).neighborFinset v := by
          ext w; rw [mem_neighborFinset, mem_neighborFinset]; dsimp only [M_all]
          refine ⟨fun ⟨K, hK⟩ => ?_, fun h => ⟨K0, h⟩⟩
          have hvK : v ∈ K.1 := ((hfM K).1 hK).1
          have hEq : K = K0 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hKs_disj K.1 K.2 K0.1 K0.2 (fun h => hne (Subtype.ext h))) hvK hvK0
          exact hEq ▸ hK
        rw [← M_all.card_neighborFinset_eq_degree, heq, (fM K0).card_neighborFinset_eq_degree]
        exact (hfM K0).2.1 v
      · have hemp : M_all.neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          rcases (mem_neighborFinset ..).mp hw with ⟨K, hK⟩
          exact hexv ⟨K, ((hfM K).1 hK).1⟩
        rw [← M_all.card_neighborFinset_eq_degree, hemp]; simp
    have hM_edge : M_all.edgeFinset = (Finset.univ : Finset {K // K ∈ Ks.toFinset}).biUnion (fun K => (fM K).edgeFinset) := by
      ext e; induction e using Sym2.ind with | _ x y => simp [M_all]
    have hM_disj : ((Finset.univ : Finset {K // K ∈ Ks.toFinset}) : Set {K // K ∈ Ks.toFinset}).PairwiseDisjoint
        (fun K => (fM K).edgeFinset) := by
      intro K1 _ K2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at h1 h2
        exact Finset.disjoint_left.mp (hKs_disj K1.1 K1.2 K2.1 K2.2 (fun h => hne (Subtype.ext h)))
          ((hfM K1).1 h1).1 ((hfM K2).1 h2).1
    have hM_card : M_all.edgeSet.ncard = (Ks.map (fun K => K.card / 2)).sum := by
      rw [← M_all.coe_edgeFinset, Set.ncard_coe_finset, hM_edge, Finset.card_biUnion hM_disj]
      have h1 : ∑ K : {K // K ∈ Ks.toFinset}, (fM K).edgeFinset.card = ∑ K ∈ Ks.toFinset, K.card / 2 := by
        rw [← Finset.sum_attach Ks.toFinset (fun K => K.card / 2)]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        have heq : (fM K).edgeFinset.card = (fM K).edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, (fM K).coe_edgeFinset]
        rw [heq, (hfM K).2.2]
      rw [h1, List.sum_toFinset _ hnd]
    exact le_matchingNum_of_hasMatchingOfSize ⟨M_all, hM_le, fun v => by convert hM_deg v, hM_card⟩
  let E_out := H₂.edgeFinset.filter (fun e => ¬ ∃ v ∈ V_all, v ∈ e)
  let E_bdry := H₂.edgeFinset.filter (fun e => ∃ v ∈ V_all, v ∈ e)
  have hE_part : E_bdry.card + E_out.card = H₂.edgeSet.ncard := by
    have h1 := Finset.card_filter_add_card_filter_not (s := H₂.edgeFinset) (p := fun e => ∃ v ∈ V_all, v ∈ e)
    have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
    change E_bdry.card + E_out.card = H₂.edgeFinset.card at h1; omega
  have hnu_ge : (Ks.map (fun K => K.card / 2)).sum + E_out.card ≤ matchingNum G := by
    obtain ⟨MK, hMKle, hMKdeg, hMKcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G V_all)
    let M_out : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_out : Set (Sym2 (Fin N)))
    have hMout_adj : ∀ u v, M_out.Adj u v ↔ s(u, v) ∈ E_out := fun u v => by
      simp only [M_out, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, H₂.ne_of_adj (mem_edgeFinset.mp (Finset.mem_filter.mp h).1)⟩⟩
    have hMout_le : M_out ≤ G := fun u v h => hH₂_le (mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj u v).mp h)).1)
    let M := MK ⊔ M_out
    have hMle : M ≤ G := sup_le (fun u v h => (hMKle h).2.2) hMout_le
    have hMdeg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
      by_cases hvV : v ∈ V_all
      · have hno : ∀ w, ¬ M_out.Adj v w := fun w h =>
          (Finset.mem_filter.mp ((hMout_adj v w).mp h)).2 ⟨v, hvV, Sym2.mem_mk_left v w⟩
        have heq : M.neighborFinset v = MK.neighborFinset v := by
          ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [M, SimpleGraph.sup_adj]
          exact ⟨fun h => h.elim id (fun h2 => absurd h2 (hno w)), Or.inl⟩
        rw [← M.card_neighborFinset_eq_degree, heq, MK.card_neighborFinset_eq_degree]; exact hMKdeg v
      · have hno : ∀ w, ¬ MK.Adj v w := fun w h => hvV (hMKle h).1
        have hsub : M.neighborFinset v ⊆ H₂.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with h1 | h2
          · exact absurd h1 (hno w)
          · exact mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj v w).mp h2)).1
        rw [← M.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [H₂.card_neighborFinset_eq_degree]; exact hH₂_deg v)
    have hdisjE : Disjoint MK.edgeSet M_out.edgeSet := Set.disjoint_left.mpr (fun e h1 h2 => by
      induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at h1 h2
        exact (Finset.mem_filter.mp ((hMout_adj u v).mp h2)).2 ⟨u, (hMKle h1).1, Sym2.mem_mk_left u v⟩)
    have hMout_e : M_out.edgeSet = (E_out : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hMout_adj]
    have hMe : M.edgeSet.ncard = MK.edgeSet.ncard + E_out.card := by
      rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisjE (Set.toFinite _) (Set.toFinite _), hMout_e, Set.ncard_coe_finset]
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => by convert hMdeg v, rfl⟩
    omega
  have hpick_del : ∀ (E₁ : Finset (Sym2 (Fin N))), E₁ ⊆ H₂.edgeFinset →
      ∃ U₁ : Finset (Fin N), U₁.card = E₁.card ∧ (deleteVertsEdges H₂ U₁).edgeFinset = H₂.edgeFinset \ E₁ := by
    intro E₁ hE₁
    have hex_end : ∀ e : {e // e ∈ E₁}, ∃ v : Fin N, v ∈ e.1 := fun e => by
      rcases e.1 with ⟨u, v⟩; exact ⟨u, Sym2.mem_mk_left u v⟩
    choose fv hfv using hex_end
    have hfv_inj : Function.Injective fv := fun e₁ e₂ hEq => by
      by_contra hne
      have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
      have hm2 : e₂.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₂.2)
      obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
      obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (hfv e₂)
      have hadj1 : H₂.Adj (fv e₁) w₁ := by rw [hw₁, mem_edgeSet] at hm1; exact hm1
      have hadj2 : H₂.Adj (fv e₁) w₂ := by rw [hw₂, ← hEq, mem_edgeSet] at hm2; exact hm2
      have hw12 : w₁ ≠ w₂ := fun h => hne (Subtype.ext (hw₁.trans (by rw [h, hEq, ← hw₂])))
      have h2le : 2 ≤ H₂.degree (fv e₁) := by
        rw [← H₂.card_neighborFinset_eq_degree]
        have hsub : ({w₁, w₂} : Finset (Fin N)) ⊆ H₂.neighborFinset (fv e₁) := by
          intro z hz; rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz2; exact hadj1; rw [Finset.mem_singleton.mp hz2]; exact hadj2
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hw12] at hle; exact hle
      have := hH₂_deg (fv e₁); omega
    let U₁ := (Finset.univ : Finset {e // e ∈ E₁}).image fv
    refine ⟨U₁, by rw [Finset.card_image_of_injective _ hfv_inj, Finset.card_univ, Fintype.card_coe], ?_⟩
    ext e; simp only [mem_edgeFinset, Finset.mem_sdiff]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, deleteVertsEdges]
      constructor
      · rintro ⟨hH, hxU, hyU⟩; refine ⟨hH, fun hE => ?_⟩
        have hmemU : fv ⟨s(x, y), hE⟩ ∈ U₁ := Finset.mem_image.mpr ⟨⟨s(x, y), hE⟩, Finset.mem_univ _, rfl⟩
        rcases Sym2.mem_iff.mp (hfv ⟨s(x, y), hE⟩) with h1 | h2
        · exact hxU (h1 ▸ hmemU)
        · exact hyU (h2 ▸ hmemU)
      · rintro ⟨hH, hnotE⟩
        have huniq : ∀ u w, H₂.Adj u w → u ∈ U₁ → s(u, w) ∈ E₁ := fun u w huw huU => by
          rcases Finset.mem_image.mp huU with ⟨e₁, _, huEq⟩
          obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
          have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
          have hadj1 : H₂.Adj u w₁ := by rw [hw₁, huEq, mem_edgeSet] at hm1; exact hm1
          have hww : w₁ = w := by
            by_contra hne
            have h2le : 2 ≤ H₂.degree u := by
              rw [← H₂.card_neighborFinset_eq_degree]
              have hsub : ({w₁, w} : Finset (Fin N)) ⊆ H₂.neighborFinset u := by
                intro z hz; rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz2; exact hadj1; rw [Finset.mem_singleton.mp hz2]; exact huw
              have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; exact hle
            have := hH₂_deg u; omega
          have heq : e₁.1 = s(u, w) := hw₁.trans (by rw [huEq, hww])
          exact heq ▸ e₁.2
        refine ⟨hH, fun hx => hnotE (huniq x y hH hx), fun hy => hnotE (by rw [Sym2.eq_swap]; exact huniq y x hH.symm hy)⟩
  by_cases hcase : k₁ ≤ E_out.card
  · obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq hcase
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ (Subset.trans hE₁sub (Finset.filter_subset _ _))
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset (Subset.trans hE₁sub (Finset.filter_subset _ _)), hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_eq : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = E_bdry.card := by
      unfold bdryEdgeCount; rw [hU₁ef]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, E_bdry]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun he1 => (Finset.mem_filter.mp (hE₁sub he1)).2 h2⟩, h2⟩⟩
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inl (by omega)⟩
  · have hrem : k₁ - E_out.card ≤ E_bdry.card := by omega
    obtain ⟨E₂, hE₂sub, hE₂card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj12 : Disjoint E_out E₂ :=
      Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hE₂sub h2)).2)
    let E₁ := E_out ∪ E₂
    have hE₁sub : E₁ ⊆ H₂.edgeFinset := Finset.union_subset (Finset.filter_subset _ _) (Subset.trans hE₂sub (Finset.filter_subset _ _))
    have hE₁card : E₁.card = k₁ := by rw [Finset.card_union_of_disjoint hdisj12, hE₂card]; omega
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ hE₁sub
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset hE₁sub, hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_all : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = (deleteVertsEdges H₂ U₁).edgeSet.ncard := by
      unfold bdryEdgeCount; rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset]
      congr 1; rw [Finset.filter_eq_self]
      intro e he; rw [hU₁ef] at he; rcases Finset.mem_sdiff.mp he with ⟨heH, hnotE1⟩
      by_contra hno; exact hnotE1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hno⟩))
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inr hbdry_all⟩

end Erdos561
