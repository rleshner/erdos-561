module

public import Erdos561.Gap2.CaseII.Gap2CaseIIABPeel

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma card_crossEdges_sum_disj_le {N : ℕ} (G : SimpleGraph (Fin N))
    (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N)))
    (_hST : Disjoint S T)
    (hCs_sub : ∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T))
    (hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id) :
    (∑ C ∈ Cs, (crossEdges G C S).card) + (crossEdges G S T).card ≤ ∑ v ∈ S, G.degree v := by
  have h1 : ∀ C ∈ Cs, (crossEdges G C S).card = ∑ v ∈ S, (C.filter (G.Adj v)).card := fun C _ => by
    rw [crossEdges_symm, card_crossEdges_eq_sum]
  have h2 : (crossEdges G S T).card = ∑ v ∈ S, (T.filter (G.Adj v)).card :=
    card_crossEdges_eq_sum G S T
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v hv => ?_)
  rw [← G.card_neighborFinset_eq_degree]
  have hdisj_C : (Cs : Set (Finset (Fin N))).PairwiseDisjoint (fun C => C.filter (G.Adj v)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hCs_disj hC₁ hC₂ hne)
  rw [← Finset.card_biUnion hdisj_C]
  have hdisj_T : Disjoint (Cs.biUnion (fun C => C.filter (G.Adj v))) (T.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases Finset.mem_biUnion.mp hw1 with ⟨C, hC, hwC⟩
    have hnotST := (Finset.mem_sdiff.mp (hCs_sub C hC (Finset.mem_filter.mp hwC).1)).2
    exact hnotST (Finset.mem_union_right _ (Finset.mem_filter.mp hw2).1)
  rw [← Finset.card_union_of_disjoint hdisj_T]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [mem_neighborFinset]
  rcases Finset.mem_union.mp hw with hw1 | hw2
  · rcases Finset.mem_biUnion.mp hw1 with ⟨C, _, hwC⟩
    exact (Finset.mem_filter.mp hwC).2
  · exact (Finset.mem_filter.mp hw2).2

private lemma bdryDef_eq_crossEdges_add {N M : ℕ} (G : SimpleGraph (Fin N))
    (S T C : Finset (Fin N)) (hST : Disjoint S T) (hC_sub : C ⊆ Finset.univ \ (S ∪ T))
    (hC_comp : ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C)
    (hC_deg : ∀ v ∈ C, G.degree v = M) :
    bdryDef G M C = (crossEdges G C S).card + (crossEdges G C T).card := by
  have hpt : ∀ v ∈ C, M - degIn G C v = (S.filter (G.Adj v)).card + (T.filter (G.Adj v)).card := by
    intro v hv
    rw [← hC_deg v hv, ← G.card_neighborFinset_eq_degree]
    unfold degIn
    have hunion : C.filter (G.Adj v) ∪ (S ∪ T).filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hadj
        by_cases hwST : w ∈ S ∪ T
        · exact Or.inr ⟨Finset.mem_union.mp hwST, hadj⟩
        · exact Or.inl ⟨hC_comp v hv w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwST⟩) hadj, hadj⟩
    have hdisj1 : Disjoint (C.filter (G.Adj v)) ((S ∪ T).filter (G.Adj v)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (hC_sub (Finset.mem_filter.mp h1).1)).2 (Finset.mem_filter.mp h2).1
    have hdisj2 : Disjoint (S.filter (G.Adj v)) (T.filter (G.Adj v)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST
    have hunion2 : S.filter (G.Adj v) ∪ T.filter (G.Adj v) = (S ∪ T).filter (G.Adj v) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj1, ← hunion2, Finset.card_union_of_disjoint hdisj2]
    exact Nat.add_sub_cancel_left _ _
  unfold bdryDef
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← card_crossEdges_eq_sum, ← card_crossEdges_eq_sum]

/-- Extract the deficient components after orienting the two color bounds.
The parity assumption excludes edges from a deficient component into the second barrier set. -/
theorem exists_ab_oriented_comps {N M α β : ℕ} {G : SimpleGraph (Fin N)}
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hsum : α + β = M)
    (orientation : (Odd M ∧ Even β) ∨ (Even M ∧ α ≤ β))
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum := by
  obtain ⟨S, T, Cs, hST, hCs_sub, _, hCs_disj, hCs_comp, hCs_deg, _, hCs_par, hdef_ub⟩ :=
    lovasz_ab_factor_criterion_deficiency N G α β hα1 hβ1 (by rw [hsum]; exact hdeg) hnoCol
  obtain ⟨A, htau_A⟩ := tauAB_le_gadget_deficiency G α β (by rw [hsum]; exact hdeg)
  have htau_def : (tauAB G α β : ℤ) + lovaszA G α β S T ≤ (Cs.card : ℤ) + 1 := by
    have h1 := hdef_ub A; linarith only [htau_A, h1]
  have hS_edges := card_crossEdges_sum_disj_le G S T Cs hST hCs_sub hCs_disj
  have hT_edges : (∑ C ∈ Cs, (crossEdges G C T).card) + (crossEdges G S T).card ≤ ∑ v ∈ T, G.degree v := by
    have h1 := card_crossEdges_sum_disj_le G T S Cs hST.symm
      (fun C hC => by have := hCs_sub C hC; rwa [Finset.union_comm]) hCs_disj
    rwa [crossEdges_symm G T S] at h1
  have hS_deg_le : ∑ v ∈ S, G.degree v ≤ M * S.card := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, M := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = M * S.card := by simp [mul_comm]
  have hT_min_le : β * (∑ v ∈ T, G.degree v) ≤ M * ∑ v ∈ T, min (G.degree v) β := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hv := hdeg v
    by_cases h : G.degree v ≤ β
    · rw [min_eq_left h]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [min_eq_right (by omega), mul_comm]; exact Nat.mul_le_mul_right β hv
  have hcomb : (∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card)) +
      M * (crossEdges G S T).card ≤ M * (α * S.card + ∑ v ∈ T, min (G.degree v) β) := by
    have h1 : α * ((∑ C ∈ Cs, (crossEdges G C S).card) + (crossEdges G S T).card) ≤ α * (M * S.card) :=
      Nat.mul_le_mul_left α (le_trans hS_edges hS_deg_le)
    have h2 : β * ((∑ C ∈ Cs, (crossEdges G C T).card) + (crossEdges G S T).card) ≤
        M * ∑ v ∈ T, min (G.degree v) β :=
      le_trans (Nat.mul_le_mul_left β hT_edges) hT_min_le
    rw [Nat.mul_add, Finset.mul_sum] at h1 h2
    rw [Finset.sum_add_distrib]
    have hM_mul : M * (crossEdges G S T).card = α * (crossEdges G S T).card + β * (crossEdges G S T).card := by
      rw [← hsum, Nat.add_mul]
    have hM_S : M * (α * S.card) = α * (M * S.card) := by ring
    rw [Nat.mul_add, hM_mul, hM_S]; omega
  let Qs : Finset (Finset (Fin N)) :=
    Cs.filter (fun C => α * (crossEdges G C S).card + β * (crossEdges G C T).card < M)
  have hbdry_eq : ∀ C ∈ Cs, bdryDef G M C = (crossEdges G C S).card + (crossEdges G C T).card := fun C hC =>
    bdryDef_eq_crossEdges_add G S T C hST (hCs_sub C hC) (hCs_comp C hC) (fun v hv => by rw [← hsum]; exact hCs_deg C hC v hv)
  have hhand_C : ∀ C ∈ Cs, 2 * (inducedOn G C).edgeSet.ncard + bdryDef G M C = M * C.card := fun C hC => by
    have h2e := inducedOn_twice_edges G C
    have hdeg_sum : ∑ v ∈ C, degIn G C v + bdryDef G M C = M * C.card := by
      unfold bdryDef
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ C, (degIn G C v + (M - degIn G C v))
          = ∑ _v ∈ C, M := Finset.sum_congr rfl (fun v hv => by
              have hle : degIn G C v ≤ M := by
                have h1 : degIn G C v ≤ G.degree v := by
                  rw [← G.card_neighborFinset_eq_degree]; unfold degIn
                  exact Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2)
                have h2 := hCs_deg C hC v hv; omega
              omega)
        _ = M * C.card := by simp [mul_comm]
    omega
  have hQ_props : ∀ C ∈ Qs,
      (crossEdges G C T).card = 0 ∧ 2 * ((M - bdryDef G M C) / 2) = M - bdryDef G M C ∧
      bdryDef G M C = (crossEdges G C S).card ∧
      (inducedOn G C).edgeSet.ncard = M * (C.card / 2) + (M - bdryDef G M C) / 2 := by
    intro C hCQ
    have ⟨hC, hlt⟩ := Finset.mem_filter.mp hCQ
    have hb_eq := hbdry_eq C hC
    have hhC := hhand_C C hC
    obtain ⟨r, hr⟩ := hCs_par C hC
    have heT0 : (crossEdges G C T).card = 0 := by
      by_contra hne
      have bound := Nat.le_mul_of_pos_right β (by omega : 0 < (crossEdges G C T).card)
      have heS0 : (crossEdges G C S).card = 0 := by
        by_contra hS
        have := Nat.le_mul_of_pos_right α (by omega : 0 < (crossEdges G C S).card)
        omega
      rcases orientation with ⟨_, p, hp⟩ | ⟨⟨k, hk⟩, order⟩
      · have hβC : β * C.card = 2 * (p * C.card) := by rw [hp]; ring
        omega
      · have hMC : M * C.card = 2 * (k * C.card) := by rw [hk]; ring
        have hT2 : 2 ≤ (crossEdges G C T).card := by omega
        have := Nat.mul_le_mul_left β hT2
        omega
    have hb_eqS : bdryDef G M C = (crossEdges G C S).card := by omega
    have hC_odd : Odd C.card := by
      by_contra even
      obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp even
      have hMCard : M * C.card = 2 * (M * q) := by rw [hq]; ring
      have hβCard : β * C.card = 2 * (β * q) := by rw [hq]; ring
      omega
    obtain ⟨q, hq⟩ := hC_odd
    have hMCard : M * C.card = 2 * (M * q) + M := by rw [hq]; ring
    have hsmall := Nat.le_mul_of_pos_right (bdryDef G M C) hα1
    rw [Nat.mul_comm] at hsmall
    have hbound : bdryDef G M C ≤ M := by rw [← hb_eqS] at hlt; omega
    have hhalf : C.card / 2 = q := by omega
    rw [hhalf]
    exact ⟨heT0, by omega, hb_eqS, by omega⟩
  have hsum_Z : (M : ℤ) * ((Cs.card : ℤ) - lovaszA G α β S T) ≤
      2 * (∑ C ∈ Qs, ((M - bdryDef G M C) / 2 : ℕ) : ℕ) := by
    have hcomb_Z : ((∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) ≤
        (M : ℤ) * lovaszA G α β S T := by
      unfold lovaszA
      have h1 : ((∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) +
          (M : ℤ) * ((crossEdges G S T).card : ℤ) ≤
          (M : ℤ) * ((α : ℤ) * (S.card : ℤ) + ∑ v ∈ T, (min (G.degree v) β : ℤ)) := by
        exact_mod_cast hcomb
      linarith only [h1]
    have hdiff : (M : ℤ) * (Cs.card : ℤ) -
        ((∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) =
        ∑ C ∈ Cs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, mul_comm]
    have hsplit : ∑ C ∈ Cs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) =
        (∑ C ∈ Qs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ))) +
        (∑ C ∈ Cs \ Qs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ))) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hnonpos : ∑ C ∈ Cs \ Qs,
        ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun C hC => ?_)
      have h1 := (Finset.mem_sdiff.mp hC).1
      have h2 := (Finset.mem_sdiff.mp hC).2
      have hge : M ≤ α * (crossEdges G C S).card + β * (crossEdges G C T).card := by
        by_contra hlt; push Not at hlt; exact h2 (Finset.mem_filter.mpr ⟨h1, hlt⟩)
      have hgeZ : (M : ℤ) ≤ ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) := by
        exact_mod_cast hge
      linarith only [hgeZ]
    have hQ_le : ∑ C ∈ Qs,
        ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) ≤
        ∑ C ∈ Qs, (2 * ((M - bdryDef G M C) / 2 : ℕ) : ℤ) := by
      refine Finset.sum_le_sum (fun C hCQ => ?_)
      obtain ⟨heT0, hhalf, hb_eqS, _⟩ := hQ_props C hCQ
      have hlt := (Finset.mem_filter.mp hCQ).2
      have hle_nat : M - (α * (crossEdges G C S).card + β * (crossEdges G C T).card) ≤
          2 * ((M - bdryDef G M C) / 2) := by
        rw [heT0, mul_zero, add_zero, ← hb_eqS]
        have h1 : bdryDef G M C ≤ α * bdryDef G M C := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hle_Z : ((M - (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) ≤
          (2 * ((M - bdryDef G M C) / 2 : ℕ) : ℤ) := by exact_mod_cast hle_nat
      have hsub_Z : (M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) =
          ((M - (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) := by
        exact (Nat.cast_sub (le_of_lt hlt)).symm
      rw [hsub_Z]; exact hle_Z
    have hsum_cast : ∑ C ∈ Qs, (2 * ((M - bdryDef G M C) / 2 : ℕ) : ℤ) =
        2 * (∑ C ∈ Qs, ((M - bdryDef G M C) / 2 : ℕ) : ℕ) := by
      rw [← Finset.mul_sum, Nat.cast_sum]
    linarith only [hcomb_Z, hdiff, hsplit, hnonpos, hQ_le, hsum_cast]
  refine ⟨Qs.toList, Qs.nodup_toList, ?_, ?_, ?_⟩
  · refine Qs.nodup_toList.pairwise_of_forall_ne (fun K₁ hK₁ K₂ hK₂ hne => ?_)
    exact hCs_disj (Finset.mem_filter.mp (Finset.mem_toList.mp hK₁)).1
      (Finset.mem_filter.mp (Finset.mem_toList.mp hK₂)).1 hne
  · intro K hK
    exact (hQ_props K (Finset.mem_toList.mp hK)).2.2.2
  · have hmap : (Qs.toList.map (fun K => (M - bdryDef G M K) / 2)).sum =
        ∑ K ∈ Qs, (M - bdryDef G M K) / 2 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hmap]
    have hZ : (M : ℤ) * ((tauAB G α β - 1 : ℕ) : ℤ) ≤
        2 * (∑ C ∈ Qs, ((M - bdryDef G M C) / 2 : ℕ) : ℕ) := by
      by_cases htau0 : tauAB G α β = 0
      · rw [htau0]; simp only [Nat.zero_sub, Nat.cast_zero, mul_zero]
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · have h1 : ((tauAB G α β - 1 : ℕ) : ℤ) = (tauAB G α β : ℤ) - 1 := by omega
        rw [h1]
        have hM0 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
        have h2 : (M : ℤ) * ((tauAB G α β : ℤ) - 1) ≤ (M : ℤ) * ((Cs.card : ℤ) - lovaszA G α β S T) :=
          mul_le_mul_of_nonneg_left (by linarith only [htau_def]) hM0
        linarith only [h2, hsum_Z]
    exact_mod_cast hZ

/-- **Universal Even-`M` Odd-Odd Component Extraction**:
For even `M = α + β` (`Odd α, Odd β, 1 ≤ α ≤ β`, `Δ(G) ≤ M`, `¬ HasABColoring G α β`),
extracts pairwise disjoint `Ks` with
`(inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2` and
`M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum`. -/
theorem exists_ab_evenM_comps {N M α β : ℕ} {G : SimpleGraph (Fin N)}
    (hM_even : Even M) (hα1 : 1 ≤ α) (hα_le_β : α ≤ β) (hsum : α + β = M)
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum :=
  exists_ab_oriented_comps hα1 (hα1.trans hα_le_β) hsum (Or.inr ⟨hM_even, hα_le_β⟩) hdeg hnoCol

end

end Erdos561
