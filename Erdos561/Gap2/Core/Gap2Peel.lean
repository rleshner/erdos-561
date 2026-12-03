module

public import Erdos561.Engine.IteratedLovasz

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Basic `HasABColoring` & `tauAB` Helpers -/

lemma hasABColoring_zero_left {N : ℕ} {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] {β : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v ≤ β) : HasABColoring H 0 β := by
  refine ⟨⊥, bot_le, fun v => by simp, fun v => ?_⟩
  have hsub : (H \ ⊥).neighborFinset v ⊆ H.neighborFinset v := fun w hw => by
    rw [mem_neighborFinset, sdiff_adj] at hw; rw [mem_neighborFinset]; exact hw.1
  calc (H \ ⊥).degree v = ((H \ ⊥).neighborFinset v).card := ((H \ ⊥).card_neighborFinset_eq_degree v).symm
    _ ≤ (H.neighborFinset v).card := Finset.card_le_card hsub
    _ = H.degree v := H.card_neighborFinset_eq_degree v
    _ ≤ β := hdeg v

lemma hasABColoring_zero_right {N : ℕ} {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] {α : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v ≤ α) : HasABColoring H α 0 :=
  (hasABColoring_comm H α 0).mpr (hasABColoring_zero_left hdeg)

lemma tauAB_eq_zero_of_hasABColoring {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (hcol : HasABColoring H α β) : tauAB H α β = 0 := by
  have h0 : deleteVertsEdges H ∅ = H := by
    ext x y; simp [deleteVertsEdges]
  have hle : tauAB H α β ≤ (∅ : Finset (Fin N)).card :=
    tauAB_le_of_coloring (h0.symm ▸ hcol)
  simpa using hle

/-- If `∀ v, H.degree v < α + β`, then `HasABColoring H α β`. -/
theorem hasABColoring_of_deg_lt_add {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v < α + β) : HasABColoring H α β := by
  by_cases hα : α = 0
  · subst hα; exact hasABColoring_zero_left (fun v => by have := hdeg v; omega)
  · by_cases hβ : β = 0
    · subst hβ; exact hasABColoring_zero_right (fun v => by have := hdeg v; omega)
    · by_contra hno
      obtain ⟨S, T, Cs, hST, _, hCne, _, _, hCdeg, hlov, _⟩ :=
        lovasz_ab_factor_criterion_parity N H α β (by omega) (by omega)
          (fun v => le_of_lt (hdeg v)) hno
      have hCs0 : Cs = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨v, hv⟩ := hCne C hC
        have h1 := hCdeg C hC v hv
        have h2 := hdeg v
        omega
      have hineq := lovaszA_ineq H α β (fun v => le_of_lt (hdeg v)) S T hST
      have hnn : (0 : ℤ) ≤ lovaszA H α β S T := by
        have hpos : (0 : ℤ) < ((α + β : ℕ) : ℤ) := by omega
        have h0 : (0 : ℤ) ≤ ((α + β : ℕ) : ℤ) * lovaszA H α β S T := by
          have : (0 : ℤ) ≤ (α : ℤ) * (crossEdges H S (Finset.univ \ (S ∪ T))).card +
              (β : ℤ) * (crossEdges H T (Finset.univ \ (S ∪ T))).card := by positivity
          linarith
        nlinarith
      rw [hCs0, Finset.card_empty] at hlov
      omega

/-- Deleting one vertex drops `tauAB` by at most `1`. -/
lemma tauAB_le_deleteVertexEdges_succ {N : ℕ} (H : SimpleGraph (Fin N)) (v : Fin N) (α β : ℕ) :
    tauAB H α β ≤ tauAB (deleteVertexEdges H v) α β + 1 := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB (deleteVertexEdges H v) α β
  have heq : deleteVertsEdges (deleteVertexEdges H v) U = deleteVertsEdges H (insert v U) := by
    ext x y
    simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]
    tauto
  rw [heq] at hUcol
  calc tauAB H α β ≤ (insert v U).card := tauAB_le_of_coloring hUcol
    _ ≤ U.card + 1 := Finset.card_insert_le v U
    _ = tauAB (deleteVertexEdges H v) α β + 1 := by rw [hUcard]

/-! ### 2. Matching Parity & Existence of a Max-Degree Vertex with `ν(H - v) = ν(H)` -/

private lemma crossEdges_mono_graph {N : ℕ} {M H : SimpleGraph (Fin N)} (hMH : M ≤ H)
    (A B : Finset (Fin N)) :
    (crossEdges M A B).card ≤ (crossEdges H A B).card := by
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨hp.1, hMH hp.2⟩

private lemma crossEdges_biUnion_left {N : ℕ} (H : SimpleGraph (Fin N))
    (Cs : Finset (Finset (Fin N))) (hdisj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id)
    (B : Finset (Fin N)) :
    (crossEdges H (Cs.biUnion id) B).card = ∑ C ∈ Cs, (crossEdges H C B).card := by
  have heq : crossEdges H (Cs.biUnion id) B = Cs.biUnion (fun C => crossEdges H C B) := by
    ext ⟨u, v⟩
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨⟨C, hC, huC⟩, hvB⟩, hadj⟩; exact ⟨C, hC, ⟨⟨huC, hvB⟩, hadj⟩⟩
    · rintro ⟨C, hC, ⟨⟨huC, hvB⟩, hadj⟩⟩; exact ⟨⟨⟨C, hC, huC⟩, hvB⟩, hadj⟩
  rw [heq, Finset.card_biUnion]
  intro C₁ hC₁ C₂ hC₂ hne
  change Disjoint (crossEdges H C₁ B) (crossEdges H C₂ B)
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) h1.1.1 h2.1.1

private lemma sum_deg_eq_crossEdges_C_S_T {N : ℕ} (H : SimpleGraph (Fin N))
    {S T C : Finset (Fin N)} (hST : Disjoint S T) (hCsub : C ⊆ Finset.univ \ (S ∪ T))
    (hCcomp : ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), H.Adj u w → w ∈ C) :
    ∑ v ∈ C, H.degree v = (crossEdges H C C).card + (crossEdges H C S).card + (crossEdges H C T).card := by
  have h1 : ∑ v ∈ C, H.degree v = (crossEdges H C Finset.univ).card :=
    sum_degree_eq_crossEdges_univ H C
  have h2 : crossEdges H C Finset.univ = crossEdges H C C ∪ crossEdges H C S ∪ crossEdges H C T := by
    ext ⟨u, v⟩
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union]
    constructor
    · rintro ⟨huC, hadj⟩
      by_cases hvS : v ∈ S
      · exact Or.inl (Or.inr ⟨⟨huC, hvS⟩, hadj⟩)
      · by_cases hvT : v ∈ T
        · exact Or.inr ⟨⟨huC, hvT⟩, hadj⟩
        · have hvY : v ∈ Finset.univ \ (S ∪ T) := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
            exact ⟨hvS, hvT⟩
          exact Or.inl (Or.inl ⟨⟨huC, hCcomp u huC v hvY hadj⟩, hadj⟩)
    · rintro ((⟨⟨huC, _⟩, hadj⟩ | ⟨⟨huC, _⟩, hadj⟩) | ⟨⟨huC, _⟩, hadj⟩) <;> exact ⟨huC, hadj⟩
  have hCS : Disjoint C S := Finset.disjoint_left.mpr (fun v hvC hvS => by
    have := (Finset.mem_sdiff.mp (hCsub hvC)).2; exact this (Finset.mem_union_left _ hvS))
  have hCT : Disjoint C T := Finset.disjoint_left.mpr (fun v hvC hvT => by
    have := (Finset.mem_sdiff.mp (hCsub hvC)).2; exact this (Finset.mem_union_right _ hvT))
  have hd1 : Disjoint (crossEdges H C C) (crossEdges H C S) := Finset.disjoint_left.mpr (fun p h1 h2 => by
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hCS h1.1.2 h2.1.2)
  have hd2 : Disjoint (crossEdges H C C ∪ crossEdges H C S) (crossEdges H C T) :=
    Finset.disjoint_left.mpr (fun p h1 h2 => by
      simp only [crossEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at h1 h2
      rcases h1 with h1 | h1
      · exact Finset.disjoint_left.mp hCT h1.1.2 h2.1.2
      · exact Finset.disjoint_left.mp hST h1.1.2 h2.1.2)
  rw [h1, h2, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

set_option maxHeartbeats 400000 in
/-- **Key Lemma for Lemma A**: If `1 ≤ α`, `1 ≤ β`, `∀ v, H.degree v ≤ α + β`, and
`¬ HasABColoring H α β`, then there exists a vertex `v` of maximum degree `α + β`
such that deleting `v` does NOT decrease the matching number: `ν(H - v) = ν(H)`. -/
theorem exists_maxDeg_nu_eq_of_not_hasABColoring {N α β : ℕ} {H : SimpleGraph (Fin N)}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hdeg : ∀ v : Fin N, H.degree v ≤ α + β)
    (hno : ¬ HasABColoring H α β) :
    ∃ v : Fin N, H.degree v = α + β ∧ matchingNum (deleteVertexEdges H v) = matchingNum H := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  by_cases hex : ∃ v : Fin N, H.degree v = α + β ∧ M.degree v = 0
  · obtain ⟨v, hdv, hMv0⟩ := hex
    refine ⟨v, hdv, le_antisymm (matchingNum_deleteVertexEdges_le H v) ?_⟩
    rw [← hMcard]
    refine le_matchingNum_of_hasMatchingOfSize ⟨M, ?_, hMdeg, rfl⟩
    intro x y hxy
    refine ⟨hMle hxy, ?_, ?_⟩
    · rintro rfl
      have hpos : 1 ≤ M.degree x := by
        rw [← M.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hxy⟩
      omega
    · rintro rfl
      have hpos : 1 ≤ M.degree y := by
        rw [← M.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset ..).mpr hxy.symm⟩
      omega
  · -- Contradiction: every degree-(α + β) vertex is covered by `M` (`M.degree v = 1`).
    exfalso
    push Not at hex
    have hMcov : ∀ v : Fin N, H.degree v = α + β → M.degree v = 1 := fun v hv => by
      have h1 := hMdeg v; have h2 := hex v hv; omega
    -- Sub-helper: `Δ(H \ M) ≤ α + β - 1`.
    have hHM_deg : ∀ v : Fin N, (H \ M).degree v ≤ α + β - 1 := fun v => by
      have hpart : (H \ M).degree v + M.degree v = H.degree v := by
        rw [← (H \ M).card_neighborFinset_eq_degree, ← M.card_neighborFinset_eq_degree,
            ← H.card_neighborFinset_eq_degree]
        have hu : (H \ M).neighborFinset v ∪ M.neighborFinset v = H.neighborFinset v := by
          ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
          exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hMle h2),
                 fun h => by by_cases hM : M.Adj v w; exact Or.inr hM; exact Or.inl ⟨h, hM⟩⟩
        have hd : Disjoint ((H \ M).neighborFinset v) (M.neighborFinset v) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          rw [mem_neighborFinset, sdiff_adj] at h1; rw [mem_neighborFinset] at h2
          exact h1.2 h2
        rw [← Finset.card_union_of_disjoint hd, hu]
      by_cases htop : H.degree v = α + β
      · have := hMcov v htop; omega
      · have := hdeg v; omega
    -- Helper: combining an `(a, b)`-coloring of `H \ M` with `M` yields an `(a + 1, b)`-coloring of `H`.
    have hadd_M_left : ∀ a b : ℕ, HasABColoring (H \ M) a b → HasABColoring H (a + 1) b := by
      intro a b ⟨R', hR'le, hR'deg, hB'deg⟩
      refine ⟨R' ⊔ M, sup_le (le_trans hR'le sdiff_le) hMle, fun v => ?_, fun v => ?_⟩
      · have hsub : (R' ⊔ M).neighborFinset v ⊆ R'.neighborFinset v ∪ M.neighborFinset v := by
          intro w hw; simp only [Finset.mem_union, mem_neighborFinset, sup_adj] at hw ⊢; exact hw
        calc (R' ⊔ M).degree v = ((R' ⊔ M).neighborFinset v).card :=
                ((R' ⊔ M).card_neighborFinset_eq_degree v).symm
          _ ≤ (R'.neighborFinset v ∪ M.neighborFinset v).card := Finset.card_le_card hsub
          _ ≤ (R'.neighborFinset v).card + (M.neighborFinset v).card := Finset.card_union_le _ _
          _ = R'.degree v + M.degree v := by rw [R'.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree]
          _ ≤ a + 1 := Nat.add_le_add (hR'deg v) (hMdeg v)
      · have hsub : (H \ (R' ⊔ M)).neighborFinset v ⊆ ((H \ M) \ R').neighborFinset v := by
          intro w hw; simp only [mem_neighborFinset, sdiff_adj, sup_adj, not_or] at hw ⊢
          exact ⟨⟨hw.1, hw.2.2⟩, hw.2.1⟩
        calc (H \ (R' ⊔ M)).degree v = ((H \ (R' ⊔ M)).neighborFinset v).card :=
                ((H \ (R' ⊔ M)).card_neighborFinset_eq_degree v).symm
          _ ≤ (((H \ M) \ R').neighborFinset v).card := Finset.card_le_card hsub
          _ = ((H \ M) \ R').degree v := ((H \ M) \ R').card_neighborFinset_eq_degree v
          _ ≤ b := hB'deg v
    -- Case split on parities of `α` and `β`.
    rcases Nat.even_or_odd α with ⟨p, hp⟩ | ⟨p, hp⟩
    · rcases Nat.even_or_odd β with ⟨q, hq⟩ | ⟨q, hq⟩
      · -- Even α, Even β: directly colorable!
        have hcol := hasABColoring_even_even H p q (fun v => by have := hdeg v; omega)
        rw [show 2 * p = α by omega, show 2 * q = β by omega] at hcol
        exact hno hcol
      · -- Even α, Odd β: `H \ M` has `(2p, 2q)`-coloring, add `M` to Blue!
        have hcol' := hasABColoring_even_even (H \ M) p q (fun v => by have := hHM_deg v; omega)
        have hcol'' := hadd_M_left (2 * q) (2 * p) ((hasABColoring_comm _ _ _).mp hcol')
        have hcol := (hasABColoring_comm H _ _).mp hcol''
        rw [show 2 * p = α by omega, show 2 * q + 1 = β by omega] at hcol
        exact hno hcol
    · rcases Nat.even_or_odd β with ⟨q, hq⟩ | ⟨q, hq⟩
      · -- Odd α, Even β: `H \ M` has `(2p, 2q)`-coloring, add `M` to Red!
        have hcol' := hasABColoring_even_even (H \ M) p q (fun v => by have := hHM_deg v; omega)
        have hcol := hadd_M_left (2 * p) (2 * q) hcol'
        rw [show 2 * p + 1 = α by omega, show 2 * q = β by omega] at hcol
        exact hno hcol
      · -- Odd α, Odd β: if `α = 1` or `β = 1`, `H \ M` is trivially `(0, β)` or `(α, 0)` colorable;
        -- otherwise `2 ≤ α` and `2 ≤ β`, and Lovász parity contradicts `M` covering `V_{α+β}`!
        have hα2 : 2 ≤ α := by
          by_contra hlt; push Not at hlt
          have h1 : α = 1 := by omega
          subst h1
          exact hno (hadd_M_left 0 β (hasABColoring_zero_left (fun v => by
            have hle := hHM_deg v; rw [Nat.add_sub_cancel_left] at hle; exact hle)))
        have hβ2 : 2 ≤ β := by
          by_contra hlt; push Not at hlt
          have h1 : β = 1 := by omega
          subst h1
          have hcol' := hasABColoring_zero_left (H := H \ M) (β := α) (fun v => by
            have hle := hHM_deg v; rw [Nat.add_sub_cancel] at hle; exact hle)
          exact hno ((hasABColoring_comm H α 1).mpr (hadd_M_left 0 α hcol'))
        have hodd_β : Odd β := ⟨q, hq⟩
        obtain ⟨S, T, Cs, hST, hCsub, _, hCdisj, hCcomp, hCdeg, hlov, hCpar⟩ :=
          lovasz_ab_factor_criterion_parity N H α β hα hβ hdeg hno
        set C_all := Cs.biUnion id
        have hCall_sub : C_all ⊆ Finset.univ \ (S ∪ T) := by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvC⟩; exact hCsub C hC hvC
        -- Per-component parity & edge/matching counts
        let pS : Finset (Fin N) → ℕ := fun C => (crossEdges M C S).card
        let pT : Finset (Fin N) → ℕ := fun C => (crossEdges M C T).card
        let eS : Finset (Fin N) → ℕ := fun C => (crossEdges H C S).card
        let eT : Finset (Fin N) → ℕ := fun C => (crossEdges H C T).card
        have hpS_le : ∀ C, pS C ≤ eS C := fun C => crossEdges_mono_graph hMle C S
        have hpT_le : ∀ C, pT C ≤ eT C := fun C => crossEdges_mono_graph hMle C T
        have hC_e_even : ∀ C ∈ Cs, Even (eS C + eT C) := by
          intro C hC
          have hsum := sum_deg_eq_crossEdges_C_S_T H hST (hCsub C hC) (hCcomp C hC)
          have hdeg_sum : ∑ v ∈ C, H.degree v = (α + β) * C.card := by
            rw [Finset.sum_congr rfl (fun v hv => hCdeg C hC v hv), Finset.sum_const, smul_eq_mul, mul_comm]
          have hself := crossEdges_self_even H C
          have hab_even : α + β = 2 * (p + q + 1) := by omega
          rcases hself with ⟨s, hs⟩
          dsimp only [eS, eT]
          rw [hdeg_sum, hab_even, mul_assoc] at hsum
          exact ⟨(p + q + 1) * C.card - s, by omega⟩
        have hC_p_par : ∀ C ∈ Cs, C.card % 2 = (pS C + pT C) % 2 := by
          intro C hC
          have hcompM : ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), M.Adj u w → w ∈ C :=
            fun u hu w hw hadj => hCcomp C hC u hu w hw (hMle hadj)
          have hsum := sum_deg_eq_crossEdges_C_S_T M hST (hCsub C hC) hcompM
          have hdeg_sum : ∑ v ∈ C, M.degree v = C.card := by
            rw [Finset.sum_congr rfl (fun v hv => hMcov v (hCdeg C hC v hv)), Finset.sum_const, smul_eq_mul, mul_one]
          rcases crossEdges_self_even M C with ⟨s, hs⟩
          dsimp only [pS, pT]
          omega
        -- Partition `Cs` into `Cs_even` and `Cs_odd`, and track `me`, `kS`, `kT`.
        let Cs_even := Cs.filter (fun C => Even C.card)
        let Cs_odd := Cs.filter (fun C => ¬ Even C.card)
        let Cs_me := Cs_even.filter (fun C => Odd (pS C))
        let Cs_kS := Cs_odd.filter (fun C => Odd (pS C))
        let Cs_kT := Cs_odd.filter (fun C => ¬ Odd (pS C))
        have hCs_split : Cs.card = Cs_even.card + Cs_odd.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hodd_split : Cs_odd.card = Cs_kS.card + Cs_kT.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        -- Sum inequalities across `Cs`:
        have hS_Cs_diff : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kS.card ≤
            ∑ C ∈ Cs, ((eS C : ℤ) - pS C) := by
          have h1 : ∀ C ∈ Cs, ((if Even C.card ∧ ¬ Odd (pS C) then 1 else 0 : ℤ) +
              (if ¬ Even C.card ∧ Odd (pS C) then 1 else 0 : ℤ)) ≤ (eS C : ℤ) - pS C := by
            intro C hC
            have hpar := hCpar C hC
            have hle := hpS_le C
            by_cases hEv : Even C.card
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
              · rw [if_pos ⟨hEv, hpO⟩, if_neg (by tauto)]
                rcases hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩
                rcases Nat.not_odd_iff_even.mp hpO with ⟨u, hu⟩
                dsimp only [eS, pS] at hle hu ⊢
                have hmul : β * C.card = 2 * (β * r) := by rw [hr]; ring
                omega
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_pos ⟨hEv, hpO⟩]
                rcases Nat.not_even_iff_odd.mp hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩; rcases hpO with ⟨u, hu⟩
                dsimp only [eS, pS] at hle hu ⊢
                have hmul : β * C.card = 2 * (2 * q * r + q + r) + 1 := by rw [hq, hr]; ring
                omega
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
          have hsum := Finset.sum_le_sum h1
          rw [Finset.sum_add_distrib] at hsum
          have heq1 : (∑ C ∈ Cs, (if Even C.card ∧ ¬ Odd (pS C) then (1 : ℤ) else 0)) =
              (Cs_even.card : ℤ) - Cs_me.card := by
            rw [Finset.sum_boole]
            have hcard : (Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C))).card + Cs_me.card = Cs_even.card := by
              have hfilt : Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C)) =
                  Cs_even.filter (fun C => ¬ Odd (pS C)) := by
                ext C; simp only [Cs_even, Finset.mem_filter]; tauto
              rw [hfilt, add_comm]
              exact Finset.card_filter_add_card_filter_not _
            omega
          have heq2 : (∑ C ∈ Cs, (if ¬ Even C.card ∧ Odd (pS C) then (1 : ℤ) else 0)) = (Cs_kS.card : ℤ) := by
            rw [Finset.sum_boole]
            have hfilt : Cs.filter (fun C => ¬ Even C.card ∧ Odd (pS C)) = Cs_kS := by
              ext C; simp only [Cs_kS, Cs_odd, Finset.mem_filter]; tauto
            rw [hfilt]
          linarith
        have hT_Cs_diff : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kT.card ≤
            ∑ C ∈ Cs, ((eT C : ℤ) - pT C) := by
          have h1 : ∀ C ∈ Cs, ((if Even C.card ∧ ¬ Odd (pS C) then 1 else 0 : ℤ) +
              (if ¬ Even C.card ∧ ¬ Odd (pS C) then 1 else 0 : ℤ)) ≤ (eT C : ℤ) - pT C := by
            intro C hC
            have hpar := hCpar C hC
            have heEv := hC_e_even C hC
            have hpP := hC_p_par C hC
            have hle := hpT_le C
            by_cases hEv : Even C.card
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
              · rw [if_pos ⟨hEv, hpO⟩, if_neg (by tauto)]
                rcases hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩; rcases heEv with ⟨w, hw⟩
                rcases Nat.not_odd_iff_even.mp hpO with ⟨u, hu⟩
                dsimp only [eS, eT, pS, pT] at hw hpP hle hu ⊢
                have hmul : β * C.card = 2 * (β * r) := by rw [hr]; ring
                omega
            · by_cases hpO : Odd (pS C)
              · rw [if_neg (by tauto), if_neg (by tauto)]; omega
              · rw [if_neg (by tauto), if_pos ⟨hEv, hpO⟩]
                rcases Nat.not_even_iff_odd.mp hEv with ⟨r, hr⟩; rcases hpar with ⟨t, ht⟩; rcases heEv with ⟨w, hw⟩
                rcases Nat.not_odd_iff_even.mp hpO with ⟨u, hu⟩
                dsimp only [eS, eT, pS, pT] at hw hpP hle hu ⊢
                have hmul : β * C.card = 2 * (2 * q * r + q + r) + 1 := by rw [hq, hr]; ring
                omega
          have hsum := Finset.sum_le_sum h1
          rw [Finset.sum_add_distrib] at hsum
          have heq1 : (∑ C ∈ Cs, (if Even C.card ∧ ¬ Odd (pS C) then (1 : ℤ) else 0)) =
              (Cs_even.card : ℤ) - Cs_me.card := by
            rw [Finset.sum_boole]
            have hcard : (Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C))).card + Cs_me.card = Cs_even.card := by
              have hfilt : Cs.filter (fun C => Even C.card ∧ ¬ Odd (pS C)) =
                  Cs_even.filter (fun C => ¬ Odd (pS C)) := by
                ext C; simp only [Cs_even, Finset.mem_filter]; tauto
              rw [hfilt, add_comm]; exact Finset.card_filter_add_card_filter_not _
            omega
          have heq2 : (∑ C ∈ Cs, (if ¬ Even C.card ∧ ¬ Odd (pS C) then (1 : ℤ) else 0)) = (Cs_kT.card : ℤ) := by
            rw [Finset.sum_boole]
            have hfilt : Cs.filter (fun C => ¬ Even C.card ∧ ¬ Odd (pS C)) = Cs_kT := by
              ext C; simp only [Cs_kT, Cs_odd, Finset.mem_filter]; tauto
            rw [hfilt]
          linarith
        have hme_kS_le : Cs_me.card + Cs_kS.card ≤ ∑ C ∈ Cs, pS C := by
          have hdisj_mk : Disjoint Cs_me Cs_kS := Finset.disjoint_left.mpr (fun C h1 h2 => by
            simp only [Cs_me, Cs_kS, Cs_even, Cs_odd, Finset.mem_filter] at h1 h2; exact h2.1.2 h1.1.2)
          have hsub_mk : Cs_me ∪ Cs_kS ⊆ Cs := Finset.union_subset
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          calc Cs_me.card + Cs_kS.card = (Cs_me ∪ Cs_kS).card := (Finset.card_union_of_disjoint hdisj_mk).symm
            _ = ∑ _C ∈ Cs_me ∪ Cs_kS, 1 := by simp
            _ ≤ ∑ C ∈ Cs_me ∪ Cs_kS, pS C := Finset.sum_le_sum (fun C hC => by
                rcases Finset.mem_union.mp hC with h1 | h2
                · rcases (Finset.mem_filter.mp h1).2 with ⟨u, hu⟩; omega
                · rcases (Finset.mem_filter.mp h2).2 with ⟨u, hu⟩; omega)
            _ ≤ ∑ C ∈ Cs, pS C := Finset.sum_le_sum_of_subset hsub_mk
        have hme_kT_le : Cs_me.card + Cs_kT.card ≤ ∑ C ∈ Cs, pT C := by
          have hdisj_mk : Disjoint Cs_me Cs_kT := Finset.disjoint_left.mpr (fun C h1 h2 => by
            simp only [Cs_me, Cs_kT, Cs_even, Cs_odd, Finset.mem_filter] at h1 h2; exact h2.1.2 h1.1.2)
          have hsub_mk : Cs_me ∪ Cs_kT ⊆ Cs := Finset.union_subset
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          calc Cs_me.card + Cs_kT.card = (Cs_me ∪ Cs_kT).card := (Finset.card_union_of_disjoint hdisj_mk).symm
            _ = ∑ _C ∈ Cs_me ∪ Cs_kT, 1 := by simp
            _ ≤ ∑ C ∈ Cs_me ∪ Cs_kT, pT C := Finset.sum_le_sum (fun C hC => by
                have hCmem : C ∈ Cs := hsub_mk hC
                have hpP := hC_p_par C hCmem
                rcases Finset.mem_union.mp hC with h1 | h2
                · have hEv := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                  have hpO := (Finset.mem_filter.mp h1).2
                  rcases hEv with ⟨r, hr⟩; rcases hpO with ⟨u, hu⟩; omega
                · have hOd := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                  have hpEv := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp h2).2
                  rcases hOd with ⟨r, hr⟩; rcases hpEv with ⟨u, hu⟩; omega)
            _ ≤ ∑ C ∈ Cs, pT C := Finset.sum_le_sum_of_subset hsub_mk
        -- Vertex-wise bounds on `S` and `T` using `M` covering `V_{α+β}`.
        have hvert_bd : ∀ (v : Fin N) (B : Finset (Fin N)),
            (B.filter (H.Adj v)).card ≤ (α + β - 1) + (B.filter (M.Adj v)).card := by
          intro v B
          by_cases hM1 : 1 ≤ (B.filter (M.Adj v)).card
          · have hle : (B.filter (H.Adj v)).card ≤ H.degree v := by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2)
            have := hdeg v; omega
          · by_cases htop : H.degree v = α + β
            · have hMv1 := hMcov v htop
              rw [← M.card_neighborFinset_eq_degree] at hMv1
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset v).card)
              have hwM : M.Adj v w := (mem_neighborFinset ..).mp hw
              have hwNotB : w ∉ B := fun hwB => by
                have : 1 ≤ (B.filter (M.Adj v)).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB, hwM⟩⟩
                omega
              have hsub : B.filter (H.Adj v) ⊆ (H.neighborFinset v).erase w := by
                intro u hu; rw [Finset.mem_erase, mem_neighborFinset]
                exact ⟨fun heq => hwNotB (heq ▸ (Finset.mem_filter.mp hu).1), (Finset.mem_filter.mp hu).2⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr (hMle hwM)),
                  H.card_neighborFinset_eq_degree] at hle
              omega
            · have hle : (B.filter (H.Adj v)).card ≤ H.degree v := by
                rw [← H.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2)
              have := hdeg v; omega
        -- Relate sums over `Cs` to `crossEdges _ C_all S` and `crossEdges _ C_all T`.
        have heS_sum : ∑ C ∈ Cs, eS C = (crossEdges H S C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left H Cs hCdisj S]
        have hpS_sum : ∑ C ∈ Cs, pS C = (crossEdges M S C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left M Cs hCdisj S]
        have heT_sum : ∑ C ∈ Cs, eT C = (crossEdges H T C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left H Cs hCdisj T]
        have hpT_sum : ∑ C ∈ Cs, pT C = (crossEdges M T C_all).card := by
          rw [crossEdges_symm, crossEdges_biUnion_left M Cs hCdisj T]
        have hdisj_Call_T : Disjoint C_all T := Finset.disjoint_left.mpr (fun v hvC hvT =>
          (Finset.mem_sdiff.mp (hCall_sub hvC)).2 (Finset.mem_union_right _ hvT))
        have hdisj_Call_S : Disjoint C_all S := Finset.disjoint_left.mpr (fun v hvC hvS =>
          (Finset.mem_sdiff.mp (hCall_sub hvC)).2 (Finset.mem_union_left _ hvS))
        -- `S`-side inequality:
        have hS_side : ((crossEdges H S C_all).card : ℤ) + (crossEdges H S T).card -
            ((crossEdges M S C_all).card + (crossEdges M S T).card) ≤
            ((α + β - 1 : ℕ) : ℤ) * S.card := by
          have hH := crossEdges_union_right H S C_all T hdisj_Call_T
          have hM := crossEdges_union_right M S C_all T hdisj_Call_T
          have hHs := card_crossEdges_eq_sum H S (C_all ∪ T)
          have hMs := card_crossEdges_eq_sum M S (C_all ∪ T)
          have hsum : ∑ v ∈ S, ((C_all ∪ T).filter (H.Adj v)).card ≤
              ∑ v ∈ S, ((α + β - 1) + ((C_all ∪ T).filter (M.Adj v)).card) :=
            Finset.sum_le_sum (fun v _ => hvert_bd v (C_all ∪ T))
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
          have hH' : (crossEdges H S C_all).card + (crossEdges H S T).card =
              ∑ v ∈ S, ((C_all ∪ T).filter (H.Adj v)).card := hH.symm.trans hHs
          have hM' : (crossEdges M S C_all).card + (crossEdges M S T).card =
              ∑ v ∈ S, ((C_all ∪ T).filter (M.Adj v)).card := hM.symm.trans hMs
          omega
        have hMpS_le_S : (crossEdges M S C_all).card + (crossEdges M S T).card ≤ S.card := by
          rw [← crossEdges_union_right M S C_all T hdisj_Call_T, card_crossEdges_eq_sum]
          calc ∑ v ∈ S, ((C_all ∪ T).filter (M.Adj v)).card
              ≤ ∑ v ∈ S, M.degree v := Finset.sum_le_sum (fun v _ => by
                rw [← M.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2))
            _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
            _ = S.card := by simp
        -- `T`-side split into `T₁ = {t ∈ T | H.degree t ≤ β}` and `T₂ = {t ∈ T | β < H.degree t}`.
        let T₁ := T.filter (fun t => H.degree t ≤ β)
        let T₂ := T.filter (fun t => ¬ H.degree t ≤ β)
        have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr (fun t h1 h2 =>
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
        have hT_union : T = T₁ ∪ T₂ := by
          ext t; simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]; tauto
        let D₁ : ℕ := ∑ t ∈ T₁, H.degree t
        let pT₁ : ℕ := ∑ t ∈ T₁, ((C_all ∪ S).filter (M.Adj t)).card
        have hpT₁_le_D₁ : pT₁ ≤ D₁ := Finset.sum_le_sum (fun t _ => by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (hMle (Finset.mem_filter.mp hw).2)))
        have hMpT_le : (crossEdges M T C_all).card + (crossEdges M S T).card ≤ T₂.card + pT₁ := by
          have hM' : (crossEdges M T C_all).card + (crossEdges M S T).card =
              pT₁ + ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card := by
            rw [crossEdges_symm M S T, ← crossEdges_union_right M T C_all S hdisj_Call_S,
                card_crossEdges_eq_sum, hT_union, Finset.sum_union hT_disj]
          have h2 : ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card ≤ T₂.card := by
            calc ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card
                ≤ ∑ t ∈ T₂, M.degree t := Finset.sum_le_sum (fun t _ => by
                  rw [← M.card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2))
              _ ≤ ∑ _t ∈ T₂, 1 := Finset.sum_le_sum (fun t _ => hMdeg t)
              _ = T₂.card := by simp
          omega
        have hT_side : ((crossEdges H T C_all).card : ℤ) + (crossEdges H S T).card -
            ((crossEdges M T C_all).card + (crossEdges M S T).card) ≤
            ((α + β - 1 : ℕ) : ℤ) * T₂.card + D₁ - pT₁ := by
          have hH' : (crossEdges H T C_all).card + (crossEdges H S T).card =
              (∑ t ∈ T₁, ((C_all ∪ S).filter (H.Adj t)).card) +
              (∑ t ∈ T₂, ((C_all ∪ S).filter (H.Adj t)).card) := by
            rw [crossEdges_symm H S T, ← crossEdges_union_right H T C_all S hdisj_Call_S,
                card_crossEdges_eq_sum, hT_union, Finset.sum_union hT_disj]
          have hM' : (crossEdges M T C_all).card + (crossEdges M S T).card =
              pT₁ + (∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card) := by
            rw [crossEdges_symm M S T, ← crossEdges_union_right M T C_all S hdisj_Call_S,
                card_crossEdges_eq_sum, hT_union, Finset.sum_union hT_disj]
          have h1 : ∑ t ∈ T₁, ((C_all ∪ S).filter (H.Adj t)).card ≤ D₁ :=
            Finset.sum_le_sum (fun t _ => by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2))
          have h2 : ∑ t ∈ T₂, ((C_all ∪ S).filter (H.Adj t)).card ≤
              (α + β - 1) * T₂.card + ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card := by
            calc ∑ t ∈ T₂, ((C_all ∪ S).filter (H.Adj t)).card
                ≤ ∑ t ∈ T₂, ((α + β - 1) + ((C_all ∪ S).filter (M.Adj t)).card) :=
                  Finset.sum_le_sum (fun t _ => hvert_bd t (C_all ∪ S))
              _ = (α + β - 1) * T₂.card + ∑ t ∈ T₂, ((C_all ∪ S).filter (M.Adj t)).card := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        have hlov_eq : lovaszA H α β S T =
            (α : ℤ) * S.card + (β : ℤ) * T₂.card + D₁ - (crossEdges H S T).card := by
          unfold lovaszA
          rw [hT_union, Finset.sum_union hT_disj]
          have h1 : ∑ t ∈ T₁, (min (H.degree t) β : ℤ) = (D₁ : ℤ) := by
            dsimp only [D₁]; push_cast
            exact Finset.sum_congr rfl (fun t ht => by
              exact_mod_cast min_eq_left (Finset.mem_filter.mp ht).2)
          have h2 : ∑ t ∈ T₂, (min (H.degree t) β : ℤ) = (β : ℤ) * T₂.card := by
            rw [Finset.sum_congr rfl (fun t ht => show (min (H.degree t) β : ℤ) = β from by
                  have hlt := (Finset.mem_filter.mp ht).2
                  exact_mod_cast min_eq_right (by omega : β ≤ H.degree t)),
                Finset.sum_const, nsmul_eq_mul, mul_comm]
          linarith
        -- Final exact polynomial identity with weights `(α - 1, β - 1)`:
        -- `(α - 1)(α + β - 1) + (β - 1) = α(α + β - 2)` and `(β - 1)(α + β - 1) + (α - 1) = β(α + β - 2)`!
        have hS_sum_Z : ∑ C ∈ Cs, ((eS C : ℤ) - pS C) =
            ((crossEdges H S C_all).card : ℤ) - (crossEdges M S C_all).card := by
          rw [Finset.sum_sub_distrib]; norm_cast; rw [heS_sum, hpS_sum]
        have hT_sum_Z : ∑ C ∈ Cs, ((eT C : ℤ) - pT C) =
            ((crossEdges H T C_all).card : ℤ) - (crossEdges M T C_all).card := by
          rw [Finset.sum_sub_distrib]; norm_cast; rw [heT_sum, hpT_sum]
        have hα1_eq : ((α + β - 1 : ℕ) : ℤ) = (α : ℤ) + β - 1 := by omega
        rw [hα1_eq] at hS_side hT_side
        have hcomb_S : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kS.card + (crossEdges H S T).card -
            (crossEdges M S T).card ≤ ((α : ℤ) + β - 1) * S.card := by linarith
        have hcomb_T : ((Cs_even.card : ℤ) - Cs_me.card) + Cs_kT.card + (crossEdges H S T).card -
            (crossEdges M S T).card ≤ ((α : ℤ) + β - 1) * T₂.card + D₁ - pT₁ := by linarith
        have hmeS_Z : (Cs_me.card : ℤ) + Cs_kS.card + (crossEdges M S T).card ≤ S.card := by
          have : Cs_me.card + Cs_kS.card + (crossEdges M S T).card ≤ S.card := by omega
          exact_mod_cast this
        have hmeT_Z : (Cs_me.card : ℤ) + Cs_kT.card + (crossEdges M S T).card ≤ T₂.card + pT₁ := by
          have : Cs_me.card + Cs_kT.card + (crossEdges M S T).card ≤ T₂.card + pT₁ := by omega
          exact_mod_cast this
        have hpD_Z : (pT₁ : ℤ) ≤ D₁ := by exact_mod_cast hpT₁_le_D₁
        have hCs_Z : (Cs.card : ℤ) = (Cs_even.card : ℤ) + Cs_kS.card + Cs_kT.card := by omega
        have hαm_nn : (0 : ℤ) ≤ (α : ℤ) - 1 := by omega
        have hβm_nn : (0 : ℤ) ≤ (β : ℤ) - 1 := by omega
        have hm1 := mul_le_mul_of_nonneg_left hcomb_S hαm_nn
        have hm2 := mul_le_mul_of_nonneg_left hcomb_T hβm_nn
        have hm3 := mul_le_mul_of_nonneg_left hmeS_Z hβm_nn
        have hm4 := mul_le_mul_of_nonneg_left hmeT_Z hαm_nn
        have hm5 := mul_le_mul_of_nonneg_left hpD_Z hαm_nn
        have hm6 : ((α : ℤ) + β - 2) * (lovaszA H α β S T + 1) ≤ ((α : ℤ) + β - 2) * Cs.card :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [hlov_eq, hCs_Z] at hm6
        have hpos_ab : (0 : ℤ) < (α : ℤ) + β - 2 := by omega
        have hpT1_nn : (0 : ℤ) ≤ pT₁ := Nat.cast_nonneg pT₁
        have hm7 : (0 : ℤ) ≤ ((β : ℤ) - 1) * pT₁ := mul_nonneg hβm_nn hpT1_nn
        ring_nf at hm1 hm2 hm3 hm4 hm5 hm6 hm7
        linarith

/-! ### 3. Lemma A: Simultaneous `ν + ∑ τ_{α_h, β_h}` Peel -/

/-- **Lemma A (Simultaneous `ν + τ_{α_h, β_h}` Peel — Theorem 4.1)**:
For every graph `H`, any upper bound `K ≥ 1`, and any choice of `(α h, β h)` with
`α h + β h = h - 1` for all `h ∈ Icc 2 K`:
`matchingNum H + ∑ h ∈ Finset.Icc 2 K, tauAB H (α h) (β h) ≤ H.edgeSet.ncard`. -/
theorem simultaneous_nu_tauAB_peel {N : ℕ} (H : SimpleGraph (Fin N)) (K : ℕ)
    (α β : ℕ → ℕ) (hsum : ∀ h ∈ Finset.Icc 2 K, α h + β h = h - 1) :
    matchingNum H + ∑ h ∈ Finset.Icc 2 K, tauAB H (α h) (β h) ≤ H.edgeSet.ncard := by
  suffices hgen : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m →
      matchingNum G + ∑ h ∈ Finset.Icc 2 K, tauAB G (α h) (β h) ≤ G.edgeSet.ncard from
    hgen H.edgeSet.ncard H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hGm
    by_cases hG0 : G.edgeSet.ncard = 0
    · have hGbot : G = ⊥ := by
        ext x y; simp only [bot_adj, iff_false]
        intro hadj
        have hpos : 0 < G.edgeSet.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(x, y), hadj⟩
        omega
      subst hGbot
      have hnu0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have : M = ⊥ := le_bot_iff.mp hMle
        subst this; simp at hMc; omega
      have hsum0 : ∑ h ∈ Finset.Icc 2 K, tauAB (⊥ : SimpleGraph (Fin N)) (α h) (β h) = 0 :=
        Finset.sum_eq_zero (fun h _ => tauAB_eq_zero_of_hasABColoring
          ⟨⊥, bot_le, fun v => by simp, fun v => by
            have h0 : ((⊥ : SimpleGraph (Fin N)) \ ⊥).degree v = 0 := by
              rw [← ((⊥ : SimpleGraph (Fin N)) \ ⊥).card_neighborFinset_eq_degree, Finset.card_eq_zero,
                  Finset.eq_empty_iff_forall_notMem]
              intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1
            omega⟩)
      omega
    · -- Pick a vertex `v₀` of maximum degree `d ≥ 1`.
      have hNpos : (Finset.univ : Finset (Fin N)).Nonempty := by
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hG0
        induction e using Sym2.ind with | _ x y => exact ⟨x, Finset.mem_univ x⟩
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hNpos
      set d := G.degree v₀
      have hd_le : ∀ v : Fin N, G.degree v ≤ d := fun v => hv₀_max v (Finset.mem_univ v)
      have hd_pos : 1 ≤ d := by
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hG0
        induction e using Sym2.ind with
        | _ x y =>
          have h1 : 1 ≤ G.degree x := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr he⟩
          have := hd_le x; omega
      -- Every `h ∈ Icc (d + 2) K` has `Δ(G) ≤ d < h - 1 = α h + β h`, so `tauAB G (α h) (β h) = 0`.
      have hhi_zero : ∀ h ∈ Finset.Icc 2 K, d + 2 ≤ h → tauAB G (α h) (β h) = 0 := fun h hh hge => by
        have hs := hsum h hh
        exact tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add (fun v => by have := hd_le v; omega))
      -- Helper to split `Icc 2 K` at any cutoff `c`.
      have hsplit_sum : ∀ (v : Fin N) (c : ℕ),
          (∀ h ∈ Finset.Icc 2 K, c < h → tauAB G (α h) (β h) = 0) →
          ∑ h ∈ Finset.Icc 2 K, tauAB G (α h) (β h) ≤
            (∑ h ∈ Finset.Icc 2 K, tauAB (deleteVertexEdges G v) (α h) (β h)) + (c - 1) := by
        intro v c hzero
        calc ∑ h ∈ Finset.Icc 2 K, tauAB G (α h) (β h)
            ≤ ∑ h ∈ Finset.Icc 2 K, (tauAB (deleteVertexEdges G v) (α h) (β h) + if h ≤ c then 1 else 0) := by
              refine Finset.sum_le_sum (fun h hh => ?_)
              by_cases hle : h ≤ c
              · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (α h) (β h)
              · rw [if_neg hle, add_zero, hzero h hh (by omega)]; exact Nat.zero_le _
          _ = (∑ h ∈ Finset.Icc 2 K, tauAB (deleteVertexEdges G v) (α h) (β h)) +
              ((Finset.Icc 2 K).filter (fun h => h ≤ c)).card := by
              rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
          _ ≤ (∑ h ∈ Finset.Icc 2 K, tauAB (deleteVertexEdges G v) (α h) (β h)) + (c - 1) := by
              refine Nat.add_le_add_left ?_ _
              have hsub : (Finset.Icc 2 K).filter (fun h => h ≤ c) ⊆ Finset.Icc 2 c := fun h hh => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨hh.1.1, hh.2⟩
              calc ((Finset.Icc 2 K).filter (fun h => h ≤ c)).card
                  ≤ (Finset.Icc 2 c).card := Finset.card_le_card hsub
                _ = c - 1 := by rw [Nat.card_Icc]; omega
      -- Case 1: Either `d + 1 > K` or `tauAB G (α (d + 1)) (β (d + 1)) = 0`.
      by_cases htop0 : K < d + 1 ∨ tauAB G (α (d + 1)) (β (d + 1)) = 0
      · have hzero_d : ∀ h ∈ Finset.Icc 2 K, d < h → tauAB G (α h) (β h) = 0 := fun h hh hgt => by
          by_cases heq : h = d + 1
          · subst heq
            rcases htop0 with hlt | hz
            · have := (Finset.mem_Icc.mp hh).2; omega
            · exact hz
          · exact hhi_zero h hh (by omega)
        have hstep := hsplit_sum v₀ d hzero_d
        have hnu := matchingNum_le_deleteVertexEdges_succ G v₀
        have hedge := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
        have hih := ih (deleteVertexEdges G v₀).edgeSet.ncard (by omega) (deleteVertexEdges G v₀) rfl
        omega
      · -- Case 2: `d + 1 ≤ K` and `tauAB G (α (d + 1)) (β (d + 1)) ≥ 1`.
        push Not at htop0
        have hmem_d1 : d + 1 ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨by omega, htop0.1⟩
        have hsum_d1 : α (d + 1) + β (d + 1) = d := by
          have := hsum (d + 1) hmem_d1; omega
        have hnoCol : ¬ HasABColoring G (α (d + 1)) (β (d + 1)) := fun hcol =>
          htop0.2 (tauAB_eq_zero_of_hasABColoring hcol)
        have hα1 : 1 ≤ α (d + 1) := by
          by_contra h0; push Not at h0
          have hz : α (d + 1) = 0 := by omega
          exact hnoCol (hz ▸ hasABColoring_zero_left (fun v => by have := hd_le v; omega))
        have hβ1 : 1 ≤ β (d + 1) := by
          by_contra h0; push Not at h0
          have hz : β (d + 1) = 0 := by omega
          exact hnoCol (hz ▸ hasABColoring_zero_right (fun v => by have := hd_le v; omega))
        obtain ⟨v, hdv, hnu_eq⟩ := exists_maxDeg_nu_eq_of_not_hasABColoring hα1 hβ1
          (fun w => by rw [hsum_d1]; exact hd_le w) hnoCol
        have hstep := hsplit_sum v (d + 1) (fun h hh hgt => hhi_zero h hh (by omega))
        have hedge := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        have hih := ih (deleteVertexEdges G v).edgeSet.ncard (by omega) (deleteVertexEdges G v) rfl
        omega

/-! ### 4. Greedy Max-Degree Vertex Peeling -/

/-- **Greedy Max-Degree Vertex Peeling**:
For any graph `H` and count `q ≤ N`, there exist `U : Finset (Fin N)` of size `q` and a list
`ds : List ℕ` of length `q` (the degrees at the time each vertex was peeled) such that:
1. `H.edgeSet.ncard = ds.sum + (deleteVertsEdges H U).edgeSet.ncard`,
2. Every `d ∈ ds` satisfies `∀ v, (deleteVertsEdges H U).degree v ≤ d`,
3. For every `h ≥ 2`: `tauAB H 0 (h - 1) ≤ (ds.countP (fun d => h ≤ d)) + tauAB (deleteVertsEdges H U) 0 (h - 1)`. -/
theorem greedy_maxDeg_peel {N : ℕ} (H : SimpleGraph (Fin N)) (q : ℕ) (hq : q ≤ N) :
    ∃ (U : Finset (Fin N)) (ds : List ℕ),
      U.card = q ∧
      ds.length = q ∧
      H.edgeSet.ncard = ds.sum + (deleteVertsEdges H U).edgeSet.ncard ∧
      (∀ d ∈ ds, ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ d) ∧
      (∀ h : ℕ, 2 ≤ h →
        tauAB H 0 (h - 1) ≤ ds.countP (fun d => h ≤ d) + tauAB (deleteVertsEdges H U) 0 (h - 1)) := by
  induction q generalizing H with
  | zero =>
    have hdel0 : deleteVertsEdges H ∅ = H := by ext x y; simp [deleteVertsEdges]
    refine ⟨∅, [], by simp, by simp, by rw [hdel0]; simp, ?_, ?_⟩
    · intro d hd; cases hd
    · intro h _; rw [hdel0]; simp
  | succ q ih =>
    obtain ⟨U', ds', hU'card, hds'len, hU'edge, hU'deg, hU'tau⟩ := ih H (by omega)
    set H' := deleteVertsEdges H U'
    have hrem_ne : (Finset.univ \ U').Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U'), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image (Finset.univ \ U') (fun w => H'.degree w) hrem_ne
    have hu_notU' : u ∉ U' := (Finset.mem_sdiff.mp hu_mem).2
    have hu_ge_all : ∀ w : Fin N, H'.degree w ≤ H'.degree u := fun w => by
      by_cases hw : w ∈ U'
      · have h0 : H'.degree w = 0 := by
          rw [← H'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; rw [mem_neighborFinset] at hz; exact hz.2.1 hw
        omega
      · exact hu_max w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
    have hdel_eq : deleteVertsEdges H (insert u U') = deleteVertexEdges H' u := by
      ext x y
      simp only [H', deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]
      tauto
    have hedge_u := edgeSet_ncard_eq_degree_add_deleteVertexEdges H' u
    refine ⟨insert u U', H'.degree u :: ds',
      by rw [Finset.card_insert_of_notMem hu_notU', hU'card],
      by simp [hds'len],
      by rw [hdel_eq, List.sum_cons]; omega,
      ?_, ?_⟩
    · intro d hd w
      have hw_le : (deleteVertsEdges H (insert u U')).degree w ≤ H'.degree w := by
        rw [hdel_eq]
        rw [← (deleteVertexEdges H' u).card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun z hz => by
          rw [mem_neighborFinset] at hz ⊢; exact hz.1)
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact le_trans hw_le (hu_ge_all w)
      · exact le_trans hw_le (hU'deg d hd' w)
    · intro h hh
      rw [List.countP_cons, hdel_eq]
      by_cases hhu : h ≤ H'.degree u
      · simp only [decide_eq_true hhu, ↓reduceIte]
        have hstep := tauAB_le_deleteVertexEdges_succ H' u 0 (h - 1)
        have hprev := hU'tau h hh
        omega
      · simp only [decide_eq_false hhu, Bool.false_eq_true, ↓reduceIte]
        have h0 : tauAB H' 0 (h - 1) = 0 :=
          tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_left (fun w => by have := hu_ge_all w; omega))
        have hprev := hU'tau h hh
        omega

end Erdos561
