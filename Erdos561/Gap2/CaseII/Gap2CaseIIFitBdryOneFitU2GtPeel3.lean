module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtRem

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Maximum-Matching Odd-Cycle Peeling for `Δ(H) ≤ 2` -/

/-- Deleting independent vertices removes the sum of their degrees. -/
private lemma edgeCount_delete_independent {N : ℕ} (G : SimpleGraph (Fin N)) (Z : Finset (Fin N))
    (indep : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) :
    (deleteVertsEdges G Z).edgeSet.ncard + ∑ v ∈ Z, G.degree v = G.edgeSet.ncard := by
  induction Z using Finset.induction_on with
  | empty => simp [deleteVertsEdges_empty]
  | insert x Z hx ih =>
    have sub := Finset.subset_insert x Z
    have remain := ih (fun u hu v hv => indep u (sub hu) v (sub hv))
    have nbr : (deleteVertsEdges G Z).neighborFinset x = G.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, hx,
        fun hy => indep x (Finset.mem_insert_self ..) y (sub hy) h⟩⟩
    have count := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G Z) x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr, SimpleGraph.card_neighborFinset_eq_degree] at count
    rw [deleteVertsEdges_insert, Finset.sum_insert hx]
    omega

set_option maxHeartbeats 400000 in
/-- For any graph `H` with `∀ v, H.degree v ≤ 2`, there exist `Z_odd`, `R₀`, `B₀` such that:
- `R₀ ≤ deleteVertsEdges H Z_odd` and `B₀ = deleteVertsEdges H Z_odd \ R₀`,
- `∀ v, R₀.degree v ≤ 1` and `∀ v, B₀.degree v ≤ 1`,
- `3 * Z_odd.card + B₀.edgeSet.ncard ≤ H.edgeSet.ncard`. -/
lemma deg2_maxMatch_odd_peel {N : ℕ} (H : SimpleGraph (Fin N)) (hdeg2 : ∀ v : Fin N, H.degree v ≤ 2) :
    ∃ (Z_odd : Finset (Fin N)) (R₀ B₀ : SimpleGraph (Fin N)),
      R₀ ≤ deleteVertsEdges H Z_odd ∧
      B₀ = deleteVertsEdges H Z_odd \ R₀ ∧
      (∀ v : Fin N, R₀.degree v ≤ 1) ∧
      (∀ v : Fin N, B₀.degree v ≤ 1) ∧
      3 * Z_odd.card + B₀.edgeSet.ncard ≤ H.edgeSet.ncard := by
  -- Choose a matching `M ≤ H` of maximum edge count.
  let Matchings : Finset (Finset (Sym2 (Fin N))) :=
    H.edgeFinset.powerset.filter (fun E =>
      ∀ v : Fin N, (E.filter (fun e => v ∈ e)).card ≤ 1)
  have hbot_mem : (∅ : Finset (Sym2 (Fin N))) ∈ Matchings := by
    simp [Matchings]
  obtain ⟨E_M, hEM_mem, hEM_max⟩ := Finset.exists_max_image Matchings Finset.card ⟨∅, hbot_mem⟩
  have hEM_sub : E_M ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hEM_mem).1
  have hEM_deg : ∀ v : Fin N, (E_M.filter (fun e => v ∈ e)).card ≤ 1 :=
    (Finset.mem_filter.mp hEM_mem).2
  let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_M : Set (Sym2 (Fin N)))
  have hM_adj : ∀ u v : Fin N, M.Adj u v ↔ s(u, v) ∈ E_M := fun u v => by
    simp only [M, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hEM_sub h))⟩
  have hM_le : M ≤ H := fun u v huv =>
    SimpleGraph.mem_edgeFinset.mp (hEM_sub ((hM_adj u v).mp huv))
  have hM_ef : M.edgeFinset = E_M := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hM_adj]
  have hinc (x : Fin N) : (E_M.filter (fun e => x ∈ e)).card = M.degree x := by
    rw [← M.card_incidenceFinset_eq_degree, M.incidenceFinset_eq_filter, hM_ef]
  have hM_deg (v : Fin N) : M.degree v ≤ 1 := (hinc v) ▸ hEM_deg v
  have covered {u v : Fin N} (edge : H.Adj u v) (unmatched : M.degree u = 0) :
      M.degree v = 1 := by
    by_contra ne
    have v0 : M.degree v = 0 := by have := hM_deg v; omega
    have fresh : s(u, v) ∉ E_M := fun h =>
      (Nat.ne_of_gt ((hM_adj u v).mpr h).degree_pos_left) unmatched
    have bigger : insert s(u, v) E_M ∈ Matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr edge) hEM_sub), fun x => ?_⟩
      rw [Finset.filter_insert]
      split_ifs with member
      · have zero : (E_M.filter (fun e => x ∈ e)).card = 0 := by
          rw [hinc]; rcases Sym2.mem_iff.mp member with rfl | rfl <;> assumption
        exact (Finset.card_insert_le ..).trans (by omega)
      · exact hEM_deg x
    have contra := hEM_max _ bigger
    rw [Finset.card_insert_of_notMem fresh] at contra
    omega
  let H_rem := H \ M
  have hdeg_add (v : Fin N) : M.degree v + H_rem.degree v = H.degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, H_rem, SimpleGraph.neighborFinset_sdiff]
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (fun x hx => (SimpleGraph.mem_neighborFinset ..).mpr (hM_le ((SimpleGraph.mem_neighborFinset ..).mp hx)))]
  let Z_odd : Finset (Fin N) := Finset.univ.filter (fun v => 2 ≤ H_rem.degree v)
  have hZ_M0 : ∀ v ∈ Z_odd, M.degree v = 0 := fun v hv => by
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hdeg_add v
    have h3 := hdeg2 v; omega
  have hZ_rem2 : ∀ v ∈ Z_odd, H_rem.degree v = 2 := fun v hv => by
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hdeg_add v
    have h3 := hdeg2 v; omega
  have hZ_indep (u) (hu : u ∈ Z_odd) (v) (hv : v ∈ Z_odd) : ¬ H.Adj u v := by
    intro edge
    have := covered edge (hZ_M0 u hu)
    have := hZ_M0 v hv
    omega
  -- Each unmatched vertex of residual degree two has two matched neighbors.
  -- A matched vertex has at most one residual neighbor, so each is counted at most once.
  have disj : (Z_odd : Set (Fin N)).PairwiseDisjoint (fun x => H_rem.neighborFinset x) := by
    intro u hu v _ ne
    apply Finset.disjoint_left.mpr
    intro x hxu hxv
    have ux := (SimpleGraph.mem_neighborFinset ..).mp hxu
    have vx := (SimpleGraph.mem_neighborFinset ..).mp hxv
    have card : (H_rem.neighborFinset x).card ≤ 1 := by
      rw [H_rem.card_neighborFinset_eq_degree]
      have := covered ux.1 (hZ_M0 u hu)
      have := hdeg_add x
      have := hdeg2 x
      omega
    exact ne (Finset.card_le_one.mp card _ ((SimpleGraph.mem_neighborFinset ..).mpr ux.symm)
      _ ((SimpleGraph.mem_neighborFinset ..).mpr vx.symm))
  let S := Z_odd.biUnion (fun x => H_rem.neighborFinset x)
  have twice : S.card = 2 * Z_odd.card := by
    rw [Finset.card_biUnion disj]
    simp only [SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl hZ_rem2, Finset.sum_const, smul_eq_mul, mul_comm]
  have matched (x : Fin N) (hx : x ∈ S) : M.degree x = 1 := by
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact covered ((SimpleGraph.mem_neighborFinset ..).mp hxv).1 (hZ_M0 v hv)
  have hZ_card : Z_odd.card ≤ M.edgeSet.ncard := by
    have count : S.card ≤ ∑ x : Fin N, M.degree x := calc
      S.card = ∑ x ∈ S, M.degree x := by rw [Finset.sum_congr rfl matched]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hand (G : SimpleGraph (Fin N)) : ∑ x : Fin N, G.degree x = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    have total : ∑ x : Fin N, M.degree x = 2 * M.edgeSet.ncard := by convert hand M
    rw [twice, total] at count
    omega
  have hM_le_del : M ≤ deleteVertsEdges H Z_odd := fun u v huv => by
    refine ⟨hM_le huv, fun hu => ?_, fun hv => ?_⟩
    · have hpos : 0 < M.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset ..).mpr huv⟩
      have := hZ_M0 u hu; omega
    · have hpos : 0 < M.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset ..).mpr huv.symm⟩
      have := hZ_M0 v hv; omega
  let B₀ : SimpleGraph (Fin N) := deleteVertsEdges H Z_odd \ M
  have hB₀_deg : ∀ v : Fin N, B₀.degree v ≤ 1 := fun v => by
    have hB₀_le : B₀ ≤ deleteVertsEdges H_rem Z_odd := fun _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have h1 := SimpleGraph.degree_le_of_le hB₀_le (v := v)
    by_cases hv : v ∈ Z_odd
    · have h0 : (deleteVertsEdges H_rem Z_odd).degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((SimpleGraph.mem_neighborFinset ..).mp hw).2.1 hv
      omega
    · have hle : (deleteVertsEdges H_rem Z_odd).degree v ≤ H_rem.degree v :=
        SimpleGraph.degree_le_of_le (fun _ _ h => h.1)
      have hlt : H_rem.degree v < 2 := by
        by_contra hge; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      omega
  have removed := edgeCount_delete_independent H Z_odd hZ_indep
  have degrees (v : Fin N) (hv : v ∈ Z_odd) : H.degree v = 2 := by
    have := hdeg_add v; have := hZ_M0 v hv; have := hZ_rem2 v hv; omega
  rw [Finset.sum_congr rfl degrees, Finset.sum_const, smul_eq_mul] at removed
  have remaining : B₀.edgeSet.ncard + M.edgeSet.ncard = (deleteVertsEdges H Z_odd).edgeSet.ncard := by
    rw [show B₀.edgeSet = (deleteVertsEdges H Z_odd).edgeSet \ M.edgeSet from SimpleGraph.edgeSet_sdiff _ _]
    exact Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hM_le_del)
  have hE_tot : 3 * Z_odd.card + B₀.edgeSet.ncard ≤ H.edgeSet.ncard := by
    omega
  refine ⟨Z_odd, M, B₀, hM_le_del, rfl, fun v => ?_, fun v => ?_, hE_tot⟩
  · convert hM_deg v
  · convert hB₀_deg v

/-! ### 2. Full `3 * |S₁₁| + ∑_{h=4}^D z h + |B₀| ≤ |E(H)|` Peeling -/

/-- Peels vertices of degree `≥ 4` (`Z₄`, layer counts `z h` for `h ∈ Icc 4 D`) and degree `3`
from `H` (`∀ v, H.degree v ≤ D - 1`), then applies `deg2_maxMatch_odd_peel`, yielding:
- `Z₄ ⊆ S₁₁`,
- `R₀ ≤ deleteVertsEdges H S₁₁`, `B₀ = deleteVertsEdges H S₁₁ \ R₀`, `Δ(R₀) ≤ 1`, `Δ(B₀) ≤ 1`,
- `3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀.edgeSet.ncard ≤ H.edgeSet.ncard`,
- `∀ h ∈ Icc 4 D, ZO (α, β) → tauAB H α β ≤ z h`,
- star-hitting bound on `Icc 4 D`: at most `z h` vertex-disjoint stars of size `≥ h` lie in `H`. -/
lemma peel_3tau11_ge4 {N D : ℕ} (hD4 : 4 ≤ D) (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (S₁₁ Z₄ : Finset (Fin N)) (z : ℕ → ℕ) (R₀ B₀ : SimpleGraph (Fin N)),
      Z₄ ⊆ S₁₁ ∧
      R₀ ≤ deleteVertsEdges H S₁₁ ∧
      B₀ = deleteVertsEdges H S₁₁ \ R₀ ∧
      (∀ v : Fin N, R₀.degree v ≤ 1) ∧
      (∀ v : Fin N, B₀.degree v ≤ 1) ∧
      3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀.edgeSet.ncard ≤ H.edgeSet.ncard ∧
      (∀ h ∈ Finset.Icc 4 D, ∀ α β, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        ∀ h ∈ Finset.Icc 4 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  -- Strong induction on `H.edgeSet.ncard`.
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤ m →
      (∀ v : Fin N, G.degree v ≤ D - 1) →
      ∃ (S₁₁ Z₄ : Finset (Fin N)) (z : ℕ → ℕ) (R₀ B₀ : SimpleGraph (Fin N)),
        Z₄ ⊆ S₁₁ ∧
        R₀ ≤ deleteVertsEdges G S₁₁ ∧
        B₀ = deleteVertsEdges G S₁₁ \ R₀ ∧
        (∀ v : Fin N, R₀.degree v ≤ 1) ∧
        (∀ v : Fin N, B₀.degree v ≤ 1) ∧
        3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀.edgeSet.ncard ≤ G.edgeSet.ncard ∧
        (∀ h ∈ Finset.Icc 4 D, ∀ α β, α + β = h - 1 →
          (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h) ∧
        (∀ (b : List ℕ) (G0 : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G0)
          (J : Finset (Fin b.length)),
          (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
          ∀ h ∈ Finset.Icc 4 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) by
    exact hmain H.edgeSet.ncard H le_rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hGdeg
    by_cases hle2 : ∀ v : Fin N, G.degree v ≤ 2
    · obtain ⟨Z_odd, R₀, B₀, hRle, hBeq, hRdeg, hBdeg, hE⟩ := deg2_maxMatch_odd_peel G hle2
      refine ⟨Z_odd, ∅, fun _ => 0, R₀, B₀, Finset.empty_subset _, hRle, hBeq, hRdeg, hBdeg, ?_, ?_, ?_⟩
      · simpa using hE
      · intro h hh α β hsum hzo
        have hh4 := (Finset.mem_Icc.mp hh).1
        rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (fun v => by have := hle2 v; omega) hzo)]
      · intro b G0 cB J hJ h hh
        have hh4 := (Finset.mem_Icc.mp hh).1
        suffices hEmpty : J.filter (fun i => h ≤ b[i]) = ∅ by rw [hEmpty, Finset.card_empty]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiJ, hbi⟩
        have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
            G.neighborFinset (cB ⟨i, 0⟩) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
          exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ i hiJ l)
        have hcard : ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card = b[i] := by
          rw [Finset.card_image_of_injective _ (fun l₁ l₂ heq => by
            have := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
            exact Fin.succ_injective _ this), Finset.card_univ, Fintype.card_fin]
        have hle := Finset.card_le_card hsub
        rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hle2 (cB ⟨i, 0⟩); omega
    · push Not at hle2
      -- Pick a vertex `v₀` of maximum degree `d ≥ 3`!
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
        (fun v => G.degree v) ⟨hle2.choose, Finset.mem_univ _⟩
      set d := G.degree v₀
      have hd3 : 3 ≤ d := by have := hv₀_max hle2.choose (Finset.mem_univ _); have := hle2.choose_spec; omega
      have hd_le_D1 : d ≤ D - 1 := hGdeg v₀
      let G' := deleteVertexEdges G v₀
      have hG'_le : G' ≤ G := fun _ _ h => h.1
      have hG'_deg : ∀ v : Fin N, G'.degree v ≤ D - 1 := fun v =>
        le_trans (SimpleGraph.degree_le_of_le hG'_le) (hGdeg v)
      have hG'_edges : G'.edgeSet.ncard + d = G.edgeSet.ncard := by
        have h1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
        dsimp only [G', d]; omega
      have hm' : G'.edgeSet.ncard < m := by omega
      obtain ⟨S₁₁', Z₄', z', R₀', B₀', hZ4_sub', hRle', hBeq', hRdeg', hBdeg', hE', htau', hhit'⟩ :=
        ih G'.edgeSet.ncard hm' G' le_rfl hG'_deg
      have hdel_eq : deleteVertsEdges G' S₁₁' = deleteVertsEdges G (insert v₀ S₁₁') := by
        ext u v
        simp only [G', deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]
        tauto
      let S₁₁ := insert v₀ S₁₁'
      let Z₄ := if 4 ≤ d then insert v₀ Z₄' else Z₄'
      let z : ℕ → ℕ := fun h => z' h + if 4 ≤ h ∧ h ≤ d then 1 else 0
      have hZ4_sub : Z₄ ⊆ S₁₁ := by
        dsimp only [Z₄, S₁₁]
        split_ifs
        · exact Finset.insert_subset_insert v₀ hZ4_sub'
        · exact Finset.Subset.trans hZ4_sub' (Finset.subset_insert v₀ S₁₁')
      have hsum_z : ∑ h ∈ Finset.Icc 4 D, z h = (∑ h ∈ Finset.Icc 4 D, z' h) + (d - 3) := by
        dsimp only [z]
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hd4 : 4 ≤ d
        · have hfilt : (Finset.Icc 4 D).filter (fun h => 4 ≤ h ∧ h ≤ d) = Finset.Icc 4 d := by
            ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero,
            hfilt, Nat.card_Icc]; omega
        · have h0 : ∀ h ∈ Finset.Icc 4 D, (if 4 ≤ h ∧ h ≤ d then 1 else 0) = 0 := fun h _ =>
            if_neg (by omega)
          rw [Finset.sum_eq_zero h0]; omega
      have hE : 3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀'.edgeSet.ncard ≤ G.edgeSet.ncard := by
        have hcard_ins : S₁₁.card ≤ S₁₁'.card + 1 := Finset.card_insert_le v₀ S₁₁'
        omega
      have htau : ∀ h ∈ Finset.Icc 4 D, ∀ α β, α + β = h - 1 →
          (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h := by
        intro h hh α β hsum hzo
        have hh4 := (Finset.mem_Icc.mp hh).1
        by_cases hle_d : h ≤ d
        · have h1 : tauAB G α β ≤ tauAB G' α β + 1 := tauAB_le_deleteVertexEdges_succ G v₀ α β
          have h2 := htau' h hh α β hsum hzo
          dsimp only [z]; rw [if_pos ⟨hh4, hle_d⟩]; omega
        · have hdeg_le : ∀ v : Fin N, G.degree v ≤ α + β := fun v => by
            have := hv₀_max v (Finset.mem_univ v); omega
          rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset hdeg_le hzo)]
          exact Nat.zero_le _
      have hhit : ∀ (b : List ℕ) (G0 : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G0)
          (J : Finset (Fin b.length)),
          (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
          ∀ h ∈ Finset.Icc 4 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h := by
        intro b G0 cB J hJ h hh
        have hh4 := (Finset.mem_Icc.mp hh).1
        by_cases hle_d : h ≤ d
        · let J_h := J.filter (fun i => h ≤ b[i])
          let J_v0 := J_h.filter (fun i => ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v₀)
          let J_no := J_h.filter (fun i => ¬ ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v₀)
          have hpart : J_v0.card + J_no.card = J_h.card :=
            Finset.card_filter_add_card_filter_not (s := J_h) _
          have hJv0_le1 : J_v0.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro i₁ hi₁ i₂ hi₂
            obtain ⟨l₁, hl₁⟩ := (Finset.mem_filter.mp hi₁).2
            obtain ⟨l₂, hl₂⟩ := (Finset.mem_filter.mp hi₂).2
            exact congrArg Sigma.fst (cB.injective (hl₁.trans hl₂.symm))
          have hJno_adj : ∀ i ∈ J_no, ∀ l : Fin b[i], G'.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
            intro i hi l
            rcases Finset.mem_filter.mp hi with ⟨hiJh, hno⟩
            refine ⟨hJ i (Finset.mem_filter.mp hiJh).1 l, ?_, ?_⟩
            · intro h0; exact hno ⟨0, h0⟩
            · intro hl; exact hno ⟨l.succ, hl⟩
          have hJno_le : J_no.card ≤ z' h := by
            have h1 := hhit' b G0 cB J_no hJno_adj h hh
            have hsub : J_no = J_no.filter (fun i => h ≤ b[i]) := by
              ext i; simp only [Finset.mem_filter]
              exact ⟨fun hi => ⟨hi, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩, fun h => h.1⟩
            rw [← hsub] at h1; exact h1
          change J_h.card ≤ z h
          dsimp only [z]; rw [if_pos ⟨hh4, hle_d⟩]; omega
        · suffices hEmpty : J.filter (fun i => h ≤ b[i]) = ∅ by rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiJ, hbi⟩
          have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
              G.neighborFinset (cB ⟨i, 0⟩) := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
            exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ i hiJ l)
          have hcard : ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card = b[i] := by
            rw [Finset.card_image_of_injective _ (fun l₁ l₂ heq => by
              have := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
              exact Fin.succ_injective _ this), Finset.card_univ, Fintype.card_fin]
          have hle := Finset.card_le_card hsub
          rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
          have := hv₀_max (cB ⟨i, 0⟩) (Finset.mem_univ _); omega
      exact ⟨S₁₁, Z₄, z, R₀', B₀', hZ4_sub, hdel_eq ▸ hRle', hdel_eq ▸ hBeq',
        hRdeg', hBdeg', hE, htau, hhit⟩

end Erdos561
