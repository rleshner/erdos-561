module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtRem

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Maximum-Matching Odd-Cycle Peeling for `Δ(H) ≤ 2` -/

private lemma edgeFinset_card_eq_ncard_p3 {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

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
  have hM_deg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
    have h1 : M.degree v = (M.edgeFinset.filter (fun e => v ∈ e)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
      · intro w hw
        have hadj := (SimpleGraph.mem_neighborFinset ..).mp hw
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left v w⟩
      · intro w₁ _ w₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd rfl (H.ne_of_adj (hM_le ((SimpleGraph.mem_neighborFinset ..).mp ‹_›)))
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heM, hve⟩
        induction e using Sym2.ind with | _ x y =>
        have hadj : M.Adj x y := SimpleGraph.mem_edgeFinset.mp heM
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨y, (SimpleGraph.mem_neighborFinset ..).mpr hadj, rfl⟩
        · exact ⟨x, (SimpleGraph.mem_neighborFinset ..).mpr hadj.symm, Sym2.eq_swap⟩
    rw [h1, hM_ef]; exact hEM_deg v
  let H_rem : SimpleGraph (Fin N) := H \ M
  have hdeg_add : ∀ v : Fin N, M.degree v + H_rem.degree v = H.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (M.neighborFinset v) (H_rem.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact ((SimpleGraph.mem_neighborFinset ..).mp h2).2 ((SimpleGraph.mem_neighborFinset ..).mp h1)
    have hunion : M.neighborFinset v ∪ H_rem.neighborFinset v = H.neighborFinset v := by
      ext w; simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, H_rem, SimpleGraph.sdiff_adj]
      constructor
      · rintro (h | h); exact hM_le h; exact h.1
      · intro h; by_cases hM : M.Adj v w; exact Or.inl hM; exact Or.inr ⟨h, hM⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let Z_odd : Finset (Fin N) := Finset.univ.filter (fun v => 2 ≤ H_rem.degree v)
  have hZ_M0 : ∀ v ∈ Z_odd, M.degree v = 0 := fun v hv => by
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hdeg_add v
    have h3 := hdeg2 v; omega
  have hZ_rem2 : ∀ v ∈ Z_odd, H_rem.degree v = 2 := fun v hv => by
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hdeg_add v
    have h3 := hdeg2 v; omega
  -- No two vertices of `Z_odd` are adjacent in `H` (otherwise adding `{u, v}` increases `|E_M|`).
  have hZ_indep : ∀ u ∈ Z_odd, ∀ v ∈ Z_odd, ¬ H.Adj u v := fun u hu v hv huv => by
    have hnotM : s(u, v) ∉ E_M := fun hm => by
      have hadj : M.Adj u v := (hM_adj u v).mpr hm
      have hpos : 0 < M.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset ..).mpr hadj⟩
      have := hZ_M0 u hu; omega
    have hmem_ins : insert s(u, v) E_M ∈ Matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr huv) hEM_sub), fun x => ?_⟩
      by_cases hx : x ∈ s(u, v)
      · have hM0_filt : ∀ y : Fin N, M.degree y = 0 → (E_M.filter (fun e => y ∈ e)).card = 0 := fun y hy => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hye
          induction e using Sym2.ind with | _ a b =>
          have hadj : M.Adj a b := (hM_adj a b).mpr he
          have hpos : 0 < M.degree y := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            rcases Sym2.mem_iff.mp hye with rfl | rfl
            · exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset ..).mpr hadj⟩
            · exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset ..).mpr hadj.symm⟩
          omega
        rcases Sym2.mem_iff.mp hx with hxu | hxv
        · rw [hxu, Finset.filter_insert, if_pos (Sym2.mem_mk_left u v),
            Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1),
            hM0_filt u (hZ_M0 u hu)]
        · rw [hxv, Finset.filter_insert, if_pos (Sym2.mem_mk_right u v),
            Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1),
            hM0_filt v (hZ_M0 v hv)]
      · rw [Finset.filter_insert, if_neg hx]; exact hEM_deg x
    have hle := hEM_max _ hmem_ins
    rw [Finset.card_insert_of_notMem hnotM] at hle; omega
  -- Every neighbor of `v ∈ Z_odd` in `H` has `M`-degree 1 (otherwise adding `{v, w}` increases `|E_M|`).
  have hZ_nbr_M1 : ∀ v ∈ Z_odd, ∀ w : Fin N, H.Adj v w → M.degree w = 1 := fun v hv w hvw => by
    have hMle := hM_deg w
    by_contra hne
    have hMw0 : M.degree w = 0 := by omega
    have hnotM : s(v, w) ∉ E_M := fun hm => by
      have hadj : M.Adj v w := (hM_adj v w).mpr hm
      have hpos : 0 < M.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset ..).mpr hadj⟩
      have := hZ_M0 v hv; omega
    have hM0_filt : ∀ x : Fin N, M.degree x = 0 → (E_M.filter (fun e => x ∈ e)).card = 0 := fun x hx => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hxe
      induction e using Sym2.ind with | _ a b =>
      have hadj : M.Adj a b := (hM_adj a b).mpr he
      have hpos : 0 < M.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset ..).mpr hadj⟩
        · exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset ..).mpr hadj.symm⟩
      omega
    have hmem_ins : insert s(v, w) E_M ∈ Matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hvw) hEM_sub), fun x => ?_⟩
      by_cases hx : x ∈ s(v, w)
      · rcases Sym2.mem_iff.mp hx with hxv | hxw
        · rw [hxv, Finset.filter_insert, if_pos (Sym2.mem_mk_left v w),
            Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1),
            hM0_filt v (hZ_M0 v hv)]
        · rw [hxw, Finset.filter_insert, if_pos (Sym2.mem_mk_right v w),
            Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1),
            hM0_filt w hMw0]
      · rw [Finset.filter_insert, if_neg hx]; exact hEM_deg x
    have hle := hEM_max _ hmem_ins
    rw [Finset.card_insert_of_notMem hnotM] at hle; omega
  -- Injection `Z_odd → E_M`: for each `v ∈ Z_odd`, pick a neighbor `w` of `v` in `H`, and its unique `M`-edge `s(w, w') ∈ E_M`.
  have hex_Me : ∀ v ∈ Z_odd, ∃ w w' : Fin N, H.Adj v w ∧ M.Adj w w' := fun v hv => by
    have hpos : 0 < H_rem.degree v := by have := hZ_rem2 v hv; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hvw : H.Adj v w := ((SimpleGraph.mem_neighborFinset ..).mp hw).1
    have hMw1 : M.degree w = 1 := hZ_nbr_M1 v hv w hvw
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hMw1
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset w).card)
    exact ⟨w, w', hvw, (SimpleGraph.mem_neighborFinset ..).mp hw'⟩
  let f_e : Fin N → Sym2 (Fin N) := fun v =>
    if hv : v ∈ Z_odd then s((hex_Me v hv).choose, (hex_Me v hv).choose_spec.choose) else s(v, v)
  have hf_mem : ∀ v ∈ Z_odd, f_e v ∈ E_M := fun v hv => by
    simp only [f_e, dif_pos hv]
    exact (hM_adj _ _).mp (hex_Me v hv).choose_spec.choose_spec.2
  have hf_inj : Set.InjOn f_e (Z_odd : Set (Fin N)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe] at hv₁ hv₂
    by_contra hne
    simp only [f_e, dif_pos hv₁, dif_pos hv₂] at heq
    set w₁ := (hex_Me v₁ hv₁).choose
    set w₁' := (hex_Me v₁ hv₁).choose_spec.choose
    set w₂ := (hex_Me v₂ hv₂).choose
    set w₂' := (hex_Me v₂ hv₂).choose_spec.choose
    have h1 := (hex_Me v₁ hv₁).choose_spec.choose_spec
    have h2 := (hex_Me v₂ hv₂).choose_spec.choose_spec
    rcases Sym2.eq_iff.mp heq with ⟨hw_eq, hw'_eq⟩ | ⟨hw_eq, hw'_eq⟩
    · -- `w₁ = w₂` and `w₁' = w₂'`: `w₁` has 3 distinct neighbors `v₁, v₂, w₁'` in `H`, contradicting `H.degree w₁ ≤ 2`.
      have hvw2 : H.Adj v₂ w₁ := by
        have hw12 : w₁ = w₂ := hw_eq
        have h21 : H.Adj v₂ w₂ := h2.1
        rw [← hw12] at h21; exact h21
      have hne1 : v₁ ≠ w₁' := fun h => by
        have hpos : 0 < M.degree v₁ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset ..).mpr (h ▸ h1.2.symm)⟩
        have := hZ_M0 v₁ hv₁; omega
      have hne2 : v₂ ≠ w₁' := fun h => by
        have hpos : 0 < M.degree v₂ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset ..).mpr (h ▸ h1.2.symm)⟩
        have := hZ_M0 v₂ hv₂; omega
      have hsub : ({v₁, v₂, w₁'} : Finset (Fin N)) ⊆ H.neighborFinset w₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset ..).mpr h1.1.symm
        · exact (SimpleGraph.mem_neighborFinset ..).mpr hvw2.symm
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hM_le h1.2)
      have hcard3 : ({v₁, v₂, w₁'} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hne1]),
          Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdeg2 w₁; omega
    · -- `w₁ = w₂'` and `w₁' = w₂`: 3-edge augmenting path `v₁ - w₁ - w₂ - v₂` increases `|E_M|` by 1!
      have hMw1w2 : M.Adj w₁ w₂ := by
        have h12 : M.Adj w₁ w₁' := h1.2
        rw [hw'_eq] at h12; exact h12
      have he_mem : s(w₁, w₂) ∈ E_M := (hM_adj w₁ w₂).mp hMw1w2
      have hvw1_notM : s(v₁, w₁) ∉ E_M := fun hm => by
        have hpos : 0 < M.degree v₁ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset ..).mpr ((hM_adj ..).mpr hm)⟩
        have := hZ_M0 v₁ hv₁; omega
      have hvw2_notM : s(v₂, w₂) ∉ E_M := fun hm => by
        have hpos : 0 < M.degree v₂ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w₂, (SimpleGraph.mem_neighborFinset ..).mpr ((hM_adj ..).mpr hm)⟩
        have := hZ_M0 v₂ hv₂; omega
      have hne_e12 : s(v₁, w₁) ≠ s(v₂, w₂) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨hvv, _⟩ | ⟨hvw, _⟩
        · exact hne hvv
        · have hpos : 0 < M.degree v₁ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset ..).mpr (hvw ▸ hMw1w2.symm)⟩
          have := hZ_M0 v₁ hv₁; omega
      let E' := insert s(v₁, w₁) (insert s(v₂, w₂) (E_M.erase s(w₁, w₂)))
      have hE'_mem : E' ∈ Matchings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun x => ?_⟩
        · refine Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr h1.1)
            (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr h2.1)
              (Finset.Subset.trans (Finset.erase_subset ..) hEM_sub))
        · have hM0_filt : ∀ y : Fin N, M.degree y = 0 → (E_M.filter (fun e => y ∈ e)).card = 0 := fun y hy => by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hye
            induction e using Sym2.ind with | _ a b =>
            have hadj : M.Adj a b := (hM_adj a b).mpr he
            have hpos : 0 < M.degree y := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              rcases Sym2.mem_iff.mp hye with rfl | rfl
              · exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset ..).mpr hadj⟩
              · exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset ..).mpr hadj.symm⟩
            omega
          have her0 : ∀ y : Fin N, y ∈ s(w₁, w₂) → ((E_M.erase s(w₁, w₂)).filter (fun e => y ∈ e)).card = 0 := fun y hy => by
            have h1' := hEM_deg y
            have h2' : ((E_M.erase s(w₁, w₂)).filter (fun e => y ∈ e)).card + 1 =
                (E_M.filter (fun e => y ∈ e)).card := by
              have hsub_er : (E_M.erase s(w₁, w₂)).filter (fun e => y ∈ e) =
                  (E_M.filter (fun e => y ∈ e)).erase s(w₁, w₂) := by
                ext e; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
              rw [hsub_er]
              exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he_mem, hy⟩)
            omega
          have hv1_ne_w2 : v₁ ≠ w₂ := fun h => by
            have hpos : 0 < M.degree v₁ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset ..).mpr (h ▸ hMw1w2.symm)⟩
            have := hZ_M0 v₁ hv₁; omega
          have hv2_ne_w1 : v₂ ≠ w₁ := fun h => by
            have hpos : 0 < M.degree v₂ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w₂, (SimpleGraph.mem_neighborFinset ..).mpr (h ▸ hMw1w2)⟩
            have := hZ_M0 v₂ hv₂; omega
          have hw1_ne_w2 : w₁ ≠ w₂ := M.ne_of_adj hMw1w2
          by_cases hx1 : x ∈ s(v₁, w₁)
          · have hx2 : x ∉ s(v₂, w₂) := by
              rcases Sym2.mem_iff.mp hx1 with hxv | hxw
              · rw [hxv]; simp [Sym2.mem_iff, hne, hv1_ne_w2]
              · rw [hxw]; simp [Sym2.mem_iff, hv2_ne_w1.symm, hw1_ne_w2]
            have hbase0 : ((E_M.erase s(w₁, w₂)).filter (fun e => x ∈ e)).card = 0 := by
              rcases Sym2.mem_iff.mp hx1 with hxv | hxw
              · rw [hxv]
                have := hM0_filt v₁ (hZ_M0 v₁ hv₁)
                have hle_er := Finset.card_le_card (Finset.filter_subset_filter (fun e => v₁ ∈ e) (Finset.erase_subset s(w₁, w₂) E_M))
                omega
              · rw [hxw]; exact her0 w₁ (Sym2.mem_mk_left w₁ w₂)
            dsimp only [E']
            rw [Finset.filter_insert, if_pos hx1, Finset.filter_insert, if_neg hx2]
            have hcard_ins := Finset.card_insert_le s(v₁, w₁) ((E_M.erase s(w₁, w₂)).filter (fun e => x ∈ e))
            omega
          · by_cases hx2 : x ∈ s(v₂, w₂)
            · have hbase0 : ((E_M.erase s(w₁, w₂)).filter (fun e => x ∈ e)).card = 0 := by
                rcases Sym2.mem_iff.mp hx2 with hxv | hxw
                · rw [hxv]
                  have := hM0_filt v₂ (hZ_M0 v₂ hv₂)
                  have hle_er := Finset.card_le_card (Finset.filter_subset_filter (fun e => v₂ ∈ e) (Finset.erase_subset s(w₁, w₂) E_M))
                  omega
                · rw [hxw]; exact her0 w₂ (Sym2.mem_mk_right w₁ w₂)
              dsimp only [E']
              rw [Finset.filter_insert, if_neg hx1, Finset.filter_insert, if_pos hx2]
              have hcard_ins := Finset.card_insert_le s(v₂, w₂) ((E_M.erase s(w₁, w₂)).filter (fun e => x ∈ e))
              omega
            · dsimp only [E']
              rw [Finset.filter_insert, if_neg hx1, Finset.filter_insert, if_neg hx2]
              exact le_trans (Finset.card_le_card (Finset.filter_subset_filter (fun e => x ∈ e) (Finset.erase_subset ..))) (hEM_deg x)
      have hcard_E' : E'.card = E_M.card + 1 := by
        have hnot1 : s(v₁, w₁) ∉ insert s(v₂, w₂) (E_M.erase s(w₁, w₂)) := by
          simp [hne_e12, hvw1_notM]
        have hnot2 : s(v₂, w₂) ∉ E_M.erase s(w₁, w₂) := fun hm => hvw2_notM (Finset.mem_of_mem_erase hm)
        dsimp only [E']
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
        have := Finset.card_erase_add_one he_mem; omega
      have hle := hEM_max _ hE'_mem; omega
  have hZ_le_M : Z_odd.card ≤ E_M.card :=
    Finset.card_le_card_of_injOn f_e (fun v hv => Finset.mem_coe.mpr (hf_mem v (Finset.mem_coe.mp hv))) hf_inj
  -- Define `R₀ := M` and `B₀ := deleteVertsEdges H_rem Z_odd`.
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
  -- Edge count: `H.edgeFinset` partitions into `M.edgeFinset`, `B₀.edgeFinset`, and the `2 * Z_odd.card` edges of `H_rem` incident to `Z_odd`.
  have hE_tot : 3 * Z_odd.card + B₀.edgeSet.ncard ≤ H.edgeSet.ncard := by
    let E_Z := H_rem.edgeFinset.filter (fun e => ∃ v ∈ Z_odd, v ∈ e)
    have hEZ_card : E_Z.card = 2 * Z_odd.card := by
      -- Since `Z_odd` is independent in `H`, every edge in `E_Z` has a UNIQUE endpoint in `Z_odd`.
      have hbi : E_Z = Z_odd.biUnion (fun v => (H_rem.neighborFinset v).image (fun w => s(v, w))) := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [E_Z, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_biUnion, Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hxy, v, hvZ, hve⟩
          rcases Sym2.mem_iff.mp hve with hvx | hvy
          · exact ⟨v, hvZ, y, hvx ▸ hxy, by rw [hvx]⟩
          · exact ⟨v, hvZ, x, hvy ▸ hxy.symm, by rw [hvy, Sym2.eq_swap]⟩
        · rintro ⟨v, hvZ, w, hvw, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hvw, v, hvZ, Sym2.mem_mk_left v w⟩
          · exact ⟨hvw.symm, v, hvZ, Sym2.mem_mk_right w v⟩
      have hdisj_bi : (Z_odd : Set (Fin N)).PairwiseDisjoint
          (fun v => (H_rem.neighborFinset v).image (fun w => s(v, w))) := by
        intro v₁ hv₁ v₂ hv₂ hne
        rw [Finset.mem_coe] at hv₁ hv₂
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨w₁, hw₁, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨w₂, hw₂, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨hv_eq, _⟩ | ⟨h1, _⟩
        · exact hne hv_eq.symm
        · exact hZ_indep v₁ hv₁ v₂ hv₂ (h1.symm ▸ ((SimpleGraph.mem_neighborFinset ..).mp hw₁).1)
      rw [hbi, Finset.card_biUnion hdisj_bi]
      have hper : ∀ v ∈ Z_odd, ((H_rem.neighborFinset v).image (fun w => s(v, w))).card = 2 := fun v hv => by
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨h1, h2⟩
          · exact hw
          · exact h2.trans h1)]
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hZ_rem2 v hv
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdisj_MB : Disjoint M.edgeFinset B₀.edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ u v =>
      exact (SimpleGraph.mem_edgeFinset.mp h2).2 (SimpleGraph.mem_edgeFinset.mp h1)
    have hdisj_MZ : Disjoint M.edgeFinset E_Z := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ u v =>
      exact (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h2).1).2 (SimpleGraph.mem_edgeFinset.mp h1)
    have hdisj_BZ : Disjoint B₀.edgeFinset E_Z := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ u v =>
      have hB := SimpleGraph.mem_edgeFinset.mp h1
      rcases (Finset.mem_filter.mp h2).2 with ⟨z, hzZ, hze⟩
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact hB.1.2.1 hzZ
      · exact hB.1.2.2 hzZ
    have hsub_H : M.edgeFinset ∪ B₀.edgeFinset ∪ E_Z ⊆ H.edgeFinset := by
      refine Finset.union_subset (Finset.union_subset (by rw [hM_ef]; exact hEM_sub) ?_) ?_
      · intro e he; induction e using Sym2.ind with | _ u v =>
        exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp he).1.1
      · intro e he; induction e using Sym2.ind with | _ u v =>
        exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1).1
    have hcard_u : (M.edgeFinset ∪ B₀.edgeFinset ∪ E_Z).card =
        M.edgeFinset.card + B₀.edgeFinset.card + E_Z.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_MZ, hdisj_BZ⟩),
        Finset.card_union_of_disjoint hdisj_MB]
    have hle := Finset.card_le_card hsub_H
    rw [hcard_u, hM_ef, hEZ_card] at hle
    have hB_eq_c : B₀.edgeFinset.card = B₀.edgeSet.ncard := by convert edgeFinset_card_eq_ncard_p3 B₀
    have hH_eq_c : H.edgeFinset.card = H.edgeSet.ncard := by convert edgeFinset_card_eq_ncard_p3 H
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
