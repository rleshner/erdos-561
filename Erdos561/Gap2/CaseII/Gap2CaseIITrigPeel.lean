module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryM1

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. General 1-Skip Degree Peel (`degree_peel_sum_skip_one`) -/

/-- General 1-skip degree peel: skips a single layer `s ∈ Icc (M + 1) D`, requiring
zero-offset only on `Icc (M + 1) (s - 1)` and allowing arbitrary `(αf, βf)` on `Icc (s + 1) D`. -/
theorem degree_peel_sum_skip_one {N D M s L_bound : ℕ}
    (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (_hsD : s ≤ D)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    set F₀ := shiftFam n m d₀ S₀ k
    by_cases hdegM : ∀ v : Fin N, G.degree v ≤ M
    · have htau1 : ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have ⟨hsum, hz⟩ := hzo h hh
          have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdegM v; omega) hz))
      have htau2 : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have hsum := hhi h hh
          have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdegM v; omega)))
      rw [htau1, htau2, add_zero, add_zero]
      exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) M)
        (hIH le_rfl hn hm hS₀ hG hL)
    · push Not at hdegM
      obtain ⟨v₀, hv₀⟩ := hdegM
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : M + 1 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hG₁_eq : G₁ = deleteVertsEdges G {v} := by
        ext x y; simp [G₁, deleteVertexEdges, deleteVertsEdges]
      set S₁ := finsetAdd S₀ (Finset.range 2)
      have hS₁ : ∀ z ∈ S₁, z ≤ d₀ + 1 := finsetAdd_range_le hS₀
      have hG₁_arr : ArrowsFam G₁ (shiftFam n m (d₀ + 1) S₁ k) := by
        rw [hG₁_eq]; simpa [Finset.card_singleton] using arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) S₁ k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl (d₀ + 1) S₁ hS₁ hG₁_arr hL₁
      have hW_drop : ∑ h ∈ Finset.Icc 1 M, layerW F₀ h ≤
          M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
        calc ∑ h ∈ Finset.Icc 1 M, layerW F₀ h
            ≤ ∑ h ∈ Finset.Icc 1 M, (1 + layerW (shiftFam n m (d₀ + 1) S₁ k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
      have htau1_drop : ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G (αf h) (βf h) ≤
          (min (G.degree v) (s - 1) - M) + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have ⟨hsum, hz⟩ := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_zeroOffset (fun u => by have := hv_max u (Finset.mem_univ u); omega) hz)
            omega
        calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc (M + 1) (s - 1), if h ≤ G.degree v then 1 else 0) +
                ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (min (G.degree v) (s - 1) - M) + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc (M + 1) (s - 1)).filter (fun h => h ≤ G.degree v) ⊆
                  Finset.Icc (M + 1) (min (G.degree v) (s - 1)) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                rcases Finset.mem_Icc.mp h1 with ⟨ha, hb⟩
                exact Finset.mem_Icc.mpr ⟨ha, le_min h2 hb⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      have htau2_drop : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) ≤
          (G.degree v + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc (s + 1) D,
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v + 1 then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v + 1
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have hsum := hhi h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_of_deg_lt_add (fun u => by have := hv_max u (Finset.mem_univ u); omega))
            omega
        calc ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc (s + 1) D, if h ≤ G.degree v + 1 then 1 else 0) +
                ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (G.degree v + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc (s + 1) D).filter (fun h => h ≤ G.degree v + 1) ⊆
                  Finset.Icc (s + 1) (G.degree v + 1) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      omega


/-! ### 3. `M = 2` Double-Tau Peeling Engine (`degree_peel_sum_double_tau_M2_*`) -/

private lemma edgeSet_ncard_indep_delete {N : ℕ} (G : SimpleGraph (Fin N)) (Z : Finset (Fin N))
    (hind : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) (hdeg : ∀ v ∈ Z, G.degree v = 3) :
    G.edgeSet.ncard = 3 * Z.card + (deleteVertsEdges G Z).edgeSet.ncard := by
  induction Z using Finset.induction_on with
  | empty =>
    have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
    rw [hEq]; simp
  | @insert a s ha ih =>
    have hind_s : ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v := fun u hu v hv =>
      hind u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    have hdeg_s : ∀ v ∈ s, G.degree v = 3 := fun v hv => hdeg v (Finset.mem_insert_of_mem hv)
    have h1 := ih hind_s hdeg_s
    have hEq : deleteVertsEdges G (insert a s) = deleteVertexEdges (deleteVertsEdges G s) a := by
      ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto
    have hdeg_a : (deleteVertsEdges G s).degree a = 3 := by
      have hnb : (deleteVertsEdges G s).neighborFinset a = G.neighborFinset a := by
        ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [deleteVertsEdges]
        exact ⟨fun h => h.1, fun hadj => ⟨hadj, ha, fun hws => hind a (Finset.mem_insert_self a s) w
          (Finset.mem_insert_of_mem hws) hadj⟩⟩
      rw [← (deleteVertsEdges G s).card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree]
      exact hdeg a (Finset.mem_insert_self a s)
    have h2 := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G s) a
    rw [hEq, Finset.card_insert_of_notMem ha]; omega

private lemma exists_two_nonadj_interior_D3 {N : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : LovaszComp G 3 1 2 K) :
    ∃ u ∈ K, ∃ w ∈ K, u ≠ w ∧ ¬ G.Adj u w ∧
      (∀ x, G.Adj u x → x ∈ K) ∧ (∀ x, G.Adj w x → x ∈ K) := by
  have hK5 : 5 ≤ K.card := hK.hge_odd ⟨1, rfl⟩
  let K_int := K.filter (fun v => ∀ x, G.Adj v x → x ∈ K)
  have hbdry_card : (K \ K_int).card ≤ 1 := by
    have hsum : (K \ K_int).card ≤ ∑ v ∈ K, (3 - degIn G K v) := by
      have h1 : (K \ K_int).card = ∑ _ ∈ K \ K_int, 1 := by simp
      rw [h1]
      refine le_trans (Finset.sum_le_sum (fun v hv => ?_))
        (Finset.sum_le_sum_of_subset (Finset.sdiff_subset : K \ K_int ⊆ K))
      have hvK := (Finset.mem_sdiff.mp hv).1
      have hnot := (Finset.mem_sdiff.mp hv).2
      have hex : ∃ x, G.Adj v x ∧ x ∉ K := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨hvK, hall⟩)
      obtain ⟨x, hadj, hxK⟩ := hex
      have hsub : K.filter (G.Adj v) ⊆ (G.neighborFinset v).erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun heq => hxK (heq ▸ (Finset.mem_filter.mp hy).1),
          (mem_neighborFinset G v y).mpr (Finset.mem_filter.mp hy).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G v x).mpr hadj),
          G.card_neighborFinset_eq_degree, hK.hdeg_G v hvK] at hc
      unfold degIn; change 1 ≤ 3 - (K.filter (G.Adj v)).card; omega
    have hb := hK.hb_le; unfold bdryDef at hb; omega
  have hKint_card : 4 ≤ K_int.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K : K_int ⊆ K)
    change (K \ K_int).card + K_int.card = K.card at hs
    omega
  by_cases hEq : K_int = K
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < K_int.card)
    have hlt : (G.neighborFinset u).card < (K_int.erase u).card := by
      rw [G.card_neighborFinset_eq_degree, hK.hdeg_G u (Finset.mem_filter.mp hu).1,
          Finset.card_erase_of_mem hu, hEq]; omega
    obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw_ne := (Finset.mem_erase.mp hw).1
    have hw_int := (Finset.mem_erase.mp hw).2
    exact ⟨u, (Finset.mem_filter.mp hu).1, w, (Finset.mem_filter.mp hw_int).1, hw_ne.symm,
      fun hadj => hwn ((mem_neighborFinset G u w).mpr hadj),
      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw_int).2⟩
  · have hsdiff_ne : (K \ K_int).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub; exact hEq (Finset.Subset.antisymm (Finset.filter_subset _ K) hsub)
    have hKint_ne : K_int.Nonempty := Finset.card_pos.mp (by omega)
    have hunion : K_int ∪ (K \ K_int) = K := Finset.union_sdiff_of_subset (Finset.filter_subset _ K)
    obtain ⟨u, hu, v, hv, huv⟩ := hK.hconn K_int (K \ K_int) hunion Finset.disjoint_sdiff hKint_ne hsdiff_ne
    have hsub : (K_int.erase u) ∩ G.neighborFinset u ⊆ (G.neighborFinset u).erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).2),
        (Finset.mem_inter.mp hx).2⟩
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv),
        G.card_neighborFinset_eq_degree, hK.hdeg_G u (Finset.mem_filter.mp hu).1] at hc1
    have hlt : ((K_int.erase u) ∩ G.neighborFinset u).card < (K_int.erase u).card := by
      rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw_ne := (Finset.mem_erase.mp hw).1
    have hw_int := (Finset.mem_erase.mp hw).2
    exact ⟨u, (Finset.mem_filter.mp hu).1, w, (Finset.mem_filter.mp hw_int).1, hw_ne.symm,
      fun hadj => hwn (Finset.mem_inter.mpr ⟨hw, (mem_neighborFinset G u w).mpr hadj⟩),
      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw_int).2⟩

/-- **Base `M = 2` Double-Tau Bound (`double_tau_M2_base`)**:
At `Δ(H₀) ≤ 3`, proves `W_1(F₀) + W_2(F₀) + 2 * tauAB H₀ 1 2 ≤ H₀.edgeSet.ncard`. -/
theorem double_tau_M2_base {N L_bound : ℕ}
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ 3)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h) + 2 * tauAB H₀ 1 2 ≤ H₀.edgeSet.ncard := by
  by_cases hcol : HasABColoring H₀ 1 2
  · rw [tauAB_eq_zero_of_hasABColoring hcol, mul_zero, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) 2)
      (hIH le_rfl hn hm hS₀ hH₀ hLlt)
  · obtain ⟨Ks₀, hnd, hdisj, _, hcomp, _, _, _, _, _, hD3, _⟩ :=
      iterated_lovasz_extraction H₀ 3 1 2 le_rfl le_rfl (by omega) rfl hdeg hcol
        ⟨fun _ => ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, fun he => absurd he (by decide)⟩
    have htau_le : tauAB H₀ 1 2 + 1 ≤ Ks₀.length := (hD3 ⟨rfl, rfl, rfl⟩).1
    let pairOf : Finset (Fin N) → Finset (Fin N) := fun K =>
      if hK : K ∈ Ks₀ then
        let h := exists_two_nonadj_interior_D3 (hcomp K hK)
        {h.choose, h.choose_spec.2.choose}
      else ∅
    have hpair_sub : ∀ K ∈ Ks₀.toFinset, pairOf K ⊆ K := fun K hK => by
      have hKm := List.mem_toFinset.mp hK
      simp only [pairOf, dif_pos hKm]
      have h := exists_two_nonadj_interior_D3 (hcomp K hKm)
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h.choose_spec.1
      · rw [Finset.mem_singleton.mp hx2]; exact h.choose_spec.2.choose_spec.1
    have hpair_card : ∀ K ∈ Ks₀.toFinset, (pairOf K).card = 2 := fun K hK => by
      have hKm := List.mem_toFinset.mp hK
      simp only [pairOf, dif_pos hKm]
      exact Finset.card_pair (exists_two_nonadj_interior_D3 (hcomp K hKm)).choose_spec.2.choose_spec.2.1
    have hdisj_fin : (Ks₀.toFinset : Set (Finset (Fin N))).PairwiseDisjoint pairOf := by
      intro K₁ hK₁ K₂ hK₂ hne
      have hdK : Disjoint K₁ K₂ := hdisj.forall
        (List.mem_toFinset.mp hK₁) (List.mem_toFinset.mp hK₂) hne
      exact hdK.mono (hpair_sub K₁ hK₁) (hpair_sub K₂ hK₂)
    set Z := Ks₀.toFinset.biUnion pairOf
    have hZ_card : Z.card = 2 * Ks₀.length := by
      rw [Finset.card_biUnion hdisj_fin, Finset.sum_congr rfl hpair_card, Finset.sum_const,
          smul_eq_mul, List.toFinset_card_of_nodup hnd, mul_comm]
    have hZ_ind : ∀ u ∈ Z, ∀ v ∈ Z, ¬ H₀.Adj u v := by
      intro u hu v hv hadj
      rcases Finset.mem_biUnion.mp hu with ⟨K₁, hK₁, hu₁⟩
      rcases Finset.mem_biUnion.mp hv with ⟨K₂, hK₂, hv₂⟩
      have hK₁m := List.mem_toFinset.mp hK₁
      have hK₂m := List.mem_toFinset.mp hK₂
      have hu_int : ∀ x, H₀.Adj u x → x ∈ K₁ := by
        simp only [pairOf, dif_pos hK₁m, Finset.mem_insert, Finset.mem_singleton] at hu₁
        have h := exists_two_nonadj_interior_D3 (hcomp K₁ hK₁m)
        rcases hu₁ with rfl | rfl
        · exact h.choose_spec.2.choose_spec.2.2.2.1
        · exact h.choose_spec.2.choose_spec.2.2.2.2
      have hvK₁ : v ∈ K₁ := hu_int v hadj
      have hvK₂ : v ∈ K₂ := hpair_sub K₂ hK₂ hv₂
      by_cases hEq : K₁ = K₂
      · subst hEq
        simp only [pairOf, dif_pos hK₁m, Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₂
        have h := exists_two_nonadj_interior_D3 (hcomp K₁ hK₁m)
        have hna := h.choose_spec.2.choose_spec.2.2.1
        rcases hu₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
        · exact H₀.loopless.irrefl _ hadj
        · exact hna hadj
        · exact hna hadj.symm
        · exact H₀.loopless.irrefl _ hadj
      · exact Finset.disjoint_left.mp
          (hdisj.forall hK₁m hK₂m hEq) hvK₁ hvK₂
    have hZ_deg : ∀ v ∈ Z, H₀.degree v = 3 := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨K, hK, hvK⟩
      exact (hcomp K (List.mem_toFinset.mp hK)).hdeg_G v (hpair_sub K hK hvK)
    have he_eq := edgeSet_ncard_indep_delete H₀ Z hZ_ind hZ_deg
    set H_rem := deleteVertsEdges H₀ Z
    set S_rem := finsetAdd S₀ (Finset.range (Z.card + 1))
    have hS_rem : ∀ x ∈ S_rem, x ≤ d₀ + Z.card := fun x hx => by
      rcases mem_finsetAdd_iff.mp hx with ⟨a, ha, b, hb, rfl⟩
      have := hS₀ a ha; have := Finset.mem_range.mp hb; omega
    have hH_rem_arr : ArrowsFam H_rem (shiftFam n m (d₀ + Z.card) S_rem k) :=
      arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hH₀ Z
    have hL_rem : targetLFam (shiftFam n m (d₀ + Z.card) S_rem k) < L_bound :=
      lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ Z.card) hLlt
    have he_rem : ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + Z.card) S_rem k) h ≤ H_rem.edgeSet.ncard :=
      le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm (d₀ + Z.card) S_rem k) 2)
        (hIH le_rfl hn hm hS_rem hH_rem_arr hL_rem)
    have hdrop : ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h ≤
        2 * Z.card + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + Z.card) S_rem k) h := by
      calc ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h
          ≤ ∑ h ∈ Finset.Icc 1 2, (Z.card + layerW (shiftFam n m (d₀ + Z.card) S_rem k) h) :=
            Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop_card_le hn hm hS₀ (Finset.mem_Icc.mp hh).1 Z.card)
        _ = 2 * Z.card + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + Z.card) S_rem k) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    omega

/-- **`M = 2` Double-Tau Degree Peel (Zero-Offset Tail `Icc 5 D`)**:
For any `4 ≤ D`, `α₂ + β₂ = 3`, and zero-offset `(αf, βf)` on `Icc 5 D`:
`W_1(F') + W_2(F') + 2 * tauAB H α₂ β₂ + ∑_{5..D} tauAB H (αf h) (βf h) ≤ e(H)`. -/
theorem degree_peel_sum_double_tau_M2_zero {N D L_bound α₂ β₂ : ℕ}
    (_hD4 : 4 ≤ D) (hsum2 : α₂ + β₂ = 3)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 5 D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d' S' k) h) + 2 * tauAB H α₂ β₂ +
      (∑ h ∈ Finset.Icc 5 D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h) + 2 * tauAB G α₂ β₂ +
        (∑ h ∈ Finset.Icc 5 D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg3 : ∀ v : Fin N, G.degree v ≤ 3
    · have htau5 : ∑ h ∈ Finset.Icc 5 D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have ⟨hsum, hz⟩ := hzo h hh; have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg3 v; omega) hz))
      rw [htau5, add_zero]
      by_cases hα0 : α₂ = 0
      · have h0 : tauAB G α₂ β₂ = 0 := tauAB_eq_zero_of_hasABColoring
          (hasABColoring_zeroOffset (fun v => by have := hdeg3 v; omega) (Or.inl hα0))
        rw [h0, mul_zero, add_zero]
        exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) 2)
          (hIH le_rfl hn hm hS₀ hG hL)
      · by_cases hβ0 : β₂ = 0
        · have h0 : tauAB G α₂ β₂ = 0 := tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg3 v; omega) (Or.inr (Or.inl hβ0)))
          rw [h0, mul_zero, add_zero]
          exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) 2)
            (hIH le_rfl hn hm hS₀ hG hL)
        · have hcases : (α₂ = 1 ∧ β₂ = 2) ∨ (α₂ = 2 ∧ β₂ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact double_tau_M2_base hdeg3 hn hm hS₀ hG hIH hL
          · rw [tauAB_comm]; exact double_tau_M2_base hdeg3 hn hm hS₀ hG hIH hL
    · push Not at hdeg3
      obtain ⟨v₀, hv₀⟩ := hdeg3
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : 4 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hG₁_eq : G₁ = deleteVertsEdges G {v} := by
        ext x y; simp [G₁, deleteVertexEdges, deleteVertsEdges]
      set S₁ := finsetAdd S₀ (Finset.range 2)
      have hS₁ : ∀ z ∈ S₁, z ≤ d₀ + 1 := finsetAdd_range_le hS₀
      have hG₁_arr : ArrowsFam G₁ (shiftFam n m (d₀ + 1) S₁ k) := by
        rw [hG₁_eq]; simpa [Finset.card_singleton] using arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) S₁ k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl (d₀ + 1) S₁ hS₁ hG₁_arr hL₁
      have hW_drop : ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h ≤
          2 + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
        calc ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ Finset.Icc 1 2, (1 + layerW (shiftFam n m (d₀ + 1) S₁ k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = 2 + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + 1) S₁ k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      have htau2_drop : tauAB G α₂ β₂ ≤ 1 + tauAB G₁ α₂ β₂ := by
        have := tauAB_le_deleteVertexEdges_succ G v α₂ β₂
        change tauAB G α₂ β₂ ≤ tauAB G₁ α₂ β₂ + 1 at this; omega
      have htau5_drop : ∑ h ∈ Finset.Icc 5 D, tauAB G (αf h) (βf h) ≤
          (G.degree v - 4) + ∑ h ∈ Finset.Icc 5 D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc 5 D,
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have ⟨hsum, hz⟩ := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_zeroOffset (fun u => by have := hv_max u (Finset.mem_univ u); omega) hz)
            omega
        calc ∑ h ∈ Finset.Icc 5 D, tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc 5 D, if h ≤ G.degree v then 1 else 0) +
                ∑ h ∈ Finset.Icc 5 D, tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (G.degree v - 4) + ∑ h ∈ Finset.Icc 5 D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc 5 D).filter (fun h => h ≤ G.degree v) ⊆
                  Finset.Icc 5 (G.degree v) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      omega

end Erdos561
