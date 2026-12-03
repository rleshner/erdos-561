module

public import Erdos561.Gap2.Arith.Gap2CaseIIExpAbelArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIABPeelOdd

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma inducedOn_eF_le_halfCard {N M : ℕ} (H₀ : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (eF : ℕ) (he : (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF) (heF : 2 * eF ≤ M) :
    eF ≤ K.card / 2 := by
  have hhand := (inducedOn H₀ K).sum_degrees_eq_twice_card_edges
  have hncard : (inducedOn H₀ K).edgeFinset.card = (inducedOn H₀ K).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, (inducedOn H₀ K).coe_edgeFinset]
  have hsum_le : ∑ v : Fin N, (inducedOn H₀ K).degree v ≤ K.card * (K.card - 1) := by
    have hsplit : ∑ v : Fin N, (inducedOn H₀ K).degree v = ∑ v ∈ K, (inducedOn H₀ K).degree v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ K) (fun v _ hv => ?_)
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hadj : (inducedOn H₀ K).Adj v u := (SimpleGraph.mem_neighborFinset ..).mp hu
      exact hv hadj.1
    rw [hsplit]
    calc ∑ v ∈ K, (inducedOn H₀ K).degree v
        ≤ ∑ _v ∈ K, (K.card - 1) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hsub : (inducedOn H₀ K).neighborFinset v ⊆ K.erase v := by
            intro u hu
            have hadj : (inducedOn H₀ K).Adj v u := (SimpleGraph.mem_neighborFinset ..).mp hu
            exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hadj.2.1⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv] at hle
          exact hle
      _ = K.card * (K.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h2e : 2 * (M * (K.card / 2) + eF) ≤ K.card * (K.card - 1) := by omega
  set w := K.card / 2
  have hKc_le : K.card ≤ 2 * w + 1 := by omega
  by_cases hw0 : w = 0
  · have hK1 : K.card ≤ 1 := by omega
    have hprod0 : K.card * (K.card - 1) = 0 := by
      have h0 : K.card - 1 = 0 := by omega
      rw [h0, mul_zero]
    omega
  · have hprod_le : K.card * (K.card - 1) ≤ (2 * w + 1) * (2 * w) :=
      Nat.mul_le_mul hKc_le (by omega)
    by_contra hgt
    push Not at hgt
    have hMge : 2 * (w + 1) ≤ M := by omega
    have hmul : (2 * (w + 1)) * w ≤ M * w := Nat.mul_le_mul_right w hMge
    nlinarith only [h2e, hprod_le, hmul, hgt]

/-- Base multi-tau peel bound for `Δ(H₀) ≤ M`, `1 ≤ r_top ≤ M`, `1 ≤ α₀, β₀`, `α₀ + β₀ = M`:
`(∑ h ∈ Icc 1 r_top, layerW F₀ h) + (M - r_top + 1) * tauAB H₀ α₀ β₀ ≤ e(H₀) + (M - r_top + 1) * (Nat.log 2 r_top + 1 + off)`. -/
theorem peel_to_M_multi_tau_exp {N r_top M α₀ β₀ L_bound : ℕ}
    (hr1 : 1 ≤ r_top) (hrM : r_top ≤ M) (hM2 : 2 ≤ M)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum : α₀ + β₀ = M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
      (M - r_top + 1) * tauAB H₀ α₀ β₀ ≤
      H₀.edgeSet.ncard +
        (M - r_top + 1) * (Nat.log 2 r_top + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  by_cases htau0 : tauAB H₀ α₀ β₀ = 0
  · rw [htau0, mul_zero, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  have hcol : ¬ HasABColoring H₀ α₀ β₀ := fun hc => htau0 (tauAB_eq_zero_of_hasABColoring hc)
  have htau_pos : 1 ≤ tauAB H₀ α₀ β₀ := by omega
  set off : ℕ := if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1
  set mult : ℕ := M - r_top + 1
  have hcomp_ex : ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef H₀ M K) / 2) ∧
      M * (tauAB H₀ α₀ β₀ - off) ≤ 2 * (Ks.map (fun K => (M - bdryDef H₀ M K) / 2)).sum := by
    by_cases h1 : 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1)
    · have hoff : off = 0 := if_pos h1
      rw [hoff, Nat.sub_zero]
      have htau_eq : tauAB H₀ α₀ β₀ = tauAB H₀ 1 (M - 1) := by
        rcases h1.2 with rfl | rfl
        · have : β₀ = M - 1 := by omega
          rw [this]
        · have : α₀ = M - 1 := by omega
          rw [this, tauAB_swap]
      rw [htau_eq] at htau_pos ⊢
      obtain ⟨Ks, hnd, hdisj, _, hcomp, _, _, _, htau_ub⟩ :=
        exists_vd_small_comps_nu h1.1 hdeg htau_pos
      refine ⟨Ks, hnd, hdisj, fun K hK => ?_, htau_ub⟩
      have hKc := hcomp K hK
      have h1 := oddDegDComp_edges hKc
      have hcard := oddDegDComp_card_eq hKc
      have hdiv : (K.card - 1) / 2 = K.card / 2 := by omega
      rw [hdiv] at h1; exact h1
    · have hoff : off = 1 := if_neg h1
      rw [hoff]
      exact exists_ab_allM_comps hα1 hβ1 hsum hdeg hcol
  obtain ⟨Ks, hnd, hdisj, hKedges0, htau_ub⟩ := hcomp_ex
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt hrM hnd hdisj eF hKedges0
  have heF_le_w : ∀ i < Ks'.length, eF (Ks'.getD i ∅) ≤ (Ks'.getD i ∅).card / 2 := fun i hi => by
    have hget : Ks'.getD i ∅ = Ks'[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    exact inducedOn_eF_le_halfCard H₀ (Ks'[i]'hi) (eF (Ks'[i]'hi))
      (hKedges0 _ (hperm.mem_iff.mp (List.getElem_mem hi))) (by dsimp only [eF]; omega)
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) +
            mult * eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    refine le_trans ?_ (hc_pre m' hm')
    refine Nat.add_le_add_left (Finset.sum_le_sum (fun i hi => ?_)) _
    have hilt : i < Ks'.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hm'
    have hle := heF_le_w i hilt
    have hmul_le : (M - r_top) * eF (Ks'.getD i ∅) ≤ (M - r_top) * ((Ks'.getD i ∅).card / 2) :=
      Nat.mul_le_mul_left (M - r_top) hle
    have h1 : (M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅) =
        (∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) +
          ((M - r_top) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅)) := by ring
    have h2 : mult * eF (Ks'.getD i ∅) = (M - r_top) * eF (Ks'.getD i ∅) + eF (Ks'.getD i ∅) := by
      dsimp only [mult]; ring
    linarith only [h1, h2, hmul_le]
  obtain ⟨m₁, hm₁_le, hbank, htail⟩ := greedy_peel_abel_exp_arith hr1
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => mult * eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have hsum_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) = (Ks.map eF).sum := by
    rw [sum_range_getD_eq_map_sum, (hperm.map eF).sum_eq]
  have htau' : M * (tauAB H₀ α₀ β₀ - off) ≤ 2 * ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) := by
    rw [hsum_e]; exact htau_ub
  have hsplit_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) =
      (∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + ∑ i ∈ Finset.Ico m₁ Ks'.length, eF (Ks'.getD i ∅) := by
    have hu : Finset.range Ks'.length = Finset.range m₁ ∪ Finset.Ico m₁ Ks'.length := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range m₁) (Finset.Ico m₁ Ks'.length) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hrem_e : 2 * ∑ i ∈ Finset.Ico m₁ Ks'.length, eF (Ks'.getD i ∅) ≤ (Ks'.length - m₁) * M := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Ico m₁ Ks'.length, 2 * eF (Ks'.getD i ∅)
        ≤ ∑ _i ∈ Finset.Ico m₁ Ks'.length, M := Finset.sum_le_sum (fun i _ => by dsimp only [eF]; omega)
      _ = (Ks'.length - m₁) * M := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
  have htau_bound : tauAB H₀ α₀ β₀ - off ≤
      (∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + (Ks'.length - m₁) := by
    have h2leM : 2 * ∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅) ≤
        M * ∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅) := Nat.mul_le_mul_right _ hM2
    have hM_mul : M * (tauAB H₀ α₀ β₀ - off) ≤
        M * ((∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + (Ks'.length - m₁)) := by
      rw [hsplit_e, mul_add] at htau'
      have hcomm : (Ks'.length - m₁) * M = M * (Ks'.length - m₁) := mul_comm _ _
      rw [mul_add]
      linarith only [htau', hrem_e, h2leM, hcomm]
    exact Nat.le_of_mul_le_mul_left hM_mul (by omega)
  have hqm_le : Ks'.length - m₁ ≤ Nat.log 2 r_top + 1 := by
    rcases htail with rfl | hle
    · simp
    · exact hle
  have htau_full : tauAB H₀ α₀ β₀ ≤
      (∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + (Nat.log 2 r_top + 1 + off) := by omega
  have hmul_tau := Nat.mul_le_mul_left mult htau_full
  rw [Nat.mul_add, Finset.mul_sum] at hmul_tau
  linarith only [hbank, hmul_tau]

/-- Lifted multi-tau degree-peeling bound for arbitrary `1 ≤ r_top ≤ M`, `s ≥ M + 2`
(taking `s = D + 1` gives 0 skips) and `1 ≤ α₀, β₀, α₀ + β₀ = M`. -/
theorem degree_peel_sum_multiTau_skip_allM_exp {N D r_top M s α₀ β₀ L_bound : ℕ}
    (hr1 : 1 ≤ r_top) (hrM : r_top ≤ M) (hM2 : 2 ≤ M) (hs : M + 2 ≤ s)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d' S' k) h) +
      (M - r_top + 1) * tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard +
        (M - r_top + 1) * (Nat.log 2 r_top + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  set slack := (M - r_top + 1) * (Nat.log 2 r_top + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1)
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
        (M - r_top + 1) * tauAB G α₀ β₀ +
        (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard + slack by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg : ∀ v : Fin N, G.degree v ≤ M
    · have hmid0 : ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hzo h hh; have hhM : M + 2 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg v; omega) h1.2))
      have hhi0 : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hhi h hh; have hhs : s + 1 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdeg v; omega)))
      rw [hmid0, hhi0, add_zero, add_zero]
      exact peel_to_M_multi_tau_exp hr1 hrM hM2 hα1 hβ1 hsum0 hdeg hn hm hS₀ hG hIH hL
    · push Not at hdeg
      obtain ⟨v₁, hv₁⟩ := hdeg
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) ⟨v₁, Finset.mem_univ v₁⟩
      set dv := G.degree v
      have hdv_gt : M + 1 ≤ dv := by have := hv_max v₁ (Finset.mem_univ v₁); omega
      have hG_deg : ∀ u : Fin N, G.degree u ≤ dv := fun u => hv_max u (Finset.mem_univ u)
      set G' := deleteVertexEdges G v
      have he_eq : G'.edgeSet.ncard + dv = G.edgeSet.ncard := by
        have h1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v; dsimp only [G', dv]; omega
      have hG'_arr : ArrowsFam G' (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) := by
        have h1 := arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
        have hGe : deleteVertsEdges G {v} = G' := by ext x y; simp [G', deleteVertsEdges, deleteVertexEdges]
        simpa only [Finset.card_singleton, hGe] using h1
      have hS₁ : ∀ x ∈ finsetAdd S₀ (Finset.range 2), x ≤ d₀ + 1 := fun x hx => by
        rcases (mem_finsetAdd_iff ..).mp hx with ⟨a, ha, b, hb, rfl⟩
        have := hS₀ a ha; have := Finset.mem_range.mp hb; omega
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G'.edgeSet.ncard (by omega) G' rfl (d₀ + 1) _ hS₁ hG'_arr hL₁
      have hdrop_low : ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h ≤
          r_top + ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
        calc ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ Finset.Icc 1 r_top, (1 + layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = r_top + ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
      have hdrop_tau0 : (M - r_top + 1) * tauAB G α₀ β₀ ≤
          (M - r_top + 1) * tauAB G' α₀ β₀ + (M - r_top + 1) := by
        have h1 := Nat.mul_le_mul_left (M - r_top + 1) (tauAB_le_deleteVertexEdges_succ G v α₀ β₀)
        rw [Nat.mul_add, mul_one] at h1; exact h1
      have hdrop_mid : ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h) ≤
          (min dv (s - 1) - (M + 1)) + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv then 1 else 0 := fun h hh => by
          by_cases hle : h ≤ dv
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_zeroOffset (fun u => by have := hG_deg u; omega) h1.2)
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (M + 2) (s - 1), (if h ≤ dv then (1 : ℕ) else 0) ≤
            min dv (s - 1) - (M + 1) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (M + 2) (s - 1)).filter (fun h => h ≤ dv) ⊆
              Finset.Icc (M + 2) (min dv (s - 1)) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; omega
        omega
      have hdrop_hi : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) ≤
          (dv - (s - 1)) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (s + 1) D,
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv + 1 then 1 else 0 := fun h hh => by
          by_cases hle : h ≤ dv + 1
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hhi h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_of_deg_lt_add (fun u => by have := hG_deg u; omega))
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (s + 1) D, (if h ≤ dv + 1 then (1 : ℕ) else 0) ≤ dv - (s - 1) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (s + 1) D).filter (fun h => h ≤ dv + 1) ⊆ Finset.Icc (s + 1) (dv + 1) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; omega
        omega
      have htail_le : (min dv (s - 1) - (M + 1)) + (dv - (s - 1)) ≤ dv - (M + 1) := by omega
      omega

/-- Base universal all-`M ≥ 2`, arbitrary `1 ≤ α₀, 1 ≤ β₀, α₀ + β₀ = M` peel bound
with logarithmic slack `Nat.log 2 M + 1 + (if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1)`. -/
theorem peel_to_M_base_allM_exp {N M α₀ β₀ L_bound : ℕ}
    (hM2 : 2 ≤ M) (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum : α₀ + β₀ = M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB H₀ α₀ β₀ ≤
      H₀.edgeSet.ncard + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  simpa only [Nat.sub_self, Nat.zero_add, one_mul] using
    peel_to_M_multi_tau_exp (r_top := M) ((by decide : 1 ≤ 2).trans hM2) le_rfl hM2
      hα1 hβ1 hsum hdeg hn hm hS₀ hH₀ hIH hLlt

/-- Lifted universal all-`M ≥ 2`, arbitrary `(α₀, β₀)` degree-peeling bound with 1 skip at `s ≥ M + 2`
(taking `s = D + 1` gives zero skips) and logarithmic slack `Nat.log 2 M + 1 + (if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1)`. -/
theorem degree_peel_sum_topTau_skip_allM_exp {N D M s α₀ β₀ L_bound : ℕ}
    (hM2 : 2 ≤ M) (hs : M + 2 ≤ s)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  simpa only [Nat.sub_self, Nat.zero_add, one_mul] using
    degree_peel_sum_multiTau_skip_allM_exp (r_top := M) ((by decide : 1 ≤ 2).trans hM2) le_rfl
      hM2 hs hα1 hβ1 hsum0 hn hm hS' hH hIH hLlt αf βf hzo hhi

end
end Erdos561
