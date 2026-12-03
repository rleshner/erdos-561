module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtPeel3

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma edgeFinset_card_eq_ncard_b0 {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

set_option maxHeartbeats 600000 in
/-- **`b*`-free master bound (`1 ≤ countGe w.a' 2`)**:
For any `T₄ ⊆ Finset.Icc 4 ctx.D`, there exists `z : ℕ → ℕ` such that:
1. `∀ h ∈ Finset.Icc 4 ctx.D, ∀ α β, α + β = h - 1 → (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB ctx.H α β ≤ z h`,
2. `w.b'.length + 2 * countGe w.b' 2 + (∑ h ∈ T₄, countGe w.b' h) + (∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h) ≤ ctx.H.edgeSet.ncard + 2 * w.w_star + 1`. -/
lemma fitBdry_t_2y2_sum_y4_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hx2 : 1 ≤ countGe w.a' 2)
    (T₄ : Finset ℕ) (hT₄_sub : T₄ ⊆ Finset.Icc 4 ctx.D) :
    ∃ z : ℕ → ℕ,
      (∀ h ∈ Finset.Icc 4 ctx.D, ∀ α β, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB ctx.H α β ≤ z h) ∧
      w.b'.length + 2 * countGe w.b' 2 +
        (∑ h ∈ T₄, countGe w.b' h) + (∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h) ≤
        ctx.H.edgeSet.ncard + 2 * w.w_star + 1 := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  obtain ⟨S₁₁, Z₄, z, R₀, B₀, _, hRle, hBeq, hRdeg, hBdeg, hE_peel, htau_z, hhit_z⟩ :=
    peel_3tau11_ge4 (by omega : 4 ≤ ctx.D) ctx.H ctx.hdegH
  -- Color `w.Ks₁` and `R₀` Red. Since `Δ(R₀) ≤ 1`, Red has no `K_{1,2}` outside `w.Ks₁`,
  -- hence no copy of `w.a` (as `1 ≤ countGe w.a' 2`).
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v)
    symm := ⟨fun _ _ ⟨hG, h⟩ => ⟨hG.symm, h.elim (fun ⟨K, hK, hu, hv⟩ => Or.inl ⟨K, hK, hv, hu⟩)
      (fun hR => Or.inr hR.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K := by
      intro i hi
      by_contra hnK
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hR0_of : ∀ l : Fin w.a[i], R₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩) hnK
        · exact hR0
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          R₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hR0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hR0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc2
      have := hRdeg (cR ⟨i, 0⟩); omega
    have hcg_le : countGe w.a 2 ≤ w.W₁ := by
      rw [countGe_eq_card_fin]; exact le_trans (Finset.card_le_card hsub) hJK_le
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_cg : ∀ h : ℕ, 1 ≤ h → countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := fun h _ => by
    have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
    have hall := countGe_eq_card_fin w.b h
    have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
        (J_rem.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := by
      intro i hi
      by_cases hm : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ hm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, (Finset.mem_filter.mp hi).2⟩)
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (J_rem.filter (fun i => h ≤ w.b[i])) (J_X ∪ J_K2)
    have hu2 := Finset.card_union_le J_X J_K2
    omega
  -- Every edge of `i ∈ J_rem` not internal to `w.K_star` lies in `ctx.H \ R₀`.
  have hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ ¬ R₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l hnotK
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ ctx.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hHadj : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, fun K hKm hK2 => ?_⟩,
        hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hK2)
      · by_cases hK1 : K ∈ w.Ks₁
        · exact hadj.2 ⟨hadj.1, Or.inl ⟨K, hK1, hK2.1, hK2.2⟩⟩
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    exact ⟨hHadj, fun hR0 => hadj.2 ⟨hadj.1, Or.inr hR0⟩⟩
  -- For each `i ∈ J_rem`, let `V_K i` be its vertices in `w.K_star` and `H_L i` be its leaves
  -- connected by a `ctx.H \ R₀` edge (not internal to `w.K_star`).
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)).filter (· ∈ w.K_star)
  let H_L : (i : Fin w.b.length) → Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l => ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star))
  have hVK_sum : ∑ i ∈ J_rem, (V_K i).card ≤ 2 * w.w_star + 1 := by
    have hdisj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq)).symm
    rw [← Finset.card_biUnion hdisj, ← hKcard]
    exact Finset.card_le_card (fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
      exact (Finset.mem_filter.mp hi).2)
  -- For `i ∈ J_rem`, let `hitsS i` mean star `i` contains a vertex of `S₁₁`.
  let hitsS : Fin w.b.length → Prop := fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ S₁₁
  have hJS_le : (J_rem.filter hitsS).card ≤ S₁₁.card :=
    le_trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)) (stars_touching_le_card cB S₁₁)
  -- Stars `i ∈ J_rem` with `¬ hitsS i` and `1 ≤ (H_L i).card` have `(H_L i).card = 1`
  -- (since all edges in `H_L i` lie in `B₀`, which has max degree `≤ 1`), and yield distinct edges of `B₀`.
  have hnoS_HL_le1 : ∀ i ∈ J_rem, ¬ hitsS i → (H_L i).card ≤ 1 := fun i hi hnoS => by
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    by_contra hne
    have h1 := hedge_H i hi l₁ (Finset.mem_filter.mp hl₁).2
    have h2 := hedge_H i hi l₂ (Finset.mem_filter.mp hl₂).2
    have hB1 : B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l₁.succ⟩) := by
      rw [hBeq]; exact ⟨⟨h1.1, fun h => hnoS ⟨0, h⟩, fun h => hnoS ⟨l₁.succ, h⟩⟩, h1.2⟩
    have hB2 : B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l₂.succ⟩) := by
      rw [hBeq]; exact ⟨⟨h2.1, fun h => hnoS ⟨0, h⟩, fun h => hnoS ⟨l₂.succ, h⟩⟩, h2.2⟩
    have hne_v : cB ⟨i, l₁.succ⟩ ≠ cB ⟨i, l₂.succ⟩ := fun heq =>
      hne (Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))
    have hsub : ({cB ⟨i, l₁.succ⟩, cB ⟨i, l₂.succ⟩} : Finset (Fin ctx.N)) ⊆ B₀.neighborFinset (cB ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (SimpleGraph.mem_neighborFinset ..).mpr hB1
      · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr hB2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne_v, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hBdeg (cB ⟨i, 0⟩); omega
  let J_B0 := J_rem.filter (fun i => ¬ hitsS i ∧ 1 ≤ (H_L i).card)
  have hJB0_le : J_B0.card ≤ B₀.edgeSet.ncard := by
    rw [← edgeFinset_card_eq_ncard_b0 B₀]
    have hex : ∀ i ∈ J_B0, ∃ l ∈ H_L i, B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiR, hnoS, hpos⟩
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      have h1 := hedge_H i hiR l (Finset.mem_filter.mp hl).2
      refine ⟨l, hl, ?_⟩
      rw [hBeq]; exact ⟨⟨h1.1, fun h => hnoS ⟨0, h⟩, fun h => hnoS ⟨l.succ, h⟩⟩, h1.2⟩
    let fe : Fin w.b.length → Sym2 (Fin ctx.N) := fun i =>
      if hi : i ∈ J_B0 then s(cB ⟨i, 0⟩, cB ⟨i, (hex i hi).choose.succ⟩) else s(cB ⟨i, 0⟩, cB ⟨i, 0⟩)
    refine Finset.card_le_card_of_injOn fe (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    · rw [Finset.mem_coe] at hi ⊢
      simp only [fe, dif_pos hi, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (hex i hi).choose_spec.2
    · rw [Finset.mem_coe] at hi₁ hi₂
      simp only [fe, dif_pos hi₁, dif_pos hi₂] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact congrArg Sigma.fst (cB.injective h0)
      · exact congrArg Sigma.fst (cB.injective h0)
  -- For `h ∈ T₄`, the number of `i ∈ J_rem` with `h ≤ (H_L i).card` is `≤ z h` (by `hhit_z`
  -- on the `ctx.H`-sub-star forest of `cB`).
  have hHL_hit_z : ∀ h ∈ Finset.Icc 4 ctx.D, (J_rem.filter (fun i => h ≤ (H_L i).card)).card ≤ z h := by
    intro h hh
    let J_h := J_rem.filter (fun i => h ≤ (H_L i).card)
    have hh4 := (Finset.mem_Icc.mp hh).1
    let L_h : List (Fin w.b.length) := J_h.toList
    let b_sub : List ℕ := L_h.map (fun i => (H_L i).card)
    -- Build a copy of `starForestL b_sub` in `ctx.H` using `cB` restricted to `H_L i`!
    have hidx_eq : ∀ k : Fin b_sub.length, b_sub[k] = (H_L (L_h[k]'(by simpa [b_sub] using k.2))).card := fun k => by
      simp [b_sub]
    let eL : (k : Fin b_sub.length) → Fin b_sub[k] ≃ (H_L (L_h[k]'(by simpa [b_sub] using k.2))) := fun k =>
      (Fin.castOrderIso (hidx_eq k)).toEquiv.trans (Finset.equivFin _).symm
    let f_emb : (Σ k : Fin b_sub.length, Fin (b_sub[k] + 1)) → Fin ctx.N := fun p =>
      let i := L_h[p.1]'(by simpa [b_sub] using p.1.2)
      Fin.cases (cB ⟨i, 0⟩) (fun l => cB ⟨i, (eL p.1 l).1.succ⟩) p.2
    have hf_inj : Function.Injective f_emb := by
      rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ heq
      have hL_nodup : L_h.Nodup := Finset.nodup_toList J_h
      have hi_eq : L_h[k₁]'(by simpa [b_sub] using k₁.2) = L_h[k₂]'(by simpa [b_sub] using k₂.2) := by
        cases r₁ using Fin.cases with
        | zero =>
          cases r₂ using Fin.cases with
          | zero => dsimp only [f_emb, Fin.cases_zero] at heq; exact congrArg Sigma.fst (cB.injective heq)
          | succ l₂ => dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq; exact congrArg Sigma.fst (cB.injective heq)
        | succ l₁ =>
          cases r₂ using Fin.cases with
          | zero => dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq; exact congrArg Sigma.fst (cB.injective heq)
          | succ l₂ => dsimp only [f_emb, Fin.cases_succ] at heq; exact congrArg Sigma.fst (cB.injective heq)
      have hk_eq : k₁ = k₂ := Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hi_eq)
      subst hk_eq
      cases r₁ using Fin.cases with
      | zero =>
        cases r₂ using Fin.cases with
        | zero => rfl
        | succ l₂ =>
          exfalso
          dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq
          have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
          exact Fin.succ_ne_zero _ h1.symm
      | succ l₁ =>
        cases r₂ using Fin.cases with
        | zero =>
          exfalso
          dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq
          have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
          exact Fin.succ_ne_zero _ h1
        | succ l₂ =>
          dsimp only [f_emb, Fin.cases_succ] at heq
          have h1 := Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
          have h2 : eL k₁ l₁ = eL k₁ l₂ := Subtype.ext h1
          have h3 : l₁ = l₂ := (eL k₁).injective h2
          rw [h3]
    let cSub : (starForestL b_sub).Copy ctx.H :=
      { toHom :=
          { toFun := f_emb
            map_rel' := by
              have hstep : ∀ (k : Fin b_sub.length) (r₁ r₂ : Fin (b_sub[k] + 1)),
                  r₁ ≠ r₂ → (r₁.val = 0 ∨ r₂.val = 0) →
                  ctx.H.Adj (f_emb ⟨k, r₁⟩) (f_emb ⟨k, r₂⟩) := by
                intro k r₁ r₂ hne h0
                have hi_mem : L_h[k]'(by simpa [b_sub] using k.2) ∈ J_h :=
                  (Finset.mem_toList).mp (List.getElem_mem _)
                cases r₁ using Fin.cases with
                | zero =>
                  cases r₂ using Fin.cases with
                  | zero => exact absurd rfl hne
                  | succ l₂ =>
                    exact (hedge_H _ (Finset.mem_filter.mp hi_mem).1 _
                      (Finset.mem_filter.mp (eL k l₂).2).2).1
                | succ l₁ =>
                  cases r₂ using Fin.cases with
                  | zero =>
                    exact (hedge_H _ (Finset.mem_filter.mp hi_mem).1 _
                      (Finset.mem_filter.mp (eL k l₁).2).2).1.symm
                  | succ l₂ => simp at h0
              rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ ⟨hne, ⟨hk, h0⟩ | ⟨hk, h0⟩⟩
              · dsimp only at hk h0; subst hk
                exact hstep k₁ r₁ r₂ (fun h => hne (by rw [h])) h0
              · dsimp only at hk h0; subst hk
                exact hstep k₂ r₁ r₂ (fun h => hne (by rw [h])) h0.symm }
        injective' := hf_inj }
    have hhit_sub := hhit_z b_sub ctx.H cSub Finset.univ (fun k _ l => by
      have hi_mem : L_h[k]'(by simpa [b_sub] using k.2) ∈ J_h :=
        (Finset.mem_toList).mp (List.getElem_mem _)
      change ctx.H.Adj (cB ⟨L_h[k]'(by simpa [b_sub] using k.2), 0⟩)
        (cB ⟨L_h[k]'(by simpa [b_sub] using k.2), (eL k l).1.succ⟩)
      exact (hedge_H _ (Finset.mem_filter.mp hi_mem).1 _
        (Finset.mem_filter.mp (eL k l).2).2).1) h hh
    have hfilt_univ : (Finset.univ.filter (fun k : Fin b_sub.length => h ≤ b_sub[k])).card = J_h.card := by
      have hall_ge : Finset.univ.filter (fun k : Fin b_sub.length => h ≤ b_sub[k]) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hidx_eq k]
        have hmem : L_h[k]'(by simpa [b_sub] using k.2) ∈ J_h :=
          (Finset.mem_toList).mp (List.getElem_mem _)
        exact (Finset.mem_filter.mp hmem).2
      rw [hall_ge, Finset.card_univ, Fintype.card_fin]
      simp [b_sub, L_h]
    rw [hfilt_univ] at hhit_sub; exact hhit_sub
  -- Per-star score inequality:
  -- For `i ∈ J_rem`, let `sc i := 1 + (if 2 ≤ w.b[i] then 2 else 0) + (T₄.filter (fun h => h ≤ w.b[i])).card`.
  let sc : Fin w.b.length → ℕ := fun i =>
    1 + (if 2 ≤ w.b[i] then 2 else 0) + (T₄.filter (fun h => h ≤ w.b[i])).card
  have hsc_per : ∀ i ∈ J_rem,
      sc i ≤ (V_K i).card + (if hitsS i then 3 else 0) +
        (if ¬ hitsS i ∧ 1 ≤ (H_L i).card then 1 else 0) +
        (T₄.filter (fun h => h ≤ (H_L i).card)).card := by
    intro i hi
    have hbi_pos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    have hT4_le_b : (T₄.filter (fun h => h ≤ w.b[i])).card ≤ w.b[i] - 3 := by
      have hsub : T₄.filter (fun h => h ≤ w.b[i]) ⊆ Finset.Icc 4 w.b[i] := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hT, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT₄_sub hT)).1, hle⟩
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    have hT4_sub_HL : (T₄.filter (fun h => h ≤ (H_L i).card)).card ≤ (H_L i).card - 3 := by
      have hsub : T₄.filter (fun h => h ≤ (H_L i).card) ⊆ Finset.Icc 4 (H_L i).card := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hT, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT₄_sub hT)).1, hle⟩
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    by_cases hc0K : cB ⟨i, 0⟩ ∈ w.K_star
    · -- `i ∈ J_K`: `w.b[i] + 1 = (V_K i).card + (H_L i).card`!
      have hpart_i : (V_K i).card + (H_L i).card = w.b[i] + 1 := by
        have hVK_eq : (V_K i).card = 1 + (Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).card := by
          have h1 : V_K i = insert (cB ⟨i, 0⟩)
              ((Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).image (fun l => cB ⟨i, l.succ⟩)) := by
            ext x; simp only [V_K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨⟨r, rfl⟩, hxK⟩
              cases r using Fin.cases with
              | zero => exact Or.inl rfl
              | succ l => exact Or.inr ⟨l, hxK, rfl⟩
            · rintro (rfl | ⟨l, hlK, rfl⟩)
              · exact ⟨⟨0, rfl⟩, hc0K⟩
              · exact ⟨⟨l.succ, rfl⟩, hlK⟩
          rw [h1, Finset.card_insert_of_notMem (by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
            intro l _ heq
            exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))]
          have hcard_im : ((Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).image
              (fun l => cB ⟨i, l.succ⟩)).card =
              (Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).card :=
            Finset.card_image_of_injective _ (fun l₁ l₂ heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))
          omega
        have hHL_eq : H_L i = Finset.univ.filter (fun l : Fin w.b[i] => ¬ cB ⟨i, l.succ⟩ ∈ w.K_star) := by
          ext l; simp [H_L, hc0K]
        rw [hVK_eq, hHL_eq]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w.b[i])))
          (fun l => cB ⟨i, l.succ⟩ ∈ w.K_star)
        rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
      have hsc_le : sc i ≤ w.b[i] + 1 := by
        dsimp only [sc]; split_ifs <;> omega
      by_cases hS : hitsS i
      · have hdiff : (T₄.filter (fun h => h ≤ w.b[i])).card ≤
            (T₄.filter (fun h => h ≤ (H_L i).card)).card + (w.b[i] - (H_L i).card) := by
          have hsub : T₄.filter (fun h => h ≤ w.b[i]) ⊆
              (T₄.filter (fun h => h ≤ (H_L i).card)) ∪ Finset.Icc ((H_L i).card + 1) w.b[i] := by
            intro h hh
            rcases Finset.mem_filter.mp hh with ⟨hT, hle⟩
            by_cases h1 : h ≤ (H_L i).card
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
          have hle := Finset.card_le_card hsub
          have hu := Finset.card_union_le (T₄.filter (fun h => h ≤ (H_L i).card))
            (Finset.Icc ((H_L i).card + 1) w.b[i])
          have hcard_Icc : (Finset.Icc ((H_L i).card + 1) w.b[i]).card = w.b[i] - (H_L i).card := by
            rw [Nat.card_Icc]; omega
          omega
        dsimp only [sc]; rw [if_pos hS]; split_ifs <;> omega
      · have hHL1 := hnoS_HL_le1 i hi hS
        rw [if_neg hS]
        by_cases hHL0 : (H_L i).card = 0
        · rw [if_neg (by omega)]; omega
        · rw [if_pos ⟨hS, by omega⟩]; omega
    · -- `i ∈ J_H`: `(H_L i).card = w.b[i]`!
      have hHL_eq : (H_L i).card = w.b[i] := by
        have hall : H_L i = Finset.univ := by ext l; simp [H_L, hc0K]
        rw [hall, Finset.card_univ, Fintype.card_fin]
      by_cases hS : hitsS i
      · dsimp only [sc]; rw [if_pos hS, hHL_eq]; split_ifs <;> omega
      · have hHL1 := hnoS_HL_le1 i hi hS
        have hbi1 : w.b[i] = 1 := by omega
        have hT4_0 : (T₄.filter (fun h => h ≤ w.b[i])).card = 0 := by omega
        dsimp only [sc]; rw [if_neg (by omega : ¬ 2 ≤ w.b[i]), if_neg hS, hHL_eq, if_pos ⟨hS, hbi_pos⟩]; omega
  -- Sum `hsc_per` over `J_rem` and combine with `hE_peel`!
  have hsum_sc : ∑ i ∈ J_rem, sc i ≤
      (2 * w.w_star + 1) + 3 * S₁₁.card + B₀.edgeSet.ncard + ∑ h ∈ T₄, z h := by
    have h1 := Finset.sum_le_sum hsc_per
    simp only [Finset.sum_add_distrib] at h1
    have hS_sum : ∑ i ∈ J_rem, (if hitsS i then 3 else 0) = 3 * (J_rem.filter hitsS).card := by
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    have hB_sum : ∑ i ∈ J_rem, (if ¬ hitsS i ∧ 1 ≤ (H_L i).card then 1 else 0) = J_B0.card := by
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    have hT_sum : ∑ i ∈ J_rem, (T₄.filter (fun h => h ≤ (H_L i).card)).card =
        ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ (H_L i).card)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hT_le : ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ (H_L i).card)).card ≤ ∑ h ∈ T₄, z h :=
      Finset.sum_le_sum (fun h hh => hHL_hit_z h (hT₄_sub hh))
    omega
  have hsum_sc_lo : w.b'.length + 2 * countGe w.b' 2 + ∑ h ∈ T₄, countGe w.b' h ≤ ∑ i ∈ J_rem, sc i := by
    have h1 : ∑ i ∈ J_rem, sc i = J_rem.card + 2 * (J_rem.filter (fun i => 2 ≤ w.b[i])).card +
        ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ w.b[i])).card := by
      dsimp only [sc]
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      · congr 1
        rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
      · simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hlen : w.b'.length ≤ J_rem.card := by
      have := hJrem_cg 1 le_rfl
      rw [countGe_one_eq_length w.hb'] at this
      exact le_trans this (Finset.card_le_card (Finset.filter_subset ..))
    have hy2 : countGe w.b' 2 ≤ (J_rem.filter (fun i => 2 ≤ w.b[i])).card := hJrem_cg 2 (by decide)
    have hT4_lo : ∑ h ∈ T₄, countGe w.b' h ≤ ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ w.b[i])).card :=
      Finset.sum_le_sum (fun h hh => hJrem_cg h (by have := (Finset.mem_Icc.mp (hT₄_sub hh)).1; omega))
    omega
  have hz_split : (∑ h ∈ T₄, z h) + (∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h) = ∑ h ∈ Finset.Icc 4 ctx.D, z h := by
    have := Finset.sum_sdiff (f := z) hT₄_sub; omega
  exact ⟨z, htau_z, by omega⟩

end Erdos561
