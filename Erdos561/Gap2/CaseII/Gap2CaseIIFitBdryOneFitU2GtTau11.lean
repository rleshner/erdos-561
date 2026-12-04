module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdrySymm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Every bipartite graph with maximum degree `≤ 2` has a `(1, 1)`-edge coloring. -/
lemma hasABColoring_11_of_bipartite_deg2 {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2)
    (A : Finset (Fin N)) (hbip : ∀ x y, H.Adj x y → (x ∈ A ↔ y ∉ A)) :
    HasABColoring H 1 1 := by
  obtain ⟨o, balance⟩ := exists_balanced_orientation H
  let R : SimpleGraph (Fin N) := {
    Adj := fun v w => (v ∈ A ∧ o.dir v w = true) ∨ (w ∈ A ∧ o.dir w v = true)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun v h => by simp [o.loopless] at h⟩
  }
  have sub : R ≤ H := fun v w h => (o.covers v w).2 (h.imp And.right And.right)
  have out (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (v : Fin N) (h : ∀ w, F.Adj v w → o.dir v w = true) :
      F.degree v ≤ 1 := by
    have le : F.degree v ≤ o.outDeg v := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w ((mem_neighborFinset ..).mp hw)⟩
    have := balance v; have := o.outDeg_add_inDeg v; have := hdeg v; omega
  have inc (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (v : Fin N) (h : ∀ w, F.Adj v w → o.dir w v = true) :
      F.degree v ≤ 1 := by
    have le : F.degree v ≤ o.inDeg v := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w ((mem_neighborFinset ..).mp hw)⟩
    have := balance v; have := o.outDeg_add_inDeg v; have := hdeg v; omega
  refine ⟨R, sub, fun v => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ A
    · apply out R v
      intro w h
      have hw := (hbip v w (sub h)).mp hv
      exact (h.resolve_right fun h' => hw h'.1).2
    · exact inc R v fun w h => (h.resolve_left fun h' => hv h'.1).2
  · by_cases hv : v ∈ A
    · exact inc (H \ R) v fun w h => ((o.covers v w).mp h.1).resolve_left fun d => h.2 (Or.inl ⟨hv, d⟩)
    · apply out (H \ R) v
      intro w h
      have hw : w ∈ A := by_contra fun hn => hv ((hbip v w h.1).mpr hn)
      exact ((o.covers v w).mp h.1).resolve_right fun d => h.2 (Or.inr ⟨hw, d⟩)

/-! ### 2. Peeling `Δ ≤ 2` into an Independent Set `Z₂` + `tauAB H 1 1 ≤ e(H₀)` -/

/-- Peeling degree-`2` vertices from a `Δ ≤ 2` graph yields an independent set `Z₂` with
`2 * Z₂.card + e(H₀) = e(H)` and `tauAB H 1 1 ≤ e(H₀)`. -/
lemma peel_deg2_indep_tau11 {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg2 : ∀ v : Fin N, H.degree v ≤ 2) :
    ∃ Z₂ : Finset (Fin N),
      (∀ v, (deleteVertsEdges H Z₂).degree v ≤ 1) ∧
      (∀ u ∈ Z₂, H.degree u = 2) ∧
      (∀ u ∈ Z₂, ∀ v ∈ Z₂, ¬ H.Adj u v) ∧
      (deleteVertsEdges H Z₂).edgeSet.ncard + 2 * Z₂.card = H.edgeSet.ncard ∧
      tauAB H 1 1 ≤ (deleteVertsEdges H Z₂).edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m →
      (∀ v, G.degree v ≤ 2) →
      ∃ Z₂ : Finset (Fin N),
        (∀ v, (deleteVertsEdges G Z₂).degree v ≤ 1) ∧
        (∀ u ∈ Z₂, G.degree u = 2) ∧
        (∀ u ∈ Z₂, ∀ v ∈ Z₂, ¬ G.Adj u v) ∧
        (deleteVertsEdges G Z₂).edgeSet.ncard + 2 * Z₂.card = G.edgeSet.ncard by
    obtain ⟨Z₂, hdeg1, hZ2_deg, hindep, heq⟩ := hmain H.edgeSet.ncard H rfl hdeg2
    refine ⟨Z₂, hdeg1, hZ2_deg, hindep, heq, ?_⟩
    set H₀ := deleteVertsEdges H Z₂
    have hex_mem : ∀ e : Sym2 (Fin N), ∃ x : Fin N, x ∈ e := fun e => by
      induction e using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    let pick : Sym2 (Fin N) → Fin N := fun e => (hex_mem e).choose
    let S₀ : Finset (Fin N) := H₀.edgeFinset.image pick
    have hS₀_card : S₀.card ≤ H₀.edgeSet.ncard := by
      rw [← edgeFinset_card_eq_ncard_fbm]; exact Finset.card_image_le
    have hS₀_cov : ∀ a b, H₀.Adj a b → a ∈ S₀ ∨ b ∈ S₀ := fun a b hab => by
      have hmem : s(a, b) ∈ H₀.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      have hp_mem : pick s(a, b) ∈ S₀ := Finset.mem_image_of_mem pick hmem
      have hp_in : pick s(a, b) ∈ s(a, b) := (hex_mem s(a, b)).choose_spec
      rcases Sym2.mem_iff.mp hp_in with h1 | h2
      · left; exact h1 ▸ hp_mem
      · right; exact h2 ▸ hp_mem
    let H' := deleteVertsEdges H S₀
    have hH'_deg : ∀ v, H'.degree v ≤ 2 := fun v =>
      le_trans (deleteVertsEdges_degree_le H S₀ v) (hdeg2 v)
    have hH'_bip : ∀ x y, H'.Adj x y → (x ∈ Z₂ ↔ y ∉ Z₂) := fun x y ⟨hH, hxS, hyS⟩ => by
      constructor
      · intro hxZ hyZ; exact hindep x hxZ y hyZ hH
      · intro hyZ; by_contra hxZ
        have h0 : H₀.Adj x y := ⟨hH, hxZ, hyZ⟩
        rcases hS₀_cov x y h0 with h1 | h2
        · exact hxS h1
        · exact hyS h2
    have hcol : HasABColoring H' 1 1 := hasABColoring_11_of_bipartite_deg2 H' hH'_deg Z₂ hH'_bip
    exact le_trans (tauAB_le_of_coloring hcol) hS₀_card
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm hGdeg
    by_cases hall1 : ∀ v, G.degree v ≤ 1
    · refine ⟨∅, ?_, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      · intro v; exact le_trans (deleteVertsEdges_degree_le G ∅ v) (hall1 v)
      · simp [deleteVertsEdges_empty]
    · push Not at hall1
      obtain ⟨v₀, hv₀_gt⟩ := hall1
      have hv₀_deg : G.degree v₀ = 2 := by have := hGdeg v₀; omega
      let G₁ := deleteVertexEdges G v₀
      have he_eq : G.edgeSet.ncard = G.degree v₀ + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
      have hG₁_deg : ∀ v, G₁.degree v ≤ 2 := fun v =>
        le_trans (SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)) (hGdeg v)
      obtain ⟨Z', hZ'deg, hZ'_deg2, hZ'_indep, hZ'_eq⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ rfl hG₁_deg
      have hv₀_notZ' : v₀ ∉ Z' := fun hmem => by
        have h2 := hZ'_deg2 v₀ hmem
        have h0 : G₁.degree v₀ = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; exact h.2.1 rfl
        omega
      have hno_adj_v₀ : ∀ u ∈ Z', ¬ G.Adj v₀ u := fun u hu hadj => by
        have h2 := hZ'_deg2 u hu
        have hsub : G₁.neighborFinset u ⊆ (G.neighborFinset u).erase v₀ := by
          intro w hw
          have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
          exact Finset.mem_erase.mpr ⟨h1.2.2, (SimpleGraph.mem_neighborFinset ..).mpr h1.1⟩
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hadj.symm),
          SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hGdeg u; omega
      have hdel_eq : deleteVertsEdges G (insert v₀ Z') = deleteVertsEdges G₁ Z' := by
        ext a b; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, G₁]; tauto
      refine ⟨insert v₀ Z', ?_, ?_, ?_, ?_⟩
      · intro v; rw [hdel_eq]; exact hZ'deg v
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv₀_deg
        · have h2 := hZ'_deg2 u hu'
          have hle : G₁.degree u ≤ G.degree u := SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)
          have hG2 := hGdeg u; omega
      · intro u hu w hw hadj
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact G.loopless.irrefl w hadj
          · exact hno_adj_v₀ w hw' hadj
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hno_adj_v₀ u hu' hadj.symm
          · exact hZ'_indep u hu' w hw' ⟨hadj, fun h => hv₀_notZ' (h ▸ hu'), fun h => hv₀_notZ' (h ▸ hw')⟩
      · rw [hdel_eq, Finset.card_insert_of_notMem hv₀_notZ']; omega

/-! ### 3. `S₁₁`-Red Obstruction (`fitBdry_tau11_S11_red`) -/

/-- Coloring a minimum `(1, 1)`-hitting set `S₁₁` of `ctx.H` and `t₀ = x₂ - 1 - |S₁₁|` vertices
of `w.K_star` (with largest external degrees) Red yields:
either `countGe w.a' 2 ≤ tauAB ctx.H 1 1`, or
`3 * countGe w.b' 2 + 2 * countGe w.a' 2 ≤ 2 * w.w_star + w.b_star + 3 + 2 * tauAB ctx.H 1 1`. -/
lemma fitBdry_tau11_S11_red {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hx2 : 1 ≤ countGe w.a' 2) (hx2_le : countGe w.a' 2 ≤ w.K_star.card) :
    countGe w.a' 2 ≤ tauAB ctx.H 1 1 ∨
    3 * countGe w.b' 2 ≤
      (2 * w.w_star + 1 - (countGe w.a' 2 - 1 - tauAB ctx.H 1 1)) +
      (w.b_star - (countGe w.a' 2 - 1 - tauAB ctx.H 1 1)) := by
  by_cases hge : countGe w.a' 2 ≤ tauAB ctx.H 1 1
  · exact Or.inl hge
  right
  have hlt : tauAB ctx.H 1 1 < countGe w.a' 2 := by omega
  have hKcard := w.hK_card
  obtain ⟨S₁₁, hS11_col, hS11_card⟩ := exists_min_tauAB ctx.H 1 1
  obtain ⟨R₀, hR0_le, hR0_deg, hB0_deg⟩ := hS11_col
  set H₁ := deleteVertsEdges ctx.H S₁₁
  set B₀ := H₁ \ R₀
  set t₀ := countGe w.a' 2 - 1 - S₁₁.card
  have ht0_le : t₀ ≤ w.K_star.card := by dsimp only [t₀]; omega
  -- Choose `T₀ ⊆ w.K_star` of size `t₀` maximizing `∑ u ∈ T₀, (delIntEdgesList ctx.G ctx.Ks).degree u`:
  set d_ext : Fin ctx.N → ℕ := fun u => (delIntEdgesList ctx.G ctx.Ks).degree u
  have hne_pow : (w.K_star.powersetCard t₀).Nonempty := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht0_le
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
  obtain ⟨T₀, hT0_mem, hT0_max⟩ := Finset.exists_max_image (w.K_star.powersetCard t₀)
    (fun T => ∑ u ∈ T, d_ext u) hne_pow
  rcases Finset.mem_powersetCard.mp hT0_mem with ⟨hT0_sub, hT0_card⟩
  have hrem_deg : ∑ u ∈ w.K_star \ T₀, d_ext u ≤ w.b_star - t₀ := by
    have hsplit : (∑ u ∈ T₀, d_ext u) + (∑ u ∈ w.K_star \ T₀, d_ext u) = ∑ u ∈ w.K_star, d_ext u := by
      rw [add_comm]; exact Finset.sum_sdiff hT0_sub
    have htot : ∑ u ∈ w.K_star, d_ext u ≤ w.b_star := w.hbstar_deg
    by_cases hall1 : ∀ u ∈ T₀, 1 ≤ d_ext u
    · have hsum_ge : t₀ ≤ ∑ u ∈ T₀, d_ext u := by
        calc t₀ = ∑ _u ∈ T₀, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hT0_card]
          _ ≤ ∑ u ∈ T₀, d_ext u := Finset.sum_le_sum hall1
      omega
    · push Not at hall1
      obtain ⟨u₀, hu₀T, hu₀0⟩ := hall1
      have hrem0 : ∀ v ∈ w.K_star \ T₀, d_ext v = 0 := fun v hv => by
        by_contra hne
        rcases Finset.mem_sdiff.mp hv with ⟨hvK, hvnotT⟩
        let T' := insert v (T₀.erase u₀)
        have hT'_sub : T' ⊆ w.K_star := Finset.insert_subset hvK
          (Finset.Subset.trans (Finset.erase_subset ..) hT0_sub)
        have hvnot_er : v ∉ T₀.erase u₀ := fun h => hvnotT (Finset.mem_of_mem_erase h)
        have hT'_card : T'.card = t₀ := by
          have hT0_pos : 1 ≤ T₀.card := Finset.card_pos.mpr ⟨u₀, hu₀T⟩
          rw [Finset.card_insert_of_notMem hvnot_er, Finset.card_erase_of_mem hu₀T, hT0_card]; omega
        have hmax := hT0_max T' (Finset.mem_powersetCard.mpr ⟨hT'_sub, hT'_card⟩)
        have hs1 : ∑ u ∈ T', d_ext u = d_ext v + ∑ u ∈ T₀.erase u₀, d_ext u :=
          Finset.sum_insert hvnot_er
        have hs2 : d_ext u₀ + ∑ u ∈ T₀.erase u₀, d_ext u = ∑ u ∈ T₀, d_ext u :=
          Finset.add_sum_erase T₀ d_ext hu₀T
        omega
      rw [Finset.sum_eq_zero hrem0]; exact Nat.zero_le _
  -- Color Red: `w.Ks₁`, `R₀`, edges of `ctx.H` incident to `S₁₁`, and edges of `w.K_star` incident to `T₀`.
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v ∨
       (ctx.H.Adj u v ∧ (u ∈ S₁₁ ∨ v ∈ S₁₁)) ∨
       (u ∈ w.K_star ∧ v ∈ w.K_star ∧ (u ∈ T₀ ∨ v ∈ T₀)))
    symm := ⟨fun _ _ ⟨hG, h⟩ => ⟨hG.symm, by
      rcases h with ⟨K, hK, hu, hv⟩ | hR | ⟨hH, hS⟩ | ⟨hu, hv, hT⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hR.symm)
      · exact Or.inr (Or.inr (Or.inl ⟨hH.symm, hS.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, hT.symm⟩))⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_ST := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S₁₁ ∪ T₀)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hJST_le : J_ST.card ≤ S₁₁.card + t₀ :=
      le_trans (stars_touching_le_card cR (S₁₁ ∪ T₀)) (by
        have := Finset.card_union_le S₁₁ T₀; omega)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K ∪ J_ST := by
      intro i hi
      by_contra hn
      have hnK : i ∉ J_K := fun h => hn (Finset.mem_union_left _ h)
      have hnST : i ∉ J_ST := fun h => hn (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hR0_of : ∀ l : Fin w.a[i], R₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hR0 | ⟨_, hS⟩ | ⟨_, _, hT⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩) hnK
        · exact hR0
        · rcases hS with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ h0⟩) hnST
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hl⟩) hnST
        · rcases hT with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ h0⟩) hnST
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hl⟩) hnST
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
      have := hR0_deg (cR ⟨i, 0⟩); omega
    have hcg_le : countGe w.a 2 ≤ w.W₁ + S₁₁.card + t₀ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (by omega))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    dsimp only [t₀] at hcg_le; omega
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
  set J₂ := J_rem.filter (fun i => 2 ≤ w.b[i])
  have hy2_le : countGe w.b' 2 ≤ J₂.card := by
    have hdrop : countGe w.b' 2 = countGe w.b 2 - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) 2
    have hsub : Finset.univ.filter (fun i : Fin w.b.length => 2 ≤ w.b[i]) ⊆ J₂ ∪ (J_X ∪ J_K2) := by
      intro i hi; by_cases h : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩,
          (Finset.mem_filter.mp hi).2⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hcu := Finset.card_union_le J_X J_K2
    rw [← countGe_eq_card_fin] at hc; omega
  -- Every Blue edge of `i ∈ J₂` is either inside `w.K_star \ T₀` or in `B₀`.
  have hB_edge : ∀ i ∈ J₂, ∀ l : Fin w.b[i],
      (cB ⟨i, 0⟩ ∈ w.K_star \ T₀ ∧ cB ⟨i, l.succ⟩ ∈ w.K_star \ T₀) ∨
      B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hi_rem : i ∈ J_rem := (Finset.mem_filter.mp hi).1
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ h)
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.1
    have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.2
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
    by_cases hKint : ∃ K ∈ ctx.Ks, cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K
    · obtain ⟨K, hKm, h0K, hlK⟩ := hKint
      by_cases hKe : K = w.K_star
      · subst hKe
        left
        refine ⟨Finset.mem_sdiff.mpr ⟨h0K, fun hT => hnotR ⟨hG, Or.inr (Or.inr (Or.inr ⟨h0K, hlK, Or.inl hT⟩))⟩⟩,
                Finset.mem_sdiff.mpr ⟨hlK, fun hT => hnotR ⟨hG, Or.inr (Or.inr (Or.inr ⟨h0K, hlK, Or.inr hT⟩))⟩⟩⟩
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact absurd ⟨hG, Or.inl ⟨K, h1, h0K, hlK⟩⟩ hnotR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩) hnK2
    · right
      have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, fun K hKm h => hKint ⟨K, hKm, h⟩⟩, h0X, hlX⟩
      have h0S : cB ⟨i, 0⟩ ∉ S₁₁ := fun h => hnotR ⟨hG, Or.inr (Or.inr (Or.inl ⟨hH, Or.inl h⟩))⟩
      have hlS : cB ⟨i, l.succ⟩ ∉ S₁₁ := fun h => hnotR ⟨hG, Or.inr (Or.inr (Or.inl ⟨hH, Or.inr h⟩))⟩
      have hnotR0 : ¬ R₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun h => hnotR ⟨hG, Or.inr (Or.inl h)⟩
      exact ⟨⟨hH, h0S, hlS⟩, hnotR0⟩
  -- For each `i ∈ J₂`, define its `3`-element vertex set `V_i := {cB ⟨i, 0⟩, cB ⟨i, 1⟩, cB ⟨i, 2⟩}`
  -- and show `3 ≤ (V_i ∩ (K* \ T₀)).card + ∑ u ∈ V_i ∩ (K* \ T₀), d_ext u`.
  set K_rem := w.K_star \ T₀
  let V_of : ∀ i ∈ J₂, Finset (Fin ctx.N) := fun i hi =>
    let hge2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
    {cB ⟨i, 0⟩, cB ⟨i, ⟨1, by omega⟩⟩, cB ⟨i, ⟨2, by omega⟩⟩}
  have hper_i : ∀ i (hi : i ∈ J₂),
      3 ≤ (V_of i hi ∩ K_rem).card + ∑ u ∈ V_of i hi ∩ K_rem, d_ext u := by
    intro i hi
    have hge2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
    let l0 : Fin w.b[i] := ⟨0, by omega⟩
    let l1 : Fin w.b[i] := ⟨1, by omega⟩
    let v0 := cB ⟨i, 0⟩
    let v1 := cB ⟨i, l0.succ⟩
    let v2 := cB ⟨i, l1.succ⟩
    have hV_eq : V_of i hi = {v0, v1, v2} := rfl
    have hne01 : v0 ≠ v1 := fun h => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact absurd (Fin.ext_iff.mp h1) (by simp [l0])
    have hne02 : v0 ≠ v2 := fun h => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact absurd (Fin.ext_iff.mp h1) (by simp [l1])
    have hne12 : v1 ≠ v2 := fun h => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
    have he0 := hB_edge i hi l0
    have he1 := hB_edge i hi l1
    rcases he0 with ⟨h0K, h1K⟩ | hB0
    · rcases he1 with ⟨_, h2K⟩ | hB1
      · have hsub : ({v0, v1, v2} : Finset (Fin ctx.N)) ⊆ V_of i hi ∩ K_rem := by
          intro x hx; rw [hV_eq]; refine Finset.mem_inter.mpr ⟨hx, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12] at hc
        omega
      · have hsub : ({v0, v1} : Finset (Fin ctx.N)) ⊆ V_of i hi ∩ K_rem := by
          intro x hx; rw [hV_eq]; refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne01] at hc
        have hd0 : 1 ≤ d_ext v0 := by
          have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj v0 v2 := (deleteVertsEdges_le _ _) hB1.1.1
          dsimp only [d_ext]; rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v2, (SimpleGraph.mem_neighborFinset ..).mpr hdel⟩
        have hv0_in : v0 ∈ V_of i hi ∩ K_rem := hsub (Finset.mem_insert_self ..)
        have hsum_ge : d_ext v0 ≤ ∑ u ∈ V_of i hi ∩ K_rem, d_ext u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0_in
        omega
    · rcases he1 with ⟨h0K, h2K⟩ | hB1
      · have hsub : ({v0, v2} : Finset (Fin ctx.N)) ⊆ V_of i hi ∩ K_rem := by
          intro x hx; rw [hV_eq]; refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne02] at hc
        have hd0 : 1 ≤ d_ext v0 := by
          have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj v0 v1 := (deleteVertsEdges_le _ _) hB0.1.1
          dsimp only [d_ext]; rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v1, (SimpleGraph.mem_neighborFinset ..).mpr hdel⟩
        have hv0_in : v0 ∈ V_of i hi ∩ K_rem := hsub (Finset.mem_insert_self ..)
        have hsum_ge : d_ext v0 ≤ ∑ u ∈ V_of i hi ∩ K_rem, d_ext u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0_in
        omega
      · exfalso
        have hsub : ({v1, v2} : Finset (Fin ctx.N)) ⊆ B₀.neighborFinset v0 := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact (SimpleGraph.mem_neighborFinset ..).mpr hB0
          · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr hB1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hB0_deg v0; omega
  -- Sum over `i ∈ J₂` using pairwise disjointness of `V_of i`:
  let S_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    if hi : i ∈ J₂ then V_of i hi ∩ K_rem else ∅
  have hdisj : Set.PairwiseDisjoint (J₂ : Set (Fin w.b.length)) S_i := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have hi' : i ∈ J₂ := hi
    have hj' : j ∈ J₂ := hj
    have hxi1 : x ∈ V_of i hi' := (Finset.mem_inter.mp (by simpa [S_i, hi'] using hxi)).1
    have hxj1 : x ∈ V_of j hj' := (Finset.mem_inter.mp (by simpa [S_i, hj'] using hxj)).1
    simp only [V_of, Finset.mem_insert, Finset.mem_singleton] at hxi1 hxj1
    rcases hxi1 with rfl | rfl | rfl <;> rcases hxj1 with h | h | h <;>
      exact hne (Sigma.ext_iff.mp (cB.injective h)).1
  have hbi_sub : J₂.biUnion S_i ⊆ K_rem := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    simp only [S_i, dif_pos hi, Finset.mem_inter] at hxi; exact hxi.2
  have hcard_sum : ∑ i ∈ J₂, (S_i i).card ≤ K_rem.card := by
    rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hbi_sub
  have hdeg_sum : ∑ i ∈ J₂, ∑ u ∈ S_i i, d_ext u ≤ ∑ u ∈ K_rem, d_ext u := by
    rw [← Finset.sum_biUnion hdisj]; exact Finset.sum_le_sum_of_subset hbi_sub
  have h3J2 : 3 * J₂.card ≤ K_rem.card + ∑ u ∈ K_rem, d_ext u := by
    calc 3 * J₂.card = ∑ _i ∈ J₂, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J₂, ((S_i i).card + ∑ u ∈ S_i i, d_ext u) :=
          Finset.sum_le_sum (fun i hi => by simp only [S_i, dif_pos hi]; exact hper_i i hi)
      _ = (∑ i ∈ J₂, (S_i i).card) + ∑ i ∈ J₂, ∑ u ∈ S_i i, d_ext u := Finset.sum_add_distrib
      _ ≤ K_rem.card + ∑ u ∈ K_rem, d_ext u := Nat.add_le_add hcard_sum hdeg_sum
  have hKrem_card : K_rem.card = 2 * w.w_star + 1 - t₀ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hT0_sub
    change K_rem.card + T₀.card = w.K_star.card at h1
    rw [hT0_card, hKcard] at h1; omega
  rw [← hS11_card]
  dsimp only [t₀] at hKrem_card hrem_deg
  omega

/-! ### 4. Triangle-Aware `2 * tauAB H 1 1 ≤ Z.card + z 3 + E_tri.card` Peel Bound -/

/-- Any `Δ ≤ 2` graph in which every vertex of positive degree can reach a degree-`1` vertex
is acyclic, hence has a `(1, 1)`-edge coloring. -/
private lemma hasABColoring_11_of_deg2_reach_deg1 {N : ℕ} (G : SimpleGraph (Fin N))
    (hdeg2 : ∀ v, G.degree v ≤ 2)
    (hreach1 : ∀ v, 1 ≤ G.degree v → ∃ u, G.Reachable v u ∧ G.degree u = 1) :
    HasABColoring G 1 1 := by
  have acyclic : G.IsAcyclic := by
    intro v p hp
    have full {x} (hx : x ∈ p.support) : p.toSubgraph.neighborSet x = G.neighborSet x := by
      apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two hx, Set.ncard_eq_toFinset_card']
      exact hdeg2 x
    have deg {x} (hx : x ∈ p.support) : G.degree x = 2 := by
      have card := hp.ncard_neighborSet_toSubgraph_eq_two hx
      rw [full hx, Set.ncard_eq_toFinset_card'] at card
      exact card
    have hv := p.start_mem_support
    obtain ⟨u, reaches, one⟩ := hreach1 v (by rw [deg hv]; decide)
    have hu : u ∈ p.support := by
      have chain := (G.reachable_iff_reflTransGen v u).mp reaches
      clear reaches one
      induction chain with
      | refl => exact hv
      | tail _ edge mem =>
        have adj : p.toSubgraph.Adj _ _ := (full mem).symm ▸ (show _ ∈ G.neighborSet _ from edge)
        exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert adj.symm)
    exact (by omega : G.degree u ≠ 2) (deg hu)
  let color := acyclic.coloringTwo
  apply hasABColoring_11_of_bipartite_deg2 G hdeg2 (Finset.univ.filter (fun v => color v = 0))
  intro v w edge
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := color.valid edge
  omega

/-- For any `Δ ≤ 2` graph `H` and independent set `Z₂` with `Δ(H \ Z₂) ≤ 1`,
`2 * tauAB H 1 1 ≤ Z₂.card + E_tri.card`, where `E_tri` consists of edges `e ∈ (H \ Z₂).edgeFinset`
whose endpoints share a common neighbor in `Z₂`. -/
lemma deg2_two_tau11_le_Z2_add_Etri {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg2 : ∀ v : Fin N, H.degree v ≤ 2)
    (Z₂ : Finset (Fin N))
    (hH₀_deg : ∀ v : Fin N, (deleteVertsEdges H Z₂).degree v ≤ 1)
    (hindep : ∀ u ∈ Z₂, ∀ v ∈ Z₂, ¬ H.Adj u v) :
    let E_tri := (deleteVertsEdges H Z₂).edgeFinset.filter (fun e => ∃ v ∈ Z₂, ∀ u ∈ e, H.Adj v u)
    2 * tauAB H 1 1 ≤ Z₂.card + E_tri.card := by
  suffices hmain : ∀ k : ℕ, ∀ (G : SimpleGraph (Fin N)) (Z : Finset (Fin N)),
      Z.card = k → (∀ v, G.degree v ≤ 2) → (∀ v, (deleteVertsEdges G Z).degree v ≤ 1) →
      (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) →
      2 * tauAB G 1 1 ≤ Z.card +
        ((deleteVertsEdges G Z).edgeFinset.filter (fun e => ∃ v ∈ Z, ∀ u ∈ e, G.Adj v u)).card by
    exact hmain Z₂.card H Z₂ rfl hdeg2 hH₀_deg hindep
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G Z hZk hGdeg hG0deg hZindep
    set E_tri := (deleteVertsEdges G Z).edgeFinset.filter (fun e => ∃ v ∈ Z, ∀ u ∈ e, G.Adj v u)
    by_cases hcol : HasABColoring G 1 1
    · rw [tauAB_eq_zero_of_hasABColoring hcol]; exact Nat.zero_le _
    -- By contrapositive of `hasABColoring_11_of_deg2_reach_deg1`, there is a 2-regular connected component `C`!
    have hex : ∃ v, 1 ≤ G.degree v ∧ ∀ u, G.Reachable v u → G.degree u ≠ 1 := by
      by_contra hall; push Not at hall
      exact hcol (hasABColoring_11_of_deg2_reach_deg1 G hGdeg hall)
    obtain ⟨v₀, hv₀_pos, hv₀_no1⟩ := hex
    let C : Finset (Fin N) := Finset.univ.filter (fun u => G.Reachable v₀ u)
    have hC_deg2 : ∀ u ∈ C, G.degree u = 2 := fun u hu => by
      have hru : G.Reachable v₀ u := (Finset.mem_filter.mp hu).2
      have hne1 := hv₀_no1 u hru
      have hle2 := hGdeg u
      have hpos : 1 ≤ G.degree u := by
        by_cases heq : v₀ = u
        · subst heq; exact hv₀_pos
        · obtain ⟨p, _⟩ := hru.exists_isPath
          cases p with
          | nil => exact absurd rfl heq
          | @cons a b _ hab p' =>
            have hlast := SimpleGraph.Walk.adj_penultimate (SimpleGraph.Walk.not_nil_cons (h := hab) (p := p'))
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset ..).mpr hlast.symm⟩
      omega
    have hCZ_ne : (C ∩ Z).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : G.neighborFinset v₀ ⊆ (deleteVertsEdges G Z).neighborFinset v₀ := by
        intro w hw
        have hadj : G.Adj v₀ w := (SimpleGraph.mem_neighborFinset ..).mp hw
        have hv0_notZ : v₀ ∉ Z := fun hZ => Finset.notMem_empty v₀
          (hempty ▸ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩, hZ⟩)
        have hw_notZ : w ∉ Z := fun hZ => Finset.notMem_empty w
          (hempty ▸ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable⟩, hZ⟩)
        exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hadj, hv0_notZ, hw_notZ⟩
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have h2 := hC_deg2 v₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩)
      have h1 := hG0deg v₀; omega
    obtain ⟨z₀, hz₀_mem⟩ := hCZ_ne
    have hz₀C : z₀ ∈ C := (Finset.mem_inter.mp hz₀_mem).1
    have hz₀Z : z₀ ∈ Z := (Finset.mem_inter.mp hz₀_mem).2
    let G' := deleteVertsEdges G C
    let Z' := Z \ C
    have hG'_le : G' ≤ G := deleteVertsEdges_le G C
    have hG'_deg : ∀ u, G'.degree u ≤ 2 := fun u => le_trans (SimpleGraph.degree_le_of_le hG'_le) (hGdeg u)
    have hG'_0deg : ∀ u, (deleteVertsEdges G' Z').degree u ≤ 1 := fun u => by
      have hle : deleteVertsEdges G' Z' ≤ deleteVertsEdges G Z := fun a b ⟨⟨hG, haC, hbC⟩, haZ', hbZ'⟩ =>
        ⟨hG, fun haZ => haZ' (Finset.mem_sdiff.mpr ⟨haZ, haC⟩),
             fun hbZ => hbZ' (Finset.mem_sdiff.mpr ⟨hbZ, hbC⟩)⟩
      exact le_trans (SimpleGraph.degree_le_of_le hle) (hG0deg u)
    have hZ'_indep : ∀ u ∈ Z', ∀ w ∈ Z', ¬ G'.Adj u w := fun u hu w hw hadj =>
      hZindep u (Finset.mem_sdiff.mp hu).1 w (Finset.mem_sdiff.mp hw).1 hadj.1
    -- Key step: `tauAB G 1 1 ≤ tauAB G' 1 1 + 1`!
    have htau_step : tauAB G 1 1 ≤ tauAB G' 1 1 + 1 := by
      obtain ⟨U', hU'col, hU'card⟩ := exists_min_tauAB G' 1 1
      obtain ⟨R', hR'le, hR'deg, hB'deg⟩ := hU'col
      -- On `C`, `H_C := deleteVertexEdges (inducedOn G C) z₀` has `∀ x, 1 ≤ H_C.degree x → ∃ y, H_C.Reachable x y ∧ H_C.degree y = 1`!
      let H_C : SimpleGraph (Fin N) := {
        Adj := fun a b => G.Adj a b ∧ a ∈ C ∧ b ∈ C ∧ a ≠ z₀ ∧ b ≠ z₀
        symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h3, h2, h5, h4⟩⟩
        loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩
      }
      have hHC_le : H_C ≤ G := fun _ _ h => h.1
      have hHC_deg : ∀ x, H_C.degree x ≤ 2 := fun x => le_trans (SimpleGraph.degree_le_of_le hHC_le) (hGdeg x)
      have hHC_reach : ∀ x, 1 ≤ H_C.degree x → ∃ y, H_C.Reachable x y ∧ H_C.degree y = 1 := by
        intro x hx_pos
        have hxC : x ∈ C := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx_pos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
          exact ((SimpleGraph.mem_neighborFinset ..).mp hw).2.1
        have hx_ne : x ≠ z₀ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx_pos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
          exact ((SimpleGraph.mem_neighborFinset ..).mp hw).2.2.2.1
        have hrxz : G.Reachable x z₀ :=
          ((Finset.mem_filter.mp hxC).2).symm.trans (Finset.mem_filter.mp hz₀C).2
        obtain ⟨p, hp⟩ := hrxz.exists_isPath
        -- Walk along `p` until the vertex `y` immediately before `z₀`:
        have hex_y : ∀ {a z : Fin N} (q : G.Walk a z), z = z₀ → q.IsPath → a ≠ z₀ → a ∈ C →
            ∃ y, H_C.Reachable a y ∧ G.Adj y z₀ ∧ y ∈ C ∧ y ≠ z₀ := by
          intro a z q
          induction q with
          | nil => intro hz _ h; exact absurd hz h
          | @cons a b z hab q' ihq =>
            intro hz hq ha_ne haC
            by_cases hb_z : b = z₀
            · subst hb_z; exact ⟨a, SimpleGraph.Reachable.refl a, hab, haC, ha_ne⟩
            · have hbC : b ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp haC).2).trans hab.reachable⟩
              have hab_C : H_C.Adj a b := ⟨hab, haC, hbC, ha_ne, hb_z⟩
              obtain ⟨y, hry, hyz, hyC, hy_ne⟩ := ihq hz hq.of_cons hb_z hbC
              exact ⟨y, hab_C.reachable.trans hry, hyz, hyC, hy_ne⟩
        obtain ⟨y, hry, hyz, hyC, hy_ne⟩ := hex_y p rfl hp hx_ne hxC
        have hy_deg1 : H_C.degree y = 1 := by
          have hsub : H_C.neighborFinset y ⊆ (G.neighborFinset y).erase z₀ := by
            intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
            exact Finset.mem_erase.mpr ⟨h1.2.2.2.2, (SimpleGraph.mem_neighborFinset ..).mpr h1.1⟩
          have hc := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hyz),
            SimpleGraph.card_neighborFinset_eq_degree, hC_deg2 y hyC] at hc
          have hy_pos : 1 ≤ H_C.degree y := by
            by_cases hxy : x = y
            · subst hxy; exact hx_pos
            · obtain ⟨q, _⟩ := hry.exists_isPath
              cases q with
              | nil => exact absurd rfl hxy
              | @cons a b _ hab q' =>
                have hlast := SimpleGraph.Walk.adj_penultimate (SimpleGraph.Walk.not_nil_cons (h := hab) (p := q'))
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset ..).mpr hlast.symm⟩
          omega
        exact ⟨y, hry, hy_deg1⟩
      obtain ⟨R_C, hRC_le, hRC_deg, hBC_deg⟩ := hasABColoring_11_of_deg2_reach_deg1 H_C
        (fun x => by convert hHC_deg x) (fun x hx => by
          have hx' : 1 ≤ H_C.degree x := by convert hx
          obtain ⟨y, hr, hy1⟩ := hHC_reach x hx'
          exact ⟨y, hr, by convert hy1⟩)
      -- Combine `R'` (on `G' \ U'`, outside `C`) and `R_C` (on `H_C`, inside `C \ {z₀}`) into a coloring of `G \ (insert z₀ U')`!
      have hcomb : HasABColoring (deleteVertsEdges G (insert z₀ U')) 1 1 := by
        let G_del := deleteVertsEdges G (insert z₀ U')
        let R_tot : SimpleGraph (Fin N) := {
          Adj := fun a b => G_del.Adj a b ∧ (R'.Adj a b ∨ R_C.Adj a b)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
          loopless := ⟨fun a h => G_del.loopless.irrefl a h.1⟩
        }
        refine ⟨R_tot, fun _ _ h => h.1, fun x => ?_, fun x => ?_⟩
        · by_cases hxC : x ∈ C
          · have hle : R_tot.neighborFinset x ⊆ R_C.neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              rcases h1.2 with hR' | hRC
              · exact absurd hxC (hR'le hR').1.2.1
              · exact (SimpleGraph.mem_neighborFinset ..).mpr hRC
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hRC_deg x)
          · have hle : R_tot.neighborFinset x ⊆ R'.neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              rcases h1.2 with hR' | hRC
              · exact (SimpleGraph.mem_neighborFinset ..).mpr hR'
              · exact absurd (hRC_le hRC).2.1 hxC
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hR'deg x)
        · by_cases hxC : x ∈ C
          · have hle : (G_del \ R_tot).neighborFinset x ⊆ (H_C \ R_C).neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp hxC).2).trans h1.1.1.reachable⟩
              have hHC_adj : H_C.Adj x w := ⟨h1.1.1, hxC, hwC,
                fun h => h1.1.2.1 (Finset.mem_insert.mpr (Or.inl h)),
                fun h => h1.1.2.2 (Finset.mem_insert.mpr (Or.inl h))⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hHC_adj, fun hRC => h1.2 ⟨h1.1, Or.inr hRC⟩⟩
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hBC_deg x)
          · have hle : (G_del \ R_tot).neighborFinset x ⊆ (deleteVertsEdges G' U' \ R').neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              have hwC : w ∉ C := fun h => hxC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp h).2).trans h1.1.1.symm.reachable⟩)
              have hG'_adj : (deleteVertsEdges G' U').Adj x w :=
                ⟨⟨h1.1.1, hxC, hwC⟩,
                 fun h => h1.1.2.1 (Finset.mem_insert.mpr (Or.inr h)),
                 fun h => h1.1.2.2 (Finset.mem_insert.mpr (Or.inr h))⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hG'_adj, fun hR' => h1.2 ⟨h1.1, Or.inl hR'⟩⟩
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hB'deg x)
      have hle := tauAB_le_of_coloring hcomb
      have hc := Finset.card_insert_le z₀ U'
      omega
    -- Compare `Z'.card` and `E_tri'.card` with `Z.card` and `E_tri.card`:
    set E_tri' := (deleteVertsEdges G' Z').edgeFinset.filter (fun e => ∃ v ∈ Z', ∀ u ∈ e, G'.Adj v u)
    have hEtri'_sub : E_tri' ⊆ E_tri := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Finset.mem_filter.mp he with ⟨he_mem, v, hvZ', hv_adj⟩
        have hab := SimpleGraph.mem_edgeFinset.mp he_mem
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hab.1.1,
          fun haZ => hab.2.1 (Finset.mem_sdiff.mpr ⟨haZ, hab.1.2.1⟩),
          fun hbZ => hab.2.2 (Finset.mem_sdiff.mpr ⟨hbZ, hab.1.2.2⟩)⟩,
          v, (Finset.mem_sdiff.mp hvZ').1, fun u hu => (hv_adj u hu).1⟩
    have hZ'_lt : Z'.card < k := by
      have hsub : Z' ⊆ Z.erase z₀ := fun x hx => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hz₀C), (Finset.mem_sdiff.mp hx).1⟩
      have hc := Finset.card_le_card hsub
      have her := Finset.card_erase_lt_of_mem hz₀Z; omega
    have hih := ih Z'.card hZ'_lt G' Z' rfl hG'_deg hG'_0deg hZ'_indep
    change 2 * tauAB G' 1 1 ≤ Z'.card + E_tri'.card at hih
    have hZ_split : Z'.card + (C ∩ Z).card = Z.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := C) (s₂ := Z))
      have h2 : Z \ (C ∩ Z) = Z' := by ext x; simp [Z']
      rw [h2] at h1; exact h1
    by_cases hCZ2 : 2 ≤ (C ∩ Z).card
    · have hE_le : E_tri'.card ≤ E_tri.card := Finset.card_le_card hEtri'_sub
      omega
    · -- `(C ∩ Z).card = 1`, so `C ∩ Z = {z₀}` and `z₀`'s two neighbors `a, b` form an edge `s(a, b) ∈ E_tri \ E_tri'`!
      have hCZ1 : (C ∩ Z).card = 1 := by
        have := Finset.card_pos.mpr ⟨z₀, hz₀_mem⟩; omega
      have hCZ_eq : C ∩ Z = {z₀} := Finset.card_eq_one.mp hCZ1 |> fun ⟨x, hx⟩ => by
        have : z₀ = x := Finset.mem_singleton.mp (hx ▸ hz₀_mem)
        subst this; exact hx
      have hz₀_deg2 : G.degree z₀ = 2 := hC_deg2 z₀ hz₀C
      obtain ⟨a, b, hne_ab, hnb_z₀⟩ := Finset.card_eq_two.mp
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hz₀_deg2 : (G.neighborFinset z₀).card = 2)
      have hza : G.Adj z₀ a := (SimpleGraph.mem_neighborFinset ..).mp (hnb_z₀.symm ▸ Finset.mem_insert_self ..)
      have hzb : G.Adj z₀ b := (SimpleGraph.mem_neighborFinset ..).mp
        (hnb_z₀.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have haC : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz₀C).2).trans hza.reachable⟩
      have hbC : b ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz₀C).2).trans hzb.reachable⟩
      have ha_notZ : a ∉ Z := fun hZ => hza.ne (Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨haC, hZ⟩)).symm
      have hb_notZ : b ∉ Z := fun hZ => hzb.ne (Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨hbC, hZ⟩)).symm
      -- `a` has degree `2`, so `a` has a neighbor `c ≠ z₀`, and `c ∈ C \ Z`, so `(deleteVertsEdges G Z).Adj a c`.
      have ha_deg2 : G.degree a = 2 := hC_deg2 a haC
      have hex_c : ∃ c, G.Adj a c ∧ c ≠ z₀ := by
        have hne : ((G.neighborFinset a).erase z₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hza.symm),
            SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hc), (Finset.mem_erase.mp hc).1⟩
      obtain ⟨c, hac, hc_ne_z⟩ := hex_c
      have hcC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp haC).2).trans hac.reachable⟩
      have hc_notZ : c ∉ Z := fun hZ => hc_ne_z (Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨hcC, hZ⟩))
      -- `c` also has degree `2` and `c ∉ Z`, so `c`'s other neighbor `d ≠ a` must be in `Z` (since `Δ(G \ Z) ≤ 1`), hence `d = z₀`!
      have hc_deg2 : G.degree c = 2 := hC_deg2 c hcC
      have hex_d : ∃ d, G.Adj c d ∧ d ≠ a := by
        have hne : ((G.neighborFinset c).erase a).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hac.symm),
            SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨d, hd⟩ := hne
        exact ⟨d, (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hd), (Finset.mem_erase.mp hd).1⟩
      obtain ⟨d, hcd, hd_ne_a⟩ := hex_d
      have hdC : d ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hcC).2).trans hcd.reachable⟩
      have hdZ : d ∈ Z := by
        by_contra hd_notZ
        have hsub : ({a, d} : Finset (Fin N)) ⊆ (deleteVertsEdges G Z).neighborFinset c := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hac.symm, hc_notZ, ha_notZ⟩
          · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hcd, hc_notZ, hd_notZ⟩
        have hc_card := Finset.card_le_card hsub
        rw [Finset.card_pair hd_ne_a.symm, SimpleGraph.card_neighborFinset_eq_degree] at hc_card
        have := hG0deg c; omega
      have hd_eq_z : d = z₀ := Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨hdC, hdZ⟩)
      have hzc : G.Adj z₀ c := (hd_eq_z ▸ hcd).symm
      have hsac_in : s(a, c) ∈ E_tri := by
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hac, ha_notZ, hc_notZ⟩, z₀, hz₀Z, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact hza
        · exact hzc
      have hsac_not : s(a, c) ∉ E_tri' := fun h => by
        have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h).1
        exact h1.1.2.1 haC
      have hE_lt : E_tri'.card + 1 ≤ E_tri.card := by
        have hsub : insert s(a, c) E_tri' ⊆ E_tri := Finset.insert_subset hsac_in hEtri'_sub
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hsac_not] at hc; exact hc
      omega

private theorem peel_deg_gt_1_layers_z2_bounds {N D : ℕ} (hD3 : 3 ≤ D) (G : SimpleGraph (Fin N))
    (hGdeg : ∀ v : Fin N, G.degree v ≤ D - 1) :
    ∃ (Z Z₃ : Finset (Fin N)) (z : ℕ → ℕ) (E_tri : Finset (Sym2 (Fin N))),
      Z₃ ⊆ Z ∧
      Z₃.card = z 3 ∧
      (∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ G.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges G Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = G.edgeSet.ncard ∧
      tauAB G 1 1 ≤ (deleteVertsEdges G Z).edgeSet.ncard + z 3 ∧
      2 * tauAB G 1 1 ≤ Z.card + z 3 + E_tri.card ∧
      E_tri ⊆ (deleteVertsEdges G Z).edgeFinset ∧
      (∀ e ∈ E_tri, ∃ v ∈ Z \ Z₃, (∀ u ∈ e, (deleteVertsEdges G Z₃).Adj v u) ∧
        (∀ w : Fin N, (deleteVertsEdges G Z₃).Adj v w → w ∈ e)) ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h) ∧
      (∀ (b : List ℕ) (Gcopy : SimpleGraph (Fin N)) (cB : (starForestL b).Copy Gcopy)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  induction he : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | h e ih =>
    by_cases hdeg2 : ∀ v, G.degree v ≤ 2
    · obtain ⟨Z₂, hdeg1, hZ2_deg, hindep, heq, htau11⟩ := peel_deg2_indep_tau11 G hdeg2
      let z : ℕ → ℕ := fun h => if h = 2 then Z₂.card else 0
      let E_tri := (deleteVertsEdges G Z₂).edgeFinset.filter (fun e => ∃ v ∈ Z₂, ∀ u ∈ e, G.Adj v u)
      have h2tau := deg2_two_tau11_le_Z2_add_Etri G hdeg2 Z₂ hdeg1 hindep
      refine ⟨Z₂, ∅, z, E_tri, Finset.empty_subset _, by simp [z], hdeg1,
        fun u hu => by have := hZ2_deg u hu; omega, by simp [z], ?_, by simpa [z] using htau11, ?_,
        Finset.filter_subset .., ?_, ?_, ?_⟩
      · have hsum : ∑ h ∈ Finset.Icc 2 D, z h = Z₂.card := by
          have h1 : Finset.Icc 2 D = insert 2 (Finset.Icc 3 D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp)]
          have h0 : ∑ h ∈ Finset.Icc 3 D, z h = 0 :=
            Finset.sum_eq_zero (fun h hh => by dsimp only [z]; rw [if_neg (by have := (Finset.mem_Icc.mp hh).1; omega)])
          simp [z, h0]
        rw [hsum]; omega
      · simpa [z, E_tri] using h2tau
      · intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨he'_mem, v, hvZ2, hv_adj⟩
        refine ⟨v, by simpa using hvZ2, fun u hu => by simpa [deleteVertsEdges_empty] using hv_adj u hu, ?_⟩
        intro w hvw
        have hvwG : G.Adj v w := by simpa [deleteVertsEdges_empty] using hvw
        induction e' using Sym2.ind with
        | _ a b =>
          have hab : (deleteVertsEdges G Z₂).Adj a b := SimpleGraph.mem_edgeFinset.mp he'_mem
          have hne_ab : a ≠ b := hab.ne
          have hva : G.Adj v a := hv_adj a (Sym2.mem_mk_left a b)
          have hvb : G.Adj v b := hv_adj b (Sym2.mem_mk_right a b)
          by_contra hnot
          have hne_wa : w ≠ a := fun h => hnot (h ▸ Sym2.mem_mk_left a b)
          have hne_wb : w ≠ b := fun h => hnot (h ▸ Sym2.mem_mk_right a b)
          have hsub : ({w, a, b} : Finset (Fin N)) ⊆ G.neighborFinset v := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset ..).mpr ‹_›
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne_wa, hne_wb]), Finset.card_pair hne_ab,
            SimpleGraph.card_neighborFinset_eq_degree] at hc
          have := hdeg2 v; omega
      · intro h hh α β hsum hzo
        by_cases h2 : h = 2
        · subst h2; simp only [z, ↓reduceIte]
          exact tauAB_le_of_coloring (hasABColoring_zeroOffset (G := deleteVertsEdges G Z₂)
            (fun v => by have := hdeg1 v; omega) hzo)
        · simp only [z, if_neg h2]
          have h3 : 3 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (G := G)
            (fun v => by have := hdeg2 v; omega) hzo)]
      · intro b G' cB J hJ_adj hJ_hit h hh
        by_cases h2 : h = 2
        · subst h2; simp only [z, ↓reduceIte]
          exact le_trans (Finset.card_le_card (Finset.filter_subset ..))
            (le_trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_hit i hi⟩))
              (stars_touching_le_card cB Z₂))
        · simp only [z, if_neg h2]
          have h3 : 3 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          have h0 : (J.filter (fun i => h ≤ b[i])).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi hge
            have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
                G.neighborFinset (cB ⟨i, 0⟩) := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ_adj i hi l)
            have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun l1 l2 heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
              SimpleGraph.card_neighborFinset_eq_degree] at hc
            have := hdeg2 (cB ⟨i, 0⟩); omega
          omega
    · push Not at hdeg2
      obtain ⟨v_any, hv_any⟩ := hdeg2
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v : Fin N => G.degree v)
        ⟨v_any, Finset.mem_univ v_any⟩
      set d := G.degree v₀
      have hv₀_gt : 2 < d := lt_of_lt_of_le hv_any (hv₀_max v_any (Finset.mem_univ _))
      have hd3 : 3 ≤ d := by omega
      have hdD : d ≤ D - 1 := hGdeg v₀
      let G₁ := deleteVertexEdges G v₀
      have he_eq : G.edgeSet.ncard = d + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
      have hG₁_deg : ∀ v, G₁.degree v ≤ D - 1 := fun v =>
        le_trans (SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)) (hGdeg v)
      obtain ⟨Z', Z₃', z', E_tri', hZ3'_sub, hZ3'_card, hZ'deg, hZ'_ge2, hz'2, he'_eq,
          htau11', h2tau', hEtri'_sub, hEtri'_spec, htau', hhit'⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ hG₁_deg rfl
      have hv₀_notZ' : v₀ ∉ Z' := fun hmem => by
        have h2 := hZ'_ge2 v₀ hmem
        have h0 : G₁.degree v₀ = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; exact h.2.1 rfl
        omega
      have hv₀_notZ3' : v₀ ∉ Z₃' := fun h => hv₀_notZ' (hZ3'_sub h)
      have hdel_eq : deleteVertsEdges G (insert v₀ Z') = deleteVertsEdges G₁ Z' := by
        ext a b; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, G₁]; tauto
      have hdel3_eq : deleteVertsEdges G (insert v₀ Z₃') = deleteVertsEdges G₁ Z₃' := by
        ext a b; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, G₁]; tauto
      let z : ℕ → ℕ := fun h => z' h + if h ≤ d then 1 else 0
      refine ⟨insert v₀ Z', insert v₀ Z₃', z, E_tri',
        Finset.insert_subset_insert v₀ hZ3'_sub,
        by simp only [z, if_pos hd3, Finset.card_insert_of_notMem hv₀_notZ3', hZ3'_card],
        fun v => by rw [hdel_eq]; exact hZ'deg v,
        fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · omega
          · exact le_trans (hZ'_ge2 u hu') (SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)),
        by simp only [z, hz'2, if_pos (by omega : 2 ≤ d), Finset.card_insert_of_notMem hv₀_notZ'],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hsum_z : ∑ h ∈ Finset.Icc 2 D, z h = (∑ h ∈ Finset.Icc 2 D, z' h) + (d - 1) := by
          simp only [z, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
          have hf : (Finset.Icc 2 D).filter (· ≤ d) = Finset.Icc 2 d := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hf, Nat.card_Icc]; omega
        rw [hdel_eq, Finset.card_insert_of_notMem hv₀_notZ', hsum_z]; omega
      · rw [hdel_eq]
        have h1 : tauAB G 1 1 ≤ tauAB G₁ 1 1 + 1 := tauAB_le_deleteVertexEdges_succ G v₀ 1 1
        simp only [z, if_pos hd3]; omega
      · have h1 : tauAB G 1 1 ≤ tauAB G₁ 1 1 + 1 := tauAB_le_deleteVertexEdges_succ G v₀ 1 1
        simp only [z, if_pos hd3, Finset.card_insert_of_notMem hv₀_notZ']; omega
      · intro e' he'; have h1 := SimpleGraph.mem_edgeFinset.mp (hEtri'_sub he')
        exact SimpleGraph.mem_edgeFinset.mpr (by rw [hdel_eq]; exact h1)
      · intro e' he'
        obtain ⟨v, hv, h1, h2⟩ := hEtri'_spec e' he'
        refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hv).1,
          fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hv₀_notZ' (Finset.mem_sdiff.mp hv).1
            · exact (Finset.mem_sdiff.mp hv).2 h'⟩,
          fun u hu => by rw [hdel3_eq]; exact h1 u hu,
          fun w hw => by rw [hdel3_eq] at hw; exact h2 w hw⟩
      · intro h hh α β hsum hzo
        by_cases hle : h ≤ d
        · have h1 : tauAB G α β ≤ tauAB G₁ α β + 1 := tauAB_le_deleteVertexEdges_succ G v₀ α β
          have h2 := htau' h hh α β hsum hzo
          simp only [z, if_pos hle]; omega
        · simp only [z, if_neg hle, add_zero]
          rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (G := G)
            (fun w => by have := hv₀_max w (Finset.mem_univ w); omega) hzo)]
          exact Nat.zero_le _
      · intro b G' cB J hJ_adj hJ_hit h hh
        by_cases hle : h ≤ d
        · simp only [z, if_pos hle]
          let J₀ := J.filter (fun i => ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v₀)
          let J₁ := J \ J₀
          have hJ₀_le : J₀.card ≤ 1 := by
            have h1 := stars_touching_le_card cB ({v₀} : Finset (Fin N))
            rw [Finset.card_singleton] at h1
            refine le_trans (Finset.card_le_card (fun i hi => ?_)) h1
            rcases Finset.mem_filter.mp hi with ⟨_, l, hl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Finset.mem_singleton.mpr hl⟩
          have hJ₁_adj : ∀ i ∈ J₁, ∀ l : Fin b[i], G₁.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
            intro i hi l
            rcases Finset.mem_sdiff.mp hi with ⟨hiJ, hnot0⟩
            have hne : ∀ m : Fin (b[i] + 1), cB ⟨i, m⟩ ≠ v₀ := fun m hm =>
              hnot0 (Finset.mem_filter.mpr ⟨hiJ, m, hm⟩)
            exact ⟨hJ_adj i hiJ l, hne 0, hne l.succ⟩
          have hJ₁_hit : ∀ i ∈ J₁, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z' := by
            intro i hi
            rcases Finset.mem_sdiff.mp hi with ⟨hiJ, hnot0⟩
            obtain ⟨l, hl⟩ := hJ_hit i hiJ
            rcases Finset.mem_insert.mp hl with heq | hZ'
            · exact absurd (Finset.mem_filter.mpr ⟨hiJ, l, heq⟩) hnot0
            · exact ⟨l, hZ'⟩
          have hhit1 := hhit' b G' cB J₁ hJ₁_adj hJ₁_hit h hh
          have hsub : J.filter (fun i => h ≤ b[i]) ⊆ J₁.filter (fun i => h ≤ b[i]) ∪ J₀ := by
            intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiJ, hge⟩
            by_cases h0 : i ∈ J₀
            · exact Finset.mem_union_right _ h0
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiJ, h0⟩, hge⟩)
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
          omega
        · simp only [z, if_neg hle, add_zero]
          have h0 : (J.filter (fun i => h ≤ b[i])).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi hge
            have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
                G.neighborFinset (cB ⟨i, 0⟩) := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ_adj i hi l)
            have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun l1 l2 heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
              SimpleGraph.card_neighborFinset_eq_degree] at hc
            have := hv₀_max (cB ⟨i, 0⟩) (Finset.mem_univ _); omega
          omega


/-- Triangle-aware two-stage peeling of `H` (`Δ(H) ≤ D - 1`): exposes `(Z, Z₃, z, E_tri)` with
all guarantees of `peel_deg_gt_1_layers_z2_tau11`, `Z₃ ⊆ Z`, `Z₃.card = z 3`,
`2 * tauAB H 1 1 ≤ Z.card + z 3 + E_tri.card`, and each `e ∈ E_tri` having a dedicated `v ∈ Z \ Z₃`
whose only neighbors in `deleteVertsEdges H Z₃` are the two endpoints of `e`. -/
theorem peel_deg_gt_1_layers_z2_tri {N D : ℕ} (hD3 : 3 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z Z₃ : Finset (Fin N)) (z : ℕ → ℕ) (E_tri : Finset (Sym2 (Fin N))),
      Z₃ ⊆ Z ∧
      Z₃.card = z 3 ∧
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      2 * tauAB H 1 1 ≤ Z.card + z 3 + E_tri.card ∧
      E_tri ⊆ (deleteVertsEdges H Z).edgeFinset ∧
      (∀ e ∈ E_tri, ∃ v ∈ Z \ Z₃, (∀ u ∈ e, (deleteVertsEdges H Z₃).Adj v u) ∧
        (∀ w : Fin N, (deleteVertsEdges H Z₃).Adj v w → w ∈ e)) ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  obtain ⟨Z, Z₃, z, E, sub, card, deg, pos, two, edges, _, rest⟩ := peel_deg_gt_1_layers_z2_bounds hD3 H hH_deg
  exact ⟨Z, Z₃, z, E, sub, card, deg, pos, two, edges, rest⟩

/-- Two-stage peeling of `H` (`Δ(H) ≤ D - 1`): provides all guarantees of `peel_deg_gt_1_layers_z2`
plus `tauAB H 1 1 ≤ (deleteVertsEdges H Z).edgeSet.ncard + z 3`. -/
theorem peel_deg_gt_1_layers_z2_tau11 {N D : ℕ} (hD3 : 3 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      tauAB H 1 1 ≤ (deleteVertsEdges H Z).edgeSet.ncard + z 3 ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  obtain ⟨Z, _, z, _, _, _, deg, pos, two, edges, tau, _, _, _, caps, hit⟩ :=
    peel_deg_gt_1_layers_z2_bounds hD3 H hH_deg
  exact ⟨Z, z, deg, pos, two, edges, tau, caps, hit⟩

end Erdos561
