module

public import Erdos561.Engine.VDTutteBergeCore
public import Erdos561.Step3.Step3Branch1Resid
public import Erdos561.Step3.NonShiftTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- For `OddDegDComp G D K_star`, `bdryEdgeCount (delIntEdges G K_star) K_star = bdryDef G D K_star`. -/
theorem oddDegDComp_bdryEdgeCount_eq {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) :
    bdryEdgeCount (delIntEdges G K_star) K_star = bdryDef G D K_star := by
  set H := delIntEdges G K_star
  have hdeg_H : ∀ v ∈ K_star, H.degree v = D - degIn G K_star v := fun v hv => by
    have hpart : (G.neighborFinset v).filter (fun w => w ∈ K_star) =
        K_star.filter (fun w => G.Adj v w) := by
      ext w; simp only [Finset.mem_filter, mem_neighborFinset]; tauto
    have hcomp : (G.neighborFinset v).filter (fun w => w ∉ K_star) = H.neighborFinset v := by
      ext w
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      change (G.Adj v w ∧ w ∉ K_star) ↔ (G.Adj v w ∧ ¬ (v ∈ K_star ∧ w ∈ K_star ∧ G.Adj v w))
      exact ⟨fun ⟨hadj, hw⟩ => ⟨hadj, fun h => hw h.2.1⟩,
             fun ⟨hadj, hnot⟩ => ⟨hadj, fun hw => hnot ⟨hv, hw, hadj⟩⟩⟩
    have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun w => w ∈ K_star)
    rw [hpart, hcomp, G.card_neighborFinset_eq_degree, hK.hdeg_G v hv,
        H.card_neighborFinset_eq_degree] at htot
    unfold degIn; omega
  -- Every edge of `H` touching `K_star` has exactly ONE endpoint in `K_star`!
  let E_b := H.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e)
  have hcard_eq : E_b.card = ∑ v ∈ K_star, H.degree v := by
    have hbi : E_b = K_star.biUnion (fun v => (H.neighborFinset v).image (fun w => s(v, w))) := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [E_b, Finset.mem_filter, mem_edgeFinset, Finset.mem_biUnion, Finset.mem_image,
        mem_neighborFinset]
      constructor
      · rintro ⟨hHxy, v, hvK, hve⟩
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨v, hvK, y, hHxy, rfl⟩
        · exact ⟨v, hvK, x, hHxy.symm, Sym2.eq_swap⟩
      · rintro ⟨v, hvK, w, hHvw, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hHvw, v, hvK, Sym2.mem_mk_left ..⟩
        · exact ⟨hHvw.symm, v, hvK, Sym2.mem_mk_right ..⟩
    have hdisj : (K_star : Set (Fin N)).PairwiseDisjoint
        (fun v => (H.neighborFinset v).image (fun w => s(v, w))) := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨w₂, hw₂, hEq⟩
      have hH1 : H.Adj v₁ w₁ := (mem_neighborFinset ..).mp hw₁
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨rfl, rfl⟩
      · exact hne h1.symm
      · exact hH1.2 ⟨hv₁, hv₂, hH1.1⟩
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_image_of_injOn (fun w₁ _ w₂ hw₂ hEq => by
      have hne := H.ne_of_adj ((mem_neighborFinset ..).mp hw₂)
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 hne), H.card_neighborFinset_eq_degree]
  unfold bdryEdgeCount bdryDef
  change E_b.card = _
  rw [hcard_eq]
  exact Finset.sum_congr rfl hdeg_H

/-- Helper: on a component `C = range f` given by an injective maximal path `f : Fin (k + 1) ↪ Fin N`
in `H` (`Δ(H) ≤ 2`), no edge of `H` crosses between `C` and `Cᶜ`, and every edge inside `C` is
either `{f i, f (i + 1)}` or `{f 0, f k}`! -/
private lemma deg_le_two_max_path_component {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) {k : ℕ} (hk : 1 ≤ k)
    (f : Fin (k + 1) ↪ Fin N)
    (hf_adj : ∀ i : Fin k, H.Adj (f i.castSucc) (f i.succ))
    (hf_max : ¬ ∃ g : Fin (k + 2) ↪ Fin N, ∀ i : Fin (k + 1), H.Adj (g i.castSucc) (g i.succ)) :
    let C := (Finset.univ : Finset (Fin (k + 1))).image f
    (∀ u ∈ C, ∀ w : Fin N, H.Adj u w → w ∈ C) ∧
    (∀ i j : Fin (k + 1), H.Adj (f i) (f j) →
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = k) ∨ (i.val = k ∧ j.val = 0)) := by
  intro C
  -- Helper: any internal vertex `f j` (`0 < j < k`) has `neighborFinset (f j) = {f (j-1), f (j+1)}`.
  have hint_nbr : ∀ (j : Fin (k + 1)) (_hj0 : 0 < j.val) (hjk : j.val < k),
      H.neighborFinset (f j) = {f ⟨j.val - 1, by omega⟩, f ⟨j.val + 1, by omega⟩} := by
    intro j hj0 hjk
    let a := f ⟨j.val - 1, by omega⟩
    let b := f ⟨j.val + 1, by omega⟩
    have hab : a ≠ b := fun h => by
      have := congrArg Fin.val (f.injective h); dsimp only at this; omega
    have ha_mem : a ∈ H.neighborFinset (f j) := by
      rw [mem_neighborFinset]
      have h1 := hf_adj ⟨j.val - 1, by omega⟩
      have heq1 : (⟨j.val - 1, by omega⟩ : Fin k).castSucc = ⟨j.val - 1, by omega⟩ := rfl
      have heq2 : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [heq1, heq2] at h1; exact h1.symm
    have hb_mem : b ∈ H.neighborFinset (f j) := by
      rw [mem_neighborFinset]
      have h1 := hf_adj ⟨j.val, hjk⟩
      have heq1 : (⟨j.val, hjk⟩ : Fin k).castSucc = j := Fin.ext rfl
      have heq2 : (⟨j.val, hjk⟩ : Fin k).succ = ⟨j.val + 1, by omega⟩ := rfl
      rw [heq1, heq2] at h1; exact h1
    have hsub : ({a, b} : Finset (Fin N)) ⊆ H.neighborFinset (f j) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
      · exact ha_mem
      · rw [Finset.mem_singleton.mp h2]; exact hb_mem
    have hcard : (H.neighborFinset (f j)).card ≤ ({a, b} : Finset (Fin N)).card := by
      rw [H.card_neighborFinset_eq_degree, Finset.card_pair hab]; exact hdeg (f j)
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  -- Endpoint `f 0` has all neighbors in `C` (else prepend `w` to `f`).
  have h0_in : ∀ w : Fin N, H.Adj (f ⟨0, by omega⟩) w → w ∈ C := fun w hw => by
    by_contra hnot
    apply hf_max
    let g_fun : Fin (k + 2) → Fin N := fun i =>
      if h : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
    have hg_inj : Function.Injective g_fun := fun i₁ i₂ hEq => by
      dsimp only [g_fun] at hEq
      split_ifs at hEq with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd (hEq ▸ Finset.mem_image.mpr ⟨⟨i₂.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · exact absurd (hEq.symm ▸ Finset.mem_image.mpr ⟨⟨i₁.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · have hv := congrArg Fin.val (f.injective hEq); dsimp only at hv; exact Fin.ext (by omega)
    refine ⟨⟨g_fun, hg_inj⟩, fun i => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk, g_fun]
    by_cases hi0 : i.val = 0
    · have hc0 : i.castSucc.val = 0 := by simp [hi0]
      have hs0 : i.succ.val ≠ 0 := by simp
      rw [dif_pos hc0, dif_neg hs0]
      have heq : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
      rw [heq]; exact hw.symm
    · have hc0 : i.castSucc.val ≠ 0 := by simp [hi0]
      have hs0 : i.succ.val ≠ 0 := by simp
      rw [dif_neg hc0, dif_neg hs0]
      have h1 := hf_adj ⟨i.val - 1, by omega⟩
      have heq1 : (⟨i.val - 1, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.val - 1, by omega⟩ := Fin.ext (by simp)
      have heq2 : (⟨i.val - 1, by omega⟩ : Fin k).succ = ⟨i.succ.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq1, heq2] at h1; exact h1
  -- Endpoint `f k` has all neighbors in `C` (else append `w` to `f`).
  have hk_in : ∀ w : Fin N, H.Adj (f ⟨k, by omega⟩) w → w ∈ C := fun w hw => by
    by_contra hnot
    apply hf_max
    let g_fun : Fin (k + 2) → Fin N := fun i =>
      if h : i.val ≤ k then f ⟨i.val, by omega⟩ else w
    have hg_inj : Function.Injective g_fun := fun i₁ i₂ hEq => by
      dsimp only [g_fun] at hEq
      split_ifs at hEq with h1 h2 h2
      · have hv := congrArg Fin.val (f.injective hEq); dsimp only at hv; exact Fin.ext hv
      · exact absurd (hEq ▸ Finset.mem_image.mpr ⟨⟨i₁.val, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · exact absurd (hEq.symm ▸ Finset.mem_image.mpr ⟨⟨i₂.val, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · exact Fin.ext (by omega)
    refine ⟨⟨g_fun, hg_inj⟩, fun i => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk, g_fun]
    by_cases hik : i.val = k
    · have hck : i.castSucc.val ≤ k := by simp; omega
      have hsk : ¬ i.succ.val ≤ k := by simp; omega
      rw [dif_pos hck, dif_neg hsk]
      have heq : (⟨i.castSucc.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp [hik])
      rw [heq]; exact hw
    · have hck : i.castSucc.val ≤ k := by simp; omega
      have hsk : i.succ.val ≤ k := by simp; omega
      rw [dif_pos hck, dif_pos hsk]
      have h1 := hf_adj ⟨i.val, by omega⟩
      have heq1 : (⟨i.val, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.val, by omega⟩ := Fin.ext rfl
      have heq2 : (⟨i.val, by omega⟩ : Fin k).succ = ⟨i.succ.val, by omega⟩ := Fin.ext rfl
      rw [heq1, heq2] at h1; exact h1
  refine ⟨?_, ?_⟩
  · intro u hu w huw
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    by_cases hi0 : i.val = 0
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq] at huw; exact h0_in w huw
    · by_cases hik : i.val = k
      · have heq : i = ⟨k, by omega⟩ := Fin.ext hik; rw [heq] at huw; exact hk_in w huw
      · have hmem : w ∈ H.neighborFinset (f i) := (mem_neighborFinset ..).mpr huw
        rw [hint_nbr i (by omega) (by omega)] at hmem
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro i j hij
    by_cases hi_int : 0 < i.val ∧ i.val < k
    · have hmem : f j ∈ H.neighborFinset (f i) := (mem_neighborFinset ..).mpr hij
      rw [hint_nbr i hi_int.1 hi_int.2] at hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have hv := congrArg Fin.val (f.injective h1); dsimp only at hv; right; left; omega
      · have hv := congrArg Fin.val (f.injective (Finset.mem_singleton.mp h2)); dsimp only at hv; left; omega
    · by_cases hj_int : 0 < j.val ∧ j.val < k
      · have hmem : f i ∈ H.neighborFinset (f j) := (mem_neighborFinset ..).mpr hij.symm
        rw [hint_nbr j hj_int.1 hj_int.2] at hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv := congrArg Fin.val (f.injective h1); dsimp only at hv; left; omega
        · have hv := congrArg Fin.val (f.injective (Finset.mem_singleton.mp h2)); dsimp only at hv; right; left; omega
      · have hne : i ≠ j := fun h => H.loopless.irrefl (f i) (h ▸ hij)
        have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega

set_option maxHeartbeats 600000 in
/-- **Optimal `Δ(H) ≤ 2` Matching-Deletion Split (`3 * |W₁| + 2 * e(H_R) ≤ e(H)`)**:
For EVERY graph `H` with `∀ v, H.degree v ≤ 2`, there exist a matching `M ≤ H` (`∀ v, M.degree v ≤ 1`)
and a vertex set `W₁ : Finset (Fin N)` such that `∀ v, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1`
and `3 * W₁.card + 2 * (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ H.edgeSet.ncard`! -/
theorem deg_le_two_matching_split_3W1_2eHR {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    ∃ M : SimpleGraph (Fin N), M ≤ H ∧ (∀ v : Fin N, M.degree v ≤ 1) ∧
      ∃ W₁ : Finset (Fin N),
        (∀ v : Fin N, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1) ∧
        3 * W₁.card + 2 * (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) →
      ∃ M : SimpleGraph (Fin N), M ≤ H ∧ (∀ v : Fin N, M.degree v ≤ 1) ∧
        ∃ W₁ : Finset (Fin N),
          (∀ v : Fin N, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1) ∧
          3 * W₁.card + 2 * (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ H.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl hdeg
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH
    by_cases he0 : H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, fun v => by rw [← SimpleGraph.card_neighborFinset_eq_degree]; simp, ∅, fun v => ?_, ?_⟩
      · have hbot : H = ⊥ := by
          ext x y; simp only [bot_adj, iff_false]
          intro hxy
          have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy⟩
          rw [← H.coe_edgeFinset, Set.ncard_coe_finset] at he0; omega
        rw [hbot, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hemp : (deleteVertsEdges ((⊥ : SimpleGraph (Fin N)) \ ⊥) ∅).neighborFinset v = ∅ := by
          ext w; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.notMem_empty, iff_false]
          intro h; exact h.1.1
        rw [hemp]; simp
      · have hle : (deleteVertsEdges (H \ ⊥) ∅).edgeSet.ncard ≤ H.edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (fun _ _ h => h.1.1)) (Set.toFinite _)
        rw [Finset.card_empty]; omega
    · -- `H` has at least one edge → pick a maximum-length injective path `f : Fin (k + 1) ↪ Fin N`!
      have hne_E : H.edgeFinset.Nonempty := by
        rw [← H.coe_edgeFinset, Set.ncard_coe_finset] at he0
        exact Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := hne_E
      have hex1 : ∃ f : Fin 2 ↪ Fin N, ∀ i : Fin 1, H.Adj (f i.castSucc) (f i.succ) := by
        induction e₀ using Sym2.ind with | _ x y =>
        have hxy : H.Adj x y := mem_edgeFinset.mp he₀
        have hne : x ≠ y := H.ne_of_adj hxy
        refine ⟨⟨fun i => if i.val = 0 then x else y, fun i₁ i₂ hEq => by
          fin_cases i₁ <;> fin_cases i₂ <;> simp_all⟩, fun i => by fin_cases i; exact hxy⟩
      let P : ℕ → Prop := fun k =>
        ∃ f : Fin (k + 1) ↪ Fin N, ∀ i : Fin k, H.Adj (f i.castSucc) (f i.succ)
      have hP1 : P 1 := hex1
      have hP_le : ∀ k, P k → k ≤ N := fun k ⟨f, _⟩ => by
        have := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at this; omega
      set k := Nat.findGreatest P N
      have hk1 : 1 ≤ k := Nat.le_findGreatest (hP_le 1 hP1) hP1
      have hPk : P k := Nat.findGreatest_spec (show 1 ≤ N from hP_le 1 hP1) hP1
      have hk_max : ¬ P (k + 1) := fun h => by
        have hle := Nat.le_findGreatest (hP_le (k + 1) h) h
        omega
      obtain ⟨f, hf_adj⟩ := hPk
      obtain ⟨hC_closed, hC_edges⟩ := deg_le_two_max_path_component hdegH hk1 f hf_adj hk_max
      set C := (Finset.univ : Finset (Fin (k + 1))).image f
      set H_C := inducedOn H C
      set H' := deleteVertsEdges H C
      -- `H` is the edge-disjoint union of `H_C` and `H'`.
      have hsplit_adj : ∀ x y, H.Adj x y ↔ H_C.Adj x y ∨ H'.Adj x y := fun x y => by
        constructor
        · intro hxy
          by_cases hx : x ∈ C
          · exact Or.inl ⟨hx, hC_closed x hx y hxy, hxy⟩
          · have hy : y ∉ C := fun hy => hx (hC_closed y hy x hxy.symm)
            exact Or.inr ⟨hxy, hx, hy⟩
        · rintro (h1 | h2); exact h1.2.2; exact h2.1
      have hdisj_E : Disjoint H_C.edgeFinset H'.edgeFinset := by
        rw [Finset.disjoint_left]; intro e he1 he2
        induction e using Sym2.ind with | _ x y =>
        exact (mem_edgeFinset.mp he2).2.1 (mem_edgeFinset.mp he1).1
      have hunion_E : H_C.edgeFinset ∪ H'.edgeFinset = H.edgeFinset := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [Finset.mem_union, mem_edgeFinset]; exact (hsplit_adj x y).symm
      have he_split : H_C.edgeSet.ncard + H'.edgeSet.ncard = H.edgeSet.ncard := by
        have hc := Finset.card_union_of_disjoint hdisj_E
        rw [hunion_E] at hc
        rw [← H_C.coe_edgeFinset, ← H'.coe_edgeFinset, ← H.coe_edgeFinset,
            Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact hc.symm
      -- Exact edge count of `H_C`: `k` if path, `k + 1` if cycle!
      let pathE : Finset (Sym2 (Fin N)) :=
        (Finset.univ : Finset (Fin k)).image (fun i => s(f i.castSucc, f i.succ))
      have hpathE_card : pathE.card = k := by
        rw [Finset.card_image_of_injective _ (f := fun i : Fin k => s(f i.castSucc, f i.succ)) (fun i₁ i₂ hEq => by
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv := congrArg Fin.val (f.injective h1); simp only [Fin.val_castSucc] at hv; exact Fin.ext hv
          · have hv1 := congrArg Fin.val (f.injective h1)
            have hv2 := congrArg Fin.val (f.injective h2)
            simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega),
          Finset.card_univ, Fintype.card_fin]
      have hcyc_not_in : k ≥ 2 → s(f ⟨0, by omega⟩, f ⟨k, by omega⟩) ∉ pathE := fun hk2 hmem => by
        rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val (f.injective h1); have hv2 := congrArg Fin.val (f.injective h2)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val (f.injective h1); have hv2 := congrArg Fin.val (f.injective h2)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
      have hHC_edges_eq : H_C.edgeFinset =
          if H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k
          then insert (s(f ⟨0, by omega⟩, f ⟨k, by omega⟩)) pathE
          else pathE := by
        ext e; induction e using Sym2.ind with | _ x y =>
        constructor
        · intro he
          obtain ⟨hxC, hyC, hxy⟩ := mem_edgeFinset.mp he
          rcases Finset.mem_image.mp hxC with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hyC with ⟨j, _, rfl⟩
          have hcase := hC_edges i j hxy
          have hpath_mem : ∀ r : Fin k, s(f r.castSucc, f r.succ) ∈ pathE := fun r =>
            Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
          split_ifs with hcyc
          · rcases hcase with h1 | h2 | ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
            · refine Finset.mem_insert_of_mem ?_
              have hlt : i.val < k := by omega
              have he1 : f i = f (⟨i.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f j = f (⟨i.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]; exact hpath_mem ⟨i.val, hlt⟩
            · refine Finset.mem_insert_of_mem ?_
              have hlt : j.val < k := by omega
              have he1 : f j = f (⟨j.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f i = f (⟨j.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [Sym2.eq_swap, he1, he2]; exact hpath_mem ⟨j.val, hlt⟩
            · have hi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
              have hj : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
              rw [hi, hj]; exact Finset.mem_insert_self ..
            · have hi : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
              have hj : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext hj0)
              rw [hi, hj, Sym2.eq_swap]; exact Finset.mem_insert_self ..
          · rcases hcase with h1 | h2 | ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
            · have hlt : i.val < k := by omega
              have he1 : f i = f (⟨i.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f j = f (⟨i.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]; exact hpath_mem ⟨i.val, hlt⟩
            · have hlt : j.val < k := by omega
              have he1 : f j = f (⟨j.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f i = f (⟨j.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [Sym2.eq_swap, he1, he2]; exact hpath_mem ⟨j.val, hlt⟩
            · have hi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
              have hj : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
              rw [hi, hj] at hxy ⊢
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨hxy, by omega⟩
              have he1 : f ⟨0, by omega⟩ = f (⟨0, hk1⟩ : Fin k).castSucc := rfl
              have he2 : f ⟨k, by omega⟩ = f (⟨0, hk1⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]; exact hpath_mem ⟨0, hk1⟩
            · have hi : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
              have hj : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext hj0)
              rw [hi, hj] at hxy ⊢
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨hxy.symm, by omega⟩
              have he1 : f ⟨0, by omega⟩ = f (⟨0, hk1⟩ : Fin k).castSucc := rfl
              have he2 : f ⟨k, by omega⟩ = f (⟨0, hk1⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [Sym2.eq_swap, he1, he2]; exact hpath_mem ⟨0, hk1⟩
        · intro he
          have hmem_path : ∀ e' ∈ pathE, e' ∈ H_C.edgeFinset := fun e' he' => by
            rcases Finset.mem_image.mp he' with ⟨r, _, hEq⟩
            rw [← hEq]
            exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hf_adj r⟩
          split_ifs at he with hcyc
          · rcases Finset.mem_insert.mp he with hEq | hp
            · rw [hEq]
              exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
                Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hcyc.1⟩
            · exact hmem_path _ hp
          · exact hmem_path _ he
      have hHC_card : H_C.edgeSet.ncard =
          if H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k then k + 1 else k := by
        rw [← H_C.coe_edgeFinset, Set.ncard_coe_finset, hHC_edges_eq]
        split_ifs with hcyc
        · rw [Finset.card_insert_of_notMem (hcyc_not_in hcyc.2), hpathE_card]
        · exact hpathE_card
      have hHC_pos : 1 ≤ H_C.edgeSet.ncard := by rw [hHC_card]; split_ifs <;> omega
      -- Construct `M_C ≤ H_C` (even-index path edges) and `W_C ⊆ C` (`{f k}` only if odd cycle)!
      let evenIdx : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => i.val % 2 = 0)
      let M_C : SimpleGraph (Fin N) :=
        { Adj := fun x y => ∃ i ∈ evenIdx,
            (x = f i.castSucc ∧ y = f i.succ) ∨ (x = f i.succ ∧ y = f i.castSucc)
          symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
          loopless := ⟨fun x ⟨i, _, h⟩ => by
            rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
            · have := congrArg Fin.val (f.injective h2); simp at this
            · have := congrArg Fin.val (f.injective h2); simp at this⟩ }
      have hMC_le : M_C ≤ H_C := by
        rintro x y ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hf_adj i⟩
        · exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, (hf_adj i).symm⟩
      have hMC_deg : ∀ v : Fin N, M_C.degree v ≤ 1 := fun v => by
        rw [← M_C.card_neighborFinset_eq_degree]
        refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
        rw [mem_neighborFinset] at hw₁ hw₂
        rcases hw₁ with ⟨i₁, hi₁, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ <;>
        rcases hw₂ with ⟨i₂, hi₂, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩
        · have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_castSucc] at hv
          congr 1; exact Fin.ext (by simp; omega)
        · have he1 := (Finset.mem_filter.mp hi₁).2; have he2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        · have he1 := (Finset.mem_filter.mp hi₁).2; have he2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        · have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_succ] at hv
          congr 1; exact Fin.ext (by simp; omega)
      let W_C : Finset (Fin N) :=
        if H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k ∧ k % 2 = 0
        then {f ⟨k, by omega⟩} else ∅
      have hWC_sub : W_C ⊆ C := by
        dsimp only [W_C]; split_ifs
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exact Finset.empty_subset _
      set R_C := deleteVertsEdges (H_C \ M_C) W_C
      -- Every edge of `R_C` is either an odd-index path edge `s(f i, f (i+1))` (with `i+1 < k` if `f k ∈ W_C`),
      -- or the cycle closing edge `s(f 0, f k)` when `k` is odd!
      have hRC_adj_char : ∀ i j : Fin (k + 1), R_C.Adj (f i) (f j) →
          (i.val + 1 = j.val ∧ i.val % 2 = 1) ∨
          (j.val + 1 = i.val ∧ j.val % 2 = 1) ∨
          (i.val = 0 ∧ j.val = k ∧ k % 2 = 1) ∨
          (i.val = k ∧ j.val = 0 ∧ k % 2 = 1) := by
        intro i j ⟨⟨⟨_, _, hxy⟩, hnotM⟩, hiW, hjW⟩
        rcases hC_edges i j hxy with h1 | h2 | ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
        · by_cases hp : i.val % 2 = 0
          · exfalso; apply hnotM
            refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Or.inl ⟨rfl, ?_⟩⟩
            congr 1; exact Fin.ext (by simp; omega)
          · exact Or.inl ⟨h1, by omega⟩
        · by_cases hp : j.val % 2 = 0
          · exfalso; apply hnotM
            refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Or.inr ⟨?_, rfl⟩⟩
            congr 1; exact Fin.ext (by simp; omega)
          · exact Or.inr (Or.inl ⟨h2, by omega⟩)
        · by_cases hk2 : 2 ≤ k
          · by_cases hke : k % 2 = 0
            · exfalso; apply hjW; dsimp only [W_C]
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                have hfi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
                have hfj : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
                rwa [hfi, hfj] at hxy
              rw [if_pos ⟨h0k, hk2, hke⟩, Finset.mem_singleton]
              congr 1; exact Fin.ext hjk
            · exact Or.inr (Or.inr (Or.inl ⟨hi0, hjk, by omega⟩))
          · exfalso; apply hnotM
            refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
            · congr 1; exact Fin.ext hi0
            · congr 1; exact Fin.ext (by simp; omega)
        · by_cases hk2 : 2 ≤ k
          · by_cases hke : k % 2 = 0
            · exfalso; apply hiW; dsimp only [W_C]
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                have hfi : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
                have hfj : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext hj0)
                rw [hfi, hfj] at hxy; exact hxy.symm
              rw [if_pos ⟨h0k, hk2, hke⟩, Finset.mem_singleton]
              congr 1; exact Fin.ext hik
            · exact Or.inr (Or.inr (Or.inr ⟨hik, hj0, by omega⟩))
          · exfalso; apply hnotM
            refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
            · congr 1; exact Fin.ext (by simp; omega)
            · congr 1; exact Fin.ext hj0
      have hRC_deg : ∀ v : Fin N, R_C.degree v ≤ 1 := fun v => by
        rw [← R_C.card_neighborFinset_eq_degree]
        refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
        have h1 : R_C.Adj v w₁ := (mem_neighborFinset ..).mp hw₁
        have h2 : R_C.Adj v w₂ := (mem_neighborFinset ..).mp hw₂
        rcases Finset.mem_image.mp h1.1.1.1 with ⟨i, _, hvi⟩
        rcases Finset.mem_image.mp h1.1.1.2.1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp h2.1.1.2.1 with ⟨j₂, _, rfl⟩
        rw [← hvi] at h1 h2
        have hc1 := hRC_adj_char i j₁ h1
        have hc2 := hRC_adj_char i j₂ h2
        congr 1; exact Fin.ext (by rcases hc1 with h | h | h | h <;> rcases hc2 with h' | h' | h' | h' <;> omega)
      -- Count edges of `R_C`: `3 * W_C.card + 2 * R_C.edgeSet.ncard ≤ H_C.edgeSet.ncard`!
      have hRC_bound : 3 * W_C.card + 2 * R_C.edgeSet.ncard ≤ H_C.edgeSet.ncard := by
        let oddIdx : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => i.val % 2 = 1)
        have hodd_card : oddIdx.card = k / 2 := by
          have hbij : oddIdx = (Finset.range (k / 2)).attach.image (fun j => ⟨2 * j.1 + 1, by
              have := Finset.mem_range.mp j.2; omega⟩) := by
            ext i; simp only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro hodd
              exact ⟨i.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
            · rintro ⟨j, _, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective _ (f := fun j : {x // x ∈ Finset.range (k / 2)} =>
            (⟨2 * j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin k)) (fun j₁ j₂ h => by
            have hv := congrArg Fin.val h; dsimp only at hv; exact Subtype.ext (by omega)),
            Finset.card_attach, Finset.card_range]
        by_cases hcyc : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k
        · rw [hHC_card, if_pos hcyc]
          by_cases hke : k % 2 = 0
          · have hWC1 : W_C.card = 1 := by dsimp only [W_C]; rw [if_pos ⟨hcyc.1, hcyc.2, hke⟩, Finset.card_singleton]
            let oddDrop := oddIdx.erase ⟨k - 1, by omega⟩
            have hmem_km1 : (⟨k - 1, by omega⟩ : Fin k) ∈ oddIdx :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
            have hdrop_card : oddDrop.card = k / 2 - 1 := by
              rw [Finset.card_erase_of_mem hmem_km1, hodd_card]
            have hsub : R_C.edgeFinset ⊆ oddDrop.image (fun i => s(f i.castSucc, f i.succ)) := by
              intro e he; induction e using Sym2.ind with | _ x y =>
              have hadj := mem_edgeFinset.mp he
              rcases Finset.mem_image.mp hadj.1.1.1 with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hadj.1.1.2.1 with ⟨j, _, rfl⟩
              have hfk_in : f ⟨k, by omega⟩ ∈ W_C := by
                dsimp only [W_C]; rw [if_pos ⟨hcyc.1, hcyc.2, hke⟩]; exact Finset.mem_singleton_self _
              have hi_nek : i.val ≠ k := fun h => hadj.2.1 (by
                have hEq : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext h)
                rwa [hEq])
              have hj_nek : j.val ≠ k := fun h => hadj.2.2 (by
                have hEq : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext h)
                rwa [hEq])
              rcases hRC_adj_char i j hadj with ⟨h1, hodd⟩ | ⟨h2, hodd⟩ | ⟨_, _, hodd⟩ | ⟨_, _, hodd⟩
              · refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr
                  ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩, ?_⟩
                have he1 : f (⟨i.val, by omega⟩ : Fin k).castSucc = f i := rfl
                have he2 : f (⟨i.val, by omega⟩ : Fin k).succ = f j := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2]
              · refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
                  ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩, ?_⟩
                have he1 : f (⟨j.val, by omega⟩ : Fin k).castSucc = f j := rfl
                have he2 : f (⟨j.val, by omega⟩ : Fin k).succ = f i := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2, Sym2.eq_swap]
              · omega
              · omega
            have hc := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hdrop_card))
            rw [← R_C.coe_edgeFinset, Set.ncard_coe_finset]; omega
          · have hWC0 : W_C.card = 0 := by dsimp only [W_C]; rw [if_neg (by omega), Finset.card_empty]
            have hsub : R_C.edgeFinset ⊆ insert (s(f ⟨0, by omega⟩, f ⟨k, by omega⟩))
                (oddIdx.image (fun i => s(f i.castSucc, f i.succ))) := by
              intro e he; induction e using Sym2.ind with | _ x y =>
              have hadj := mem_edgeFinset.mp he
              rcases Finset.mem_image.mp hadj.1.1.1 with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hadj.1.1.2.1 with ⟨j, _, rfl⟩
              rcases hRC_adj_char i j hadj with ⟨h1, hodd⟩ | ⟨h2, hodd⟩ | ⟨hi0, hjk, _⟩ | ⟨hik, hj0, _⟩
              · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩)
                have he1 : f (⟨i.val, by omega⟩ : Fin k).castSucc = f i := rfl
                have he2 : f (⟨i.val, by omega⟩ : Fin k).succ = f j := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2]
              · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩)
                have he1 : f (⟨j.val, by omega⟩ : Fin k).castSucc = f j := rfl
                have he2 : f (⟨j.val, by omega⟩ : Fin k).succ = f i := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2, Sym2.eq_swap]
              · rw [congrArg f (Fin.ext hi0 : i = ⟨0, by omega⟩), congrArg f (Fin.ext hjk : j = ⟨k, by omega⟩)]
                exact Finset.mem_insert_self ..
              · rw [congrArg f (Fin.ext hik : i = ⟨k, by omega⟩), congrArg f (Fin.ext hj0 : j = ⟨0, by omega⟩),
                    Sym2.eq_swap]
                exact Finset.mem_insert_self ..
            have hc := le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_insert_le ..) (Nat.add_le_add_right (le_trans Finset.card_image_le (le_of_eq hodd_card)) 1))
            rw [← R_C.coe_edgeFinset, Set.ncard_coe_finset]; omega
        · rw [hHC_card, if_neg hcyc]
          have hWC0 : W_C.card = 0 := by
            dsimp only [W_C]; rw [if_neg (fun h => hcyc ⟨h.1, h.2.1⟩), Finset.card_empty]
          have hsub : R_C.edgeFinset ⊆ oddIdx.image (fun i => s(f i.castSucc, f i.succ)) := by
            intro e he; induction e using Sym2.ind with | _ x y =>
            have hadj := mem_edgeFinset.mp he
            rcases Finset.mem_image.mp hadj.1.1.1 with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hadj.1.1.2.1 with ⟨j, _, rfl⟩
            rcases hRC_adj_char i j hadj with ⟨h1, hodd⟩ | ⟨h2, hodd⟩ | ⟨hi0, hjk, _⟩ | ⟨hik, hj0, _⟩
            · refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩
              have he1 : f (⟨i.val, by omega⟩ : Fin k).castSucc = f i := rfl
              have he2 : f (⟨i.val, by omega⟩ : Fin k).succ = f j := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]
            · refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩
              have he1 : f (⟨j.val, by omega⟩ : Fin k).castSucc = f j := rfl
              have he2 : f (⟨j.val, by omega⟩ : Fin k).succ = f i := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2, Sym2.eq_swap]
            · exfalso
              have hxy := hadj.1.1.2.2
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                rwa [congrArg f (Fin.ext hi0 : i = ⟨0, by omega⟩),
                     congrArg f (Fin.ext hjk : j = ⟨k, by omega⟩)] at hxy
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨h0k, by omega⟩
              apply hadj.1.2
              refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
              · exact congrArg f (Fin.ext hi0)
              · exact congrArg f (Fin.ext (by simp; omega))
            · exfalso
              have hxy := hadj.1.1.2.2
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                rw [congrArg f (Fin.ext hik : i = ⟨k, by omega⟩),
                    congrArg f (Fin.ext hj0 : j = ⟨0, by omega⟩)] at hxy
                exact hxy.symm
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨h0k, by omega⟩
              apply hadj.1.2
              refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
              · exact congrArg f (Fin.ext (by simp; omega))
              · exact congrArg f (Fin.ext hj0)
          have hc := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hodd_card))
          rw [← R_C.coe_edgeFinset, Set.ncard_coe_finset]; omega
      -- Recurse on `H' = deleteVertsEdges H C` (`e(H') < e(H)`), disjoint from `C`!
      have hH'_deg : ∀ v : Fin N, H'.degree v ≤ 2 := fun v =>
        le_trans (degree_le_of_le (v := v) (deleteVertsEdges_le H C)) (hdegH v)
      obtain ⟨M', hM'le, hM'deg, W₁', hW₁'deg, hW₁'bd⟩ :=
        ih H'.edgeSet.ncard (by omega) H' rfl hH'_deg
      set W₁'' := W₁' \ C
      have hR'_eq : deleteVertsEdges (H' \ M') W₁'' = deleteVertsEdges (H' \ M') W₁' := by
        ext x y; simp only [deleteVertsEdges, sdiff_adj, W₁'', Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, fun hx => h2 ⟨hx, h1.1.2.1⟩, fun hy => h3 ⟨hy, h1.1.2.2⟩⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun hx => h2 hx.1, fun hy => h3 hy.1⟩
      set M := M_C ⊔ M'
      set W₁ := W_C ∪ W₁''
      have hM_le : M ≤ H := sup_le (fun _ _ h => (hMC_le h).2.2) (fun _ _ h => (hM'le h).1)
      have hM_deg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
        by_cases hv : v ∈ C
        · have heq : M.neighborFinset v = M_C.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.elim id (fun h' => absurd hv (hM'le h').2.1), Or.inl⟩
          rw [← M.card_neighborFinset_eq_degree, heq, M_C.card_neighborFinset_eq_degree]; exact hMC_deg v
        · have heq : M.neighborFinset v = M'.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.elim (fun h' => absurd (hMC_le h').1 hv) id, Or.inr⟩
          rw [← M.card_neighborFinset_eq_degree, heq, M'.card_neighborFinset_eq_degree]; exact hM'deg v
      set R' := deleteVertsEdges (H' \ M') W₁''
      have hR_eq : deleteVertsEdges (H \ M) W₁ = R_C ⊔ R' := by
        ext x y
        change ((H.Adj x y ∧ ¬ (M_C.Adj x y ∨ M'.Adj x y)) ∧ x ∉ W_C ∪ W₁'' ∧ y ∉ W_C ∪ W₁'') ↔
          (((H_C.Adj x y ∧ ¬ M_C.Adj x y) ∧ x ∉ W_C ∧ y ∉ W_C) ∨
           ((H'.Adj x y ∧ ¬ M'.Adj x y) ∧ x ∉ W₁'' ∧ y ∉ W₁''))
        simp only [Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨hHxy, hnotMC, hnotM'⟩, ⟨hxWC, hxW'⟩, ⟨hyWC, hyW'⟩⟩
          rcases (hsplit_adj x y).mp hHxy with hCxy | hH'xy
          · exact Or.inl ⟨⟨hCxy, hnotMC⟩, hxWC, hyWC⟩
          · exact Or.inr ⟨⟨hH'xy, hnotM'⟩, hxW', hyW'⟩
        · rintro (⟨⟨hCxy, hnotMC⟩, hxWC, hyWC⟩ | ⟨⟨hH'xy, hnotM'⟩, hxW', hyW'⟩)
          · refine ⟨⟨hCxy.2.2, hnotMC, fun h' => (hM'le h').2.1 hCxy.1⟩,
              ⟨hxWC, fun h => (Finset.mem_sdiff.mp h).2 hCxy.1⟩,
              ⟨hyWC, fun h => (Finset.mem_sdiff.mp h).2 hCxy.2.1⟩⟩
          · refine ⟨⟨hH'xy.1, fun h' => hH'xy.2.1 (hMC_le h').1, hnotM'⟩,
              ⟨fun h => hH'xy.2.1 (hWC_sub h), hxW'⟩,
              ⟨fun h => hH'xy.2.2 (hWC_sub h), hyW'⟩⟩
      have hR_deg : ∀ v : Fin N, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1 := fun v => by
        rw [← (deleteVertsEdges (H \ M) W₁).card_neighborFinset_eq_degree]
        by_cases hv : v ∈ C
        · have heq : (deleteVertsEdges (H \ M) W₁).neighborFinset v = R_C.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hR_eq]
            exact ⟨fun h => h.elim id (fun h' => absurd hv h'.1.1.2.1), Or.inl⟩
          rw [heq, R_C.card_neighborFinset_eq_degree]; exact hRC_deg v
        · have heq : (deleteVertsEdges (H \ M) W₁).neighborFinset v = R'.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hR_eq]
            exact ⟨fun h => h.elim (fun h' => absurd h'.1.1.1 hv) id, Or.inr⟩
          rw [heq, R'.card_neighborFinset_eq_degree, hR'_eq]; exact hW₁'deg v
      have hR_edges : (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ R_C.edgeSet.ncard + R'.edgeSet.ncard := by
        rw [← (deleteVertsEdges (H \ M) W₁).coe_edgeFinset, Set.ncard_coe_finset,
            ← R_C.coe_edgeFinset, Set.ncard_coe_finset, ← R'.coe_edgeFinset, Set.ncard_coe_finset]
        have hsub : (deleteVertsEdges (H \ M) W₁).edgeFinset ⊆ R_C.edgeFinset ∪ R'.edgeFinset := by
          intro e he; induction e using Sym2.ind with | _ x y =>
          rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
          have h1 := mem_edgeFinset.mp he; rw [hR_eq] at h1; exact h1
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hW_card : W₁.card ≤ W_C.card + W₁'.card :=
        le_trans (Finset.card_union_le ..) (Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _)
      rw [hR'_eq] at hR_edges
      refine ⟨M, hM_le, fun v => by convert hM_deg v, W₁, fun v => by convert hR_deg v, ?_⟩
      linarith only [hRC_bound, hW₁'bd, he_split, hR_edges, hW_card]

/-- Helper: if `Arrows G (starForestL a) (starForestL b)`, `2 ≤ b[0]`, and `M ≤ G` has `Δ(M) ≤ 1`,
then `starForestL a ⊑ G \ M`. -/
lemma copy_left_sdiff_matching {N : ℕ} {G M : SimpleGraph (Fin N)}
    (hM_deg : ∀ v : Fin N, M.degree v ≤ 1)
    {a b : List ℕ} (hb : IsValidSeq b) (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    starForestL a ⊑ G \ M := by
  rcases hArr (G \ M) (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
  · exact hred
  · exfalso
    have hG_sdiff : G \ (G \ M) ≤ M := fun x y ⟨hGxy, hnot⟩ => by
      by_contra hnotM; exact hnot ⟨hGxy, hnotM⟩
    let i0 : Fin b.length := ⟨0, isValidSeq_length_pos hb⟩
    have hsub : (Finset.univ : Finset (Fin b[i0])).image (fun l : Fin b[i0] => cB ⟨i0, l.succ⟩) ⊆
        M.neighborFinset (cB ⟨i0, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr (hG_sdiff (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i0 l)))
    have hinj : Function.Injective (fun l : Fin b[i0] => cB ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        M.card_neighborFinset_eq_degree] at hc
    have := hM_deg (cB ⟨i0, 0⟩); change b[0]'(isValidSeq_length_pos hb) ≤ _ at hc; omega

/-- **Tight `a_top` Matching-Split Bounds**:
For `H_2 = deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U` with `Δ(H_2) ≤ 2`:
1. `2 * a.length + (if X = ∅ ∧ U = ∅ then D - 1 else 0) ≤ K_star.card + 2 * X.card + 2 * U.card + 2 * tauK H_2 1`,
2. `2 * a.length + countGe a 2 + (if X = ∅ ∧ U = ∅ then D - 2 else 0) ≤ K_star.card + 3 * X.card + 3 * U.card + H_2.edgeSet.ncard`. -/
theorem a_top_deg2_matching_split_bounds {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (2 * a.length + (if X = ∅ ∧ U = ∅ then D - 1 else 0) ≤
      K_star.card + 2 * X.card + 2 * U.card + 2 * tauK H_2 1) ∧
    (2 * a.length + countGe a 2 + (if X = ∅ ∧ U = ∅ then D - 2 else 0) ≤
      K_star.card + 3 * X.card + 3 * U.card + H_2.edgeSet.ncard) := by
  intro H_2
  -- Helper: when `X = ∅ ∧ U = ∅`, for ANY copy `c` of `starForestL a` in a subgraph of `G`,
  -- `c ⟨0, 0⟩ ∈ K_star` and at least `D - 1` vertices of star `0` lie in `K_star`!
  have hstar0_K : ∀ (R : SimpleGraph (Fin N)), R ≤ G → ∀ (c : (starForestL a).Copy R),
      X = ∅ ∧ U = ∅ →
      let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
      let starV0 := (Finset.univ : Finset (Fin (a[i0] + 1))).image (fun k => c ⟨i0, k⟩)
      c ⟨i0, 0⟩ ∈ K_star ∧ D - 1 ≤ (starV0 ∩ K_star).card := by
    intro R hRG c ⟨hX0, hU0⟩ i0 starV0
    have hH2_eq : H_2 = delIntEdges G K_star := by
      ext x y; simp [H_2, deleteVertsEdges, hX0, hU0]
    have hdeg_del : ∀ v : Fin N, (delIntEdges G K_star).degree v ≤ 2 := fun v => by
      have h1 : H_2.degree v ≤ 2 := hH2_deg2 v
      rw [hH2_eq] at h1; exact h1
    have hc0K : c ⟨i0, 0⟩ ∈ K_star := by
      by_contra hnotK
      have hsub : (Finset.univ : Finset (Fin a[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆
          (delIntEdges G K_star).neighborFinset (c ⟨i0, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hGadj := hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l))
        exact (mem_neighborFinset ..).mpr ⟨hGadj, fun h => hnotK h.1⟩
      have hinj : Function.Injective (fun l : Fin a[i0] => c ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          (delIntEdges G K_star).card_neighborFinset_eq_degree] at hc
      have := hdeg_del (c ⟨i0, 0⟩); change a[0]'(isValidSeq_length_pos ha) ≤ _ at hc; omega
    refine ⟨hc0K, ?_⟩
    let L_out := (Finset.univ : Finset (Fin a[i0])).filter (fun l => c ⟨i0, l.succ⟩ ∉ K_star)
    let L_in := (Finset.univ : Finset (Fin a[i0])) \ L_out
    have hLout_le : L_out.card ≤ 2 := by
      have hsub : L_out.image (fun l => c ⟨i0, l.succ⟩) ⊆ (delIntEdges G K_star).neighborFinset (c ⟨i0, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hGadj := hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l))
        exact (mem_neighborFinset ..).mpr ⟨hGadj, fun h => (Finset.mem_filter.mp hl).2 h.2.1⟩
      have hinj : Function.Injective (fun l : Fin a[i0] => c ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, (delIntEdges G K_star).card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hdeg_del (c ⟨i0, 0⟩))
    have hsubK : insert (c ⟨i0, 0⟩) (L_in.image (fun l => c ⟨i0, l.succ⟩)) ⊆ starV0 ∩ K_star := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
        have hlK : c ⟨i0, l.succ⟩ ∈ K_star := by
          by_contra hnot; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
    have hnot0 : c ⟨i0, 0⟩ ∉ L_in.image (fun l => c ⟨i0, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hinj : Function.Injective (fun l : Fin a[i0] => c ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsubK
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_out)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    change L_in.card + L_out.card = a[0]'(isValidSeq_length_pos ha) at hpart
    omega
  constructor
  · -- Part 1: Take `W` with `|W| = tauK H_2 1` and `Δ(H_2 - W) ≤ 1`, set `M := deleteVertsEdges H_2 W`!
    have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_2 W) 1 0}.Nonempty := by
      refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hemp : (deleteVertsEdges H_2 Finset.univ).neighborFinset v = ∅ := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; simp [deleteVertsEdges]
      rw [hemp]; simp
    obtain ⟨W, hW_card, hW_col⟩ := Nat.sInf_mem htau_ne
    change W.card = tauK H_2 1 at hW_card
    set M := deleteVertsEdges H_2 W
    have hM_deg : ∀ v : Fin N, M.degree v ≤ 1 := (hasABColoring_zero_iff M 1).mp hW_col
    obtain ⟨cA⟩ := copy_left_sdiff_matching hM_deg hb hb2 hArr
    set S := X ∪ U ∪ W
    let starV : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun w hw1 hw2 => by
        rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
    let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
    let s_i : Fin a.length → ℕ := fun i => (starV i ∩ S).card
    have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hsum_S : ∑ i : Fin a.length, s_i i ≤ S.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    -- Every edge of `G \ M` is either inside `K_star` or touches `S`!
    have hcov : ∀ x y, (G \ M).Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S := fun x y ⟨hGxy, hnotM⟩ => by
      by_contra hno; push Not at hno
      rcases hno with ⟨hnotK, hxS, hyS⟩
      simp only [S, Finset.mem_union, not_or] at hxS hyS
      exact hnotM ⟨⟨⟨(delIntEdges_adj ..).mpr ⟨hGxy, fun h => hnotK h.1 h.2⟩, hxS.1.1, hyS.1.1⟩, hxS.1.2, hyS.1.2⟩, hxS.2, hyS.2⟩
    have hpt : ∀ i : Fin a.length,
        2 + (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 1 else 0) ≤ k_i i + 2 * s_i i := by
      intro i
      by_cases hsi0 : s_i i = 0
      · have hnotS : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S := fun k hk => by
          have hpos : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        have hallK : starV i ⊆ K_star := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
          refine Fin.cases ?_ (fun l => ?_) k
          · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
            have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
            rcases hcov _ _ hadj with ⟨h1, _⟩ | h0 | hl
            · exact h1
            · exact absurd h0 (hnotS 0)
            · exact absurd hl (hnotS l0.succ)
          · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            rcases hcov _ _ hadj with ⟨_, h2⟩ | h0 | hl
            · exact h2
            · exact absurd h0 (hnotS 0)
            · exact absurd hl (hnotS l.succ)
        have hki_eq : k_i i = a[i] + 1 := by
          dsimp only [k_i]; rw [Finset.inter_eq_left.mpr hallK]; dsimp only [starV]
          rw [Finset.card_image_of_injective _ (f := fun k : Fin (a[i] + 1) => cA ⟨i, k⟩)
                (fun k₁ k₂ h => eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2),
              Finset.card_univ, Fintype.card_fin]
        have hai_pos := isValidSeq_pos ha i
        split_ifs with h0
        · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
          rw [hi0] at hki_eq; change k_i _ = a[0]'(isValidSeq_length_pos ha) + 1 at hki_eq
          rw [← hi0] at hki_eq; omega
        · omega
      · split_ifs with h0
        · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
          have hst := (hstar0_K (G \ M) (fun _ _ h => h.1) cA ⟨h0.1, h0.2.1⟩).2
          rw [← hi0] at hst; change D - 1 ≤ k_i i at hst; omega
        · omega
    have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.length))) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
    have h2s : ∑ _i : Fin a.length, 2 = 2 * a.length := by simp [mul_comm]
    have hbonus : ∑ i : Fin a.length, (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 1 else 0) =
        if X = ∅ ∧ U = ∅ then D - 1 else 0 := by
      by_cases hXU : X = ∅ ∧ U = ∅
      · rw [if_pos hXU]
        have heq : (Finset.univ : Finset (Fin a.length)).filter (fun i => X = ∅ ∧ U = ∅ ∧ i.val = 0) =
            {⟨0, isValidSeq_length_pos ha⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h.2.2, fun h => ⟨hXU.1, hXU.2, by rw [h]⟩⟩
        rw [← Finset.sum_filter, heq, Finset.sum_singleton]
      · rw [if_neg hXU]
        exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => hXU ⟨h.1, h.2.1⟩))
    rw [h2s, hbonus] at hsum_pt
    have hS_le : S.card ≤ X.card + U.card + W.card :=
      le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _)
    linarith only [hsum_pt, hsum_K, hsum_S, hS_le, hW_card]
  · -- Part 2: Apply `deg_le_two_matching_split_3W1_2eHR H_2 hH2_deg2`!
    obtain ⟨M, hM_le, hM_deg, W₁, hHR_deg1, hsplit_e⟩ := deg_le_two_matching_split_3W1_2eHR H_2 hH2_deg2
    set H_R := deleteVertsEdges (H_2 \ M) W₁
    obtain ⟨cA⟩ := copy_left_sdiff_matching hM_deg hb hb2 hArr
    set S := X ∪ U ∪ W₁
    let starV : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun w hw1 hw2 => by
        rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
    let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
    let s_i : Fin a.length → ℕ := fun i => (starV i ∩ S).card
    let e_i : Fin a.length → ℕ := fun i =>
      if s_i i = 0 then ((Finset.univ : Finset (Fin a[i])).filter
        (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card else 0
    have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hsum_S : ∑ i : Fin a.length, s_i i ≤ S.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    -- Every `e_i i` counts distinct edges of `H_R` (since stars are vertex-disjoint!), so `∑ e_i ≤ e(H_R)`!
    have hsum_e : ∑ i : Fin a.length, e_i i ≤ H_R.edgeSet.ncard := by
      let edgeSet_i : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
        if s_i i = 0 then
          ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image
            (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
        else ∅
      have hcard_ei : ∀ i : Fin a.length, e_i i = (edgeSet_i i).card := fun i => by
        dsimp only [e_i, edgeSet_i]; split_ifs
        · rw [Finset.card_image_of_injective _ (f := fun l : Fin a[i] => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
            (fun l₁ l₂ hEq => by
              rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h2)).2)
              · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cA.injective h1)).2).symm (Fin.succ_ne_zero l₂))]
        · simp
      have hdisj_e : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint edgeSet_i := by
        intro i _ j _ hij
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he1 he2
        dsimp only [edgeSet_i] at he1 he2
        split_ifs at he1 with h1
        · split_ifs at he2 with h2
          · rcases Finset.mem_image.mp he1 with ⟨l₁, _, rfl⟩
            rcases Finset.mem_image.mp he2 with ⟨l₂, _, hEq⟩
            rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
            · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
            · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
          · exact Finset.notMem_empty _ he2
        · exact Finset.notMem_empty _ he1
      have hsub_HR : Finset.univ.biUnion edgeSet_i ⊆ H_R.edgeFinset := by
        intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
        dsimp only [edgeSet_i] at hei; split_ifs at hei
        · rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
          exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
        · exact absurd hei (Finset.notMem_empty _)
      calc ∑ i : Fin a.length, e_i i = ∑ i : Fin a.length, (edgeSet_i i).card := Finset.sum_congr rfl (fun i _ => hcard_ei i)
        _ = (Finset.univ.biUnion edgeSet_i).card := (Finset.card_biUnion hdisj_e).symm
        _ ≤ H_R.edgeFinset.card := Finset.card_le_card hsub_HR
        _ = H_R.edgeSet.ncard := by rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    have hcov : ∀ x y, (G \ M).Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ H_R.Adj x y := by
      intro x y ⟨hGxy, hnotM⟩
      by_contra hno; push Not at hno
      rcases hno with ⟨hnotK, hxS, hyS, hnotHR⟩
      simp only [S, Finset.mem_union, not_or] at hxS hyS
      exact hnotHR ⟨⟨⟨⟨(delIntEdges_adj ..).mpr ⟨hGxy, fun h => hnotK h.1 h.2⟩, hxS.1.1, hyS.1.1⟩, hxS.1.2, hyS.1.2⟩, hnotM⟩, hxS.2, hyS.2⟩
    have hpt : ∀ i : Fin a.length,
        2 + (if 2 ≤ a[i] then 1 else 0) + (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 2 else 0) ≤
          k_i i + 3 * s_i i + 2 * e_i i := by
      intro i
      have hai_pos := isValidSeq_pos ha i
      by_cases hsi0 : s_i i = 0
      · have hnotS : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S := fun k hk => by
          have hpos : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        have hei_eq : e_i i = ((Finset.univ : Finset (Fin a[i])).filter
            (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card := if_pos hsi0
        -- Since `Δ(H_R) ≤ 1`, `e_i i ≤ 1`!
        have hei_le1 : e_i i ≤ 1 := by
          rw [hei_eq]
          have hsub : ((Finset.univ : Finset (Fin a[i])).filter
              (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image (fun l => cA ⟨i, l.succ⟩) ⊆
              H_R.neighborFinset (cA ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
            exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg1 _)
        by_cases hei0 : e_i i = 0
        · -- No edge of star `i` is in `H_R` or hits `S` → ALL `a[i] + 1` vertices lie in `K_star`!
          have hallK : starV i ⊆ K_star := fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
            refine Fin.cases ?_ (fun l => ?_) k
            · let l0 : Fin a[i] := ⟨0, hai_pos⟩
              have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
              rcases hcov _ _ hadj with ⟨h1, _⟩ | h0 | hl | hHR
              · exact h1
              · exact absurd h0 (hnotS 0)
              · exact absurd hl (hnotS l0.succ)
              · exfalso
                have hpos : 1 ≤ e_i i := by
                  rw [hei_eq]; exact Finset.card_pos.mpr ⟨l0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHR⟩⟩
                omega
            · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
              rcases hcov _ _ hadj with ⟨_, h2⟩ | h0 | hl | hHR
              · exact h2
              · exact absurd h0 (hnotS 0)
              · exact absurd hl (hnotS l.succ)
              · exfalso
                have hpos : 1 ≤ e_i i := by
                  rw [hei_eq]; exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHR⟩⟩
                omega
          have hki_eq : k_i i = a[i] + 1 := by
            dsimp only [k_i]; rw [Finset.inter_eq_left.mpr hallK]; dsimp only [starV]
            rw [Finset.card_image_of_injective _ (f := fun k : Fin (a[i] + 1) => cA ⟨i, k⟩)
                  (fun k₁ k₂ h => eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2),
                Finset.card_univ, Fintype.card_fin]
          split_ifs with h2 h0 h0
          · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
            rw [hi0] at hki_eq; change k_i _ = a[0]'(isValidSeq_length_pos ha) + 1 at hki_eq
            rw [← hi0] at hki_eq; omega
          · omega
          · have : a[i] = D := by simp [h0.2.2, haD]
            omega
          · omega
        · -- `e_i i = 1`: if `a[i] ≥ 2`, at least `a[i] - 1` leaves are NOT in `H_R`, so `cA ⟨i, 0⟩ ∈ K_star` and `k_i i ≥ a[i]`!
          have hei1 : e_i i = 1 := by omega
          by_cases hge2 : 2 ≤ a[i]
          · let L_HR := (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
            let L_K := (Finset.univ : Finset (Fin a[i])) \ L_HR
            have hLHR1 : L_HR.card = 1 := by rw [← hei_eq]; exact hei1
            have hLK_card : L_K.card = a[i] - 1 := by
              have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_HR)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change L_K.card + L_HR.card = a[i] at hpart; omega
            have hLK_inK : ∀ l ∈ L_K, cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star := fun l hl => by
              have hnotHR : ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun h =>
                (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
              rcases hcov _ _ hadj with hK' | h0 | hl' | hHR
              · exact hK'
              · exact absurd h0 (hnotS 0)
              · exact absurd hl' (hnotS l.succ)
              · exact absurd hHR hnotHR
            obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < L_K.card)
            have hc0K : cA ⟨i, 0⟩ ∈ K_star := (hLK_inK l₁ hl₁).1
            have hsubK : insert (cA ⟨i, 0⟩) (L_K.image (fun l => cA ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
              · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
                exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (hLK_inK l hl).2⟩
            have hnot0 : cA ⟨i, 0⟩ ∉ L_K.image (fun l => cA ⟨i, l.succ⟩) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsubK
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj, hLK_card] at hc
            have hki_lb : a[i] ≤ k_i i := by change a[i] - 1 + 1 ≤ k_i i at hc; omega
            rw [if_pos hge2]
            split_ifs with h0
            · have : a[i] = D := by simp [h0.2.2, haD]
              omega
            · omega
          · rw [if_neg hge2]
            split_ifs with h0
            · have : a[i] = D := by simp [h0.2.2, haD]
              omega
            · omega
      · -- `1 ≤ s_i i`: `3 * s_i i ≥ 3` covers `2 + (if 2 ≤ a[i] then 1 else 0)`, and if `X=∅ ∧ U=∅ ∧ i=0`, `k_i 0 ≥ D - 1`!
        split_ifs with h2 h0 h0
        · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
          have hst := (hstar0_K (G \ M) (fun _ _ h => h.1) cA ⟨h0.1, h0.2.1⟩).2
          rw [← hi0] at hst; change D - 1 ≤ k_i i at hst; omega
        · omega
        · have : a[i] = D := by simp [h0.2.2, haD]
          omega
        · omega
    have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.length))) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_pt
    have h2s : ∑ _i : Fin a.length, 2 = 2 * a.length := by simp [mul_comm]
    have hc2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 1 else 0) = countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter]
    have hbonus : ∑ i : Fin a.length, (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 2 else 0) =
        if X = ∅ ∧ U = ∅ then D - 2 else 0 := by
      by_cases hXU : X = ∅ ∧ U = ∅
      · rw [if_pos hXU]
        have heq : (Finset.univ : Finset (Fin a.length)).filter (fun i => X = ∅ ∧ U = ∅ ∧ i.val = 0) =
            {⟨0, isValidSeq_length_pos ha⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h.2.2, fun h => ⟨hXU.1, hXU.2, by rw [h]⟩⟩
        rw [← Finset.sum_filter, heq, Finset.sum_singleton]
      · rw [if_neg hXU]
        exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => hXU ⟨h.1, h.2.1⟩))
    rw [h2s, hc2, hbonus] at hsum_pt
    have hS_le : S.card ≤ X.card + U.card + W₁.card :=
      le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _)
    linarith only [hsum_pt, hsum_K, hsum_S, hsum_e, hS_le, hsplit_e]

end Erdos561
