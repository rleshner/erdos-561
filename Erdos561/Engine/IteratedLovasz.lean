module

public import Mathlib.Data.Finset.Sort
public import Erdos561.Engine.SimFamily
public import Erdos561.Engine.DominationD4
public import Erdos561.Engine.SurplusDomination

@[expose] public section

/-!
# Iterated Edge-Minimal Lovász Extraction, Greedy Degree Extraction, and Coloring Lemmas

This module implements the complete graph-theoretic engine for Step 3 of Erdős Problem #561
(all $s, t \ge 1$, all $D \ge 3$):

1. **Hitting-Set Invariants (`tauAB`, `tauK`) & 5-Line Simultaneous `tau_k` Peel (`edges_ge_sim_tau`)**:
   - `tauAB G α β`: minimum `|U|` such that `deleteVertsEdges G U` admits an `(α, β)`-coloring.
   - `tauK G k`: minimum `|U|` such that `Δ(deleteVertsEdges G U) ≤ k`.
   - Hitting-set lower bounds `tauAB_ge_of_arrows`, `tauK_ge_of_arrows_left`, `tauK_ge_of_arrows_right`.
   - `edges_ge_sim_tau`: `max (lenFam F) (tauK H 1) + ∑ k ∈ Icc 1 (D - 1), tauK H k ≤ e(H)`.

2. **Iterated Edge-Minimal Lovász `Small`-Component Extraction (`iterated_lovasz_extraction`)**:
   - Repeatedly takes an edge-minimal `(α, β)`-obstruction `H ≤ G_cur`, extracts its `Small`
     connected odd components `K_i` (automatically pairwise disjoint with `∀ v ∈ K_i, G.degree v = D`,
     `b_i ≤ D - 2`, `(D - b_i) % 2 = 0`, `α * b_i < D`), and deletes ONLY their internal edges `E(K_i)`.
   - Combines `usd_general`, `usd_D4`, `two_factor_domination_D4`, and edge-minimality (`b_i ≤ 1 → d_drop ≤ 1`)
     to yield the global USD inequalities:
     * `tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)` (all `D ≥ 3`),
     * `tauAB G 1 3 ≤ w_tot - γ_tot` and `5 * γ_tot ≤ 2 * (2 * w_tot + k_tot) + b_tot` (`D = 4`),
     * `tauAB G 1 2 + 1 ≤ k_tot` (`D = 3`),
     * `b_tot = 0 → tauAB G α β ≤ k_tot` (all `α, β`).

3. **Greedy Degree-`t_deg` Extraction `X` & Elementary Coloring / Peeling Lemmas**:
   - `greedy_deg_extract`, `exactRemSeq`, master internal-edge absorption `arrows_of_internal_coloring`,
     Exact Hitting Lemma, 4-Line `w₁ / w₂` Greedy-Partition Shift, Interval Split, Boundary Floor,
     and 6-Line `D = 3` `tauK H⁺ 1 ≥ tauAB G 1 2 - r`.

-/

namespace Erdos561

open SimpleGraph Finset

section IteratedLovasz
open Classical

/-! ### Part 1: `tauAB`, `tauK`, Hitting-Set Lower Bounds, and 5-Line `edges_ge_sim_tau` -/

/-- Number of entries in `a` that are `≥ u`. -/
def countGe (a : List ℕ) (u : ℕ) : ℕ :=
  (a.filter (fun x => decide (u ≤ x))).length

lemma countGe_eq_card_fin (a : List ℕ) (u : ℕ) :
    countGe a u = (Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])).card := by
  induction a with
  | nil => simp [countGe]
  | cons x xs ih =>
    simp only [countGe, List.filter_cons, List.length_cons] at ih ⊢
    have hsplit : (Finset.univ.filter (fun i : Fin (xs.length + 1) => u ≤ (x :: xs)[i])).card =
        (if u ≤ x then 1 else 0) + (Finset.univ.filter (fun i : Fin xs.length => u ≤ xs[i])).card := by
      let S := Finset.univ.filter (fun i : Fin (xs.length + 1) => u ≤ (x :: xs)[i])
      let S0 := S.filter (fun i => i = 0)
      let S1 := S.filter (fun i => i ≠ 0)
      have hpart : S.card = S0.card + S1.card := (Finset.card_filter_add_card_filter_not (fun i => i = 0)).symm
      have h0 : S0.card = if u ≤ x then 1 else 0 := by
        split_ifs with hx
        · have heq : S0 = {0} := by
            ext i; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hx, h⟩⟩
          rw [heq, Finset.card_singleton]
        · have heq : S0 = ∅ := by
            ext i; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨h1, rfl⟩; exact hx h1
          rw [heq, Finset.card_empty]
      have h1 : S1.card = (Finset.univ.filter (fun i : Fin xs.length => u ≤ xs[i])).card := by
        refine Finset.card_bij (fun i hi => i.pred (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiS, hne⟩
          have hge := (Finset.mem_filter.mp hiS).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have heq : (x :: xs)[i.val] = xs[(i.pred hne).val] := by
            cases i using Fin.cases with
            | zero => exact absurd rfl hne
            | succ j => simp
          simpa [heq] using hge
        · intro i₁ _ i₂ _ heq
          exact Fin.pred_inj.mp heq
        · intro j hj
          refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.succ_ne_zero j⟩, Fin.pred_succ j⟩
      change (Finset.univ.filter (fun i : Fin (xs.length + 1) => u ≤ (x :: xs)[i])).card = S0.card + S1.card at hpart
      omega
    rw [hsplit, ← ih]
    by_cases hux : u ≤ x
    · simp only [hux, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [hux, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- Minimum number of vertices `U` whose incident-edge deletion leaves an `(α, β)`-colorable graph. -/
noncomputable def tauAB {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset (Fin N), U.card = k ∧ HasABColoring (deleteVertsEdges G U) α β}

lemma hasABColoring_deleteVertsEdges_univ {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    HasABColoring (deleteVertsEdges G Finset.univ) α β := by
  refine ⟨⊥, bot_le, fun v => by simp, fun v => ?_⟩
  have h0 : (deleteVertsEdges G Finset.univ \ ⊥).degree v = 0 := by
    rw [← (deleteVertsEdges G Finset.univ \ ⊥).card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1.2.1 (Finset.mem_univ v)
  omega

lemma tauAB_le_of_coloring {N : ℕ} {G : SimpleGraph (Fin N)} {α β : ℕ} {U : Finset (Fin N)}
    (hcol : HasABColoring (deleteVertsEdges G U) α β) :
    tauAB G α β ≤ U.card :=
  Nat.sInf_le ⟨U, rfl, hcol⟩

lemma exists_min_tauAB {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    ∃ U : Finset (Fin N), HasABColoring (deleteVertsEdges G U) α β ∧ U.card = tauAB G α β := by
  have hne : {k : ℕ | ∃ U : Finset (Fin N), U.card = k ∧ HasABColoring (deleteVertsEdges G U) α β}.Nonempty :=
    ⟨N, Finset.univ, by simp, hasABColoring_deleteVertsEdges_univ G α β⟩
  obtain ⟨U, hUcard, hUcol⟩ := Nat.sInf_mem hne
  exact ⟨U, hUcol, hUcard⟩

lemma hasABColoring_mono {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂) {α β : ℕ}
    (hcol : HasABColoring G₂ α β) : HasABColoring G₁ α β := by
  classical
  obtain ⟨R, hRle, hRdeg, hBdeg⟩ := hcol
  refine ⟨G₁ ⊓ R, inf_le_left, fun v => ?_, fun v => ?_⟩
  · have hsub : (G₁ ⊓ R).neighborFinset v ⊆ R.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hw.2
    calc (G₁ ⊓ R).degree v = ((G₁ ⊓ R).neighborFinset v).card := ((G₁ ⊓ R).card_neighborFinset_eq_degree v).symm
      _ ≤ (R.neighborFinset v).card := Finset.card_le_card hsub
      _ = R.degree v := R.card_neighborFinset_eq_degree v
      _ ≤ α := hRdeg v
  · have hsub : (G₁ \ (G₁ ⊓ R)).neighborFinset v ⊆ (G₂ \ R).neighborFinset v := fun w hw => by
      rw [mem_neighborFinset, sdiff_adj] at hw ⊢
      exact ⟨hle hw.1, fun hR => hw.2 ⟨hw.1, hR⟩⟩
    calc (G₁ \ (G₁ ⊓ R)).degree v = ((G₁ \ (G₁ ⊓ R)).neighborFinset v).card :=
            ((G₁ \ (G₁ ⊓ R)).card_neighborFinset_eq_degree v).symm
      _ ≤ ((G₂ \ R).neighborFinset v).card := Finset.card_le_card hsub
      _ = (G₂ \ R).degree v := (G₂ \ R).card_neighborFinset_eq_degree v
      _ ≤ β := hBdeg v

lemma tauAB_mono {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂) (α β : ℕ) :
    tauAB G₁ α β ≤ tauAB G₂ α β := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB G₂ α β
  rw [← hUcard]
  have hsub : deleteVertsEdges G₁ U ≤ deleteVertsEdges G₂ U := fun _ _ h => ⟨hle h.1, h.2.1, h.2.2⟩
  exact tauAB_le_of_coloring (hasABColoring_mono hsub hUcol)

lemma tauAB_comm {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    tauAB G α β = tauAB G β α := by
  unfold tauAB; congr 1; ext k
  exact ⟨fun ⟨U, hc, h⟩ => ⟨U, hc, (hasABColoring_comm _ α β).mp h⟩,
         fun ⟨U, hc, h⟩ => ⟨U, hc, (hasABColoring_comm _ α β).mpr h⟩⟩

/-- Helper: stars of size `≥ d` in `F` where `F ⊆ F₀ ⊔ Inc(U)` and `Δ(F₀) ≤ d - 1` have count `≤ U.card`. -/
lemma ge_stars_le_cover_card {N : ℕ} (F₀ F : SimpleGraph (Fin N)) [DecidableRel F₀.Adj]
    (U : Finset (Fin N)) (a : List ℕ) (d : ℕ)
    (hF₀_deg : ∀ v : Fin N, F₀.degree v ≤ d - 1) (hd : 1 ≤ d)
    (hF_sub : ∀ x y : Fin N, F.Adj x y → F₀.Adj x y ∨ x ∈ U ∨ y ∈ U)
    (hcont : (starForestL a).IsContained F) :
    countGe a d ≤ U.card := by
  classical
  rw [countGe_eq_card_fin]
  obtain ⟨c⟩ := hcont
  let Big := Finset.univ.filter (fun i : Fin a.length => d ≤ a[i])
  have hex_u : ∀ i : {i : Fin a.length // i ∈ Big}, ∃ k : Fin (a[i.1] + 1), c ⟨i.1, k⟩ ∈ U := by
    rintro ⟨i, hi⟩
    have hdi : d ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ F₀.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hadjF : F.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hF_sub _ _ hadjF with h0 | hu0 | hul
      · exact h0
      · exact absurd hu0 (hno 0)
      · exact absurd hul (hno l.succ)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · simp only [Finset.card_univ, Fintype.card_fin, F₀.card_neighborFinset_eq_degree] at hcard
      have := hF₀_deg (c ⟨i, 0⟩); omega
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  choose f hfU using hex_u
  let g : {i : Fin a.length // i ∈ Big} → Fin N := fun i => c ⟨i.1, f i⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
  calc Big.card = Fintype.card {i : Fin a.length // i ∈ Big} := (Fintype.card_coe _).symm
    _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfU i)

/-- **4-Line Hitting-Set Lower Bound for `tauAB`**:
If `G → (a, b)`, `1 ≤ u`, `1 ≤ v`, `1 ≤ countGe a u`, `1 ≤ countGe b v`, then
`countGe a u + countGe b v - 1 ≤ tauAB G (u - 1) (v - 1)`. -/
theorem tauAB_ge_of_arrows {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hArr : Arrows G (starForestL a) (starForestL b))
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hAu : 1 ≤ countGe a u) (hBv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ tauAB G (u - 1) (v - 1) := by
  classical
  obtain ⟨U, ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩, hUcard⟩ := exists_min_tauAB G (u - 1) (v - 1)
  rw [← hUcard]
  by_contra hlt; push Not at hlt
  let r_sz : ℕ := min U.card (countGe a u - 1)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show r_sz ≤ U.card from min_le_left _ _)
  let U_B : Finset (Fin N) := U \ U_R
  have hUB_card : U_B.card ≤ countGe b v - 1 := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; dsimp only [r_sz]; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => R₀.Adj x y ∨ (G.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R))
      symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => h.elim (fun h1 => R₀.loopless.irrefl x h1) (fun ⟨h1, _⟩ => G.loopless.irrefl x h1)⟩ }
  have hRle : R ≤ G := fun x y h => h.elim (fun h1 => (deleteVertsEdges_le G U) (hR₀le h1)) (fun h1 => h1.1)
  rcases hArr R hRle with hred | hblue
  · have hle := ge_stars_le_cover_card R₀ R U_R a u hR₀deg hu (fun _ _ h => h.elim Or.inl (fun h2 => Or.inr h2.2)) hred
    rw [hUR_card] at hle; dsimp only [r_sz] at hle; omega
  · have hBsub : ∀ x y : Fin N, (G \ R).Adj x y → (deleteVertsEdges G U \ R₀).Adj x y ∨ x ∈ U_B ∨ y ∈ U_B := by
      intro x y ⟨hGxy, hnotR⟩
      have hx_notUR : x ∉ U_R := fun hx => hnotR (Or.inr ⟨hGxy, Or.inl hx⟩)
      have hy_notUR : y ∉ U_R := fun hy => hnotR (Or.inr ⟨hGxy, Or.inr hy⟩)
      by_cases hxU : x ∈ U
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxU, hx_notUR⟩))
      · by_cases hyU : y ∈ U
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyU, hy_notUR⟩))
        · exact Or.inl ⟨⟨hGxy, hxU, hyU⟩, fun hR0 => hnotR (Or.inl hR0)⟩
    have hle := ge_stars_le_cover_card (deleteVertsEdges G U \ R₀) (G \ R) U_B b v hB₀deg hv hBsub hblue
    omega

/-- Minimum `U.card` such that `deleteVertsEdges G U` has maximum degree `≤ k`. -/
noncomputable def tauK {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  tauAB G k 0

lemma hasABColoring_zero_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ) :
    HasABColoring G k 0 ↔ ∀ v : Fin N, G.degree v ≤ k := by
  classical
  constructor
  · rintro ⟨R, hRle, hRdeg, hBdeg⟩ v
    have hsub : G.neighborFinset v ⊆ R.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢
      by_contra hnotR
      have hpos : 0 < (G \ R).degree v := by
        rw [← (G \ R).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨hw, hnotR⟩⟩
      have := hBdeg v; omega
    calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ ≤ (R.neighborFinset v).card := Finset.card_le_card hsub
      _ = R.degree v := R.card_neighborFinset_eq_degree v
      _ ≤ k := hRdeg v
  · intro hdeg
    refine ⟨G, le_rfl, fun v => ?_, fun v => ?_⟩
    · convert hdeg v
    · have h0 : (G \ G).degree v = 0 := by
        rw [← (G \ G).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.2 hw.1
      omega

lemma tauK_eq_zero_of_deg_le {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v : Fin N, G.degree v ≤ k) : tauK G k = 0 := by
  have hle : tauK G k ≤ (∅ : Finset (Fin N)).card := by
    apply tauAB_le_of_coloring
    rw [hasABColoring_zero_iff]
    intro v; exact le_trans (deleteVertsEdges_degree_le G ∅ v) (hdeg v)
  simp at hle; exact hle

lemma tauK_deleteVertex_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (k : ℕ) :
    tauK G k ≤ tauK (deleteVertexEdges G v) k + 1 := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB (deleteVertexEdges G v) k 0
  have hEq : deleteVertsEdges G (insert v U) = deleteVertsEdges (deleteVertexEdges G v) U := by
    ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto
  have hle : tauK G k ≤ (insert v U).card := by
    apply tauAB_le_of_coloring; rw [hEq]; exact hUcol
  have hcard : (insert v U).card ≤ U.card + 1 := Finset.card_insert_le v U
  rw [hUcard] at hcard; exact le_trans hle hcard

lemma tauK_ge_of_arrows_left {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hb : IsValidSeq b) (hArr : Arrows G (starForestL a) (starForestL b))
    {k : ℕ} (hAk : 1 ≤ countGe a (k + 1)) :
    countGe a (k + 1) + b.length - 1 ≤ tauK G k := by
  have hB1 : countGe b 1 = b.length := by
    rw [countGe_eq_card_fin]
    have heq : Finset.univ.filter (fun i : Fin b.length => 1 ≤ b[i]) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb i
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hb_pos : 1 ≤ b.length := isValidSeq_length_pos hb
  have h := tauAB_ge_of_arrows hArr (u := k + 1) (v := 1) (by omega) le_rfl hAk (by omega)
  simpa [tauK, hB1] using h

lemma tauK_ge_of_arrows_right {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (ha : IsValidSeq a) (hArr : Arrows G (starForestL a) (starForestL b))
    {k : ℕ} (hBk : 1 ≤ countGe b (k + 1)) :
    a.length + countGe b (k + 1) - 1 ≤ tauK G k := by
  have h := tauK_ge_of_arrows_left ha (arrows_symm hArr) hBk
  omega

/-- **5-Line Simultaneous `tau_k` Peel Theorem**:
For ANY graph `H` with `∀ v, H.degree v ≤ D` (`1 ≤ D`) and ANY valid family `F` with `ArrowsFam H F`,
$$\max(\mathrm{lenFam}\; F,\; \mathrm{tauK}\; H\; 1) + \sum_{k = 1}^{D - 1} \mathrm{tauK}\; H\; k \le e(H).$$ -/
theorem edges_ge_sim_tau {N : ℕ} (H : SimpleGraph (Fin N)) (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ v : Fin N, H.degree v ≤ D)
    (F : Finset (List ℕ × List ℕ)) (hF : IsValidFam F) (hArr : ArrowsFam H F) :
    max (lenFam F) (tauK H 1) + ∑ k ∈ Finset.Icc 1 (D - 1), tauK H k ≤ H.edgeSet.ncard := by
  classical
  -- Strong induction on `H.edgeSet.ncard`!
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)),
      H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ D) →
      ∀ (F : Finset (List ℕ × List ℕ)), IsValidFam F → ArrowsFam H F →
      max (lenFam F) (tauK H 1) + ∑ k ∈ Finset.Icc 1 (D - 1), tauK H k ≤ H.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl hdeg F hF hArr
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH F hF hArrH
    -- Check if Δ(H) ≤ 1:
    by_cases hle1 : ∀ v : Fin N, H.degree v ≤ 1
    · -- Then `tauK H k = 0` for all `k ≥ 1`, and `lenFam F ≤ e(H)`!
      have htau0 : ∀ k, 1 ≤ k → tauK H k = 0 := fun k hk =>
        tauK_eq_zero_of_deg_le (fun v => le_trans (hle1 v) hk)
      have hsum0 : ∑ k ∈ Finset.Icc 1 (D - 1), tauK H k = 0 :=
        Finset.sum_eq_zero (fun k hk => htau0 k (Finset.mem_Icc.mp hk).1)
      rw [htau0 1 le_rfl, hsum0, add_zero, max_eq_left (Nat.zero_le _)]
      by_cases hne : F.Nonempty
      · obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1)
        change lenFam F = p.1.length + p.2.length - 1 at hpmax
        rw [hpmax]
        exact edges_ge_of_arrows_all_one (hF p hp).1 (hF p hp).2 (hArrH p hp)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp [lenFam]
    · -- Otherwise, pick `v₀` achieving max degree `d := H.degree v₀ ≥ 2`!
      push Not at hle1
      obtain ⟨v_ex, hv_ex⟩ := hle1
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun v => H.degree v) ⟨v_ex, Finset.mem_univ _⟩
      set d := H.degree v₀
      have hd2 : 2 ≤ d := by have := hv₀_max v_ex (Finset.mem_univ _); omega
      have hdD : d ≤ D := hdegH v₀
      have hdeg_le_d : ∀ v : Fin N, H.degree v ≤ d := fun v => hv₀_max v (Finset.mem_univ _)
      set H' := deleteVertexEdges H v₀
      have hH'_edges : H'.edgeSet.ncard + d = H.edgeSet.ncard := by
        have hinc : (H.edgeFinset \ H'.edgeFinset).card = d := by
          have hbij : H.edgeFinset \ H'.edgeFinset = (H.neighborFinset v₀).image (fun w => s(v₀, w)) := by
            ext e; induction e using Sym2.ind with | _ x y =>
            simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_image, mem_neighborFinset]
            have hH'adj : H'.Adj x y ↔ H.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀ := Iff.rfl
            rw [hH'adj]
            constructor
            · rintro ⟨hH, hnot⟩
              have hor : x = v₀ ∨ y = v₀ := by by_contra h; push Not at h; exact hnot ⟨hH, h.1, h.2⟩
              rcases hor with rfl | rfl
              · exact ⟨y, hH, rfl⟩
              · exact ⟨x, hH.symm, Sym2.eq_swap⟩
            · rintro ⟨w, hw, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hw, fun h => h.2.1 rfl⟩
              · exact ⟨hw.symm, fun h => h.2.2 rfl⟩
          rw [hbij, Finset.card_image_of_injOn, H.card_neighborFinset_eq_degree]
          intro w₁ hw₁ w₂ hw₂ h
          have hne2 : v₀ ≠ w₂ := H.ne_of_adj ((mem_neighborFinset H v₀ w₂).mp hw₂)
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 hne2
        have hsub : H'.edgeFinset ⊆ H.edgeFinset := fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he.1
        have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
        rw [hinc] at hsdiff
        rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset] at *
        omega
      have hH'_deg : ∀ v : Fin N, H'.degree v ≤ D := fun v => by
        have hsub : H'.neighborFinset v ⊆ H.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢; exact hw.1
        calc H'.degree v = (H'.neighborFinset v).card := (H'.card_neighborFinset_eq_degree v).symm
          _ ≤ (H.neighborFinset v).card := Finset.card_le_card hsub
          _ = H.degree v := H.card_neighborFinset_eq_degree v
          _ ≤ D := hdegH v
      have hArrH' : ArrowsFam H' (step1Fam F) := arrowsFam_deleteVertexEdges_step1 hF hArrH v₀
      have hih := ih H'.edgeSet.ncard (by omega) H' rfl hH'_deg (step1Fam F) (isValidFam_step1Fam hF) hArrH'
      -- Step-1 drops `lenFam F` by `≤ 1`!
      have hlen_drop : lenFam F ≤ lenFam (step1Fam F) + 1 := by
        by_cases hne : F.Nonempty
        · obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1)
          change lenFam F = p.1.length + p.2.length - 1 at hpmax
          rw [hpmax]
          have h1 := isValidSeq_length_pos (hF p hp).1
          have h2 := isValidSeq_length_pos (hF p hp).2
          by_cases hp1 : 2 ≤ p.1.length
          · have hmem : (p.1.tail, p.2) ∈ step1Fam F :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩, rfl⟩)
            have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
            change p.1.tail.length + p.2.length - 1 ≤ lenFam (step1Fam F) at hle
            rw [List.length_tail] at hle; omega
          · by_cases hp2 : 2 ≤ p.2.length
            · have hmem : (p.1, p.2.tail) ∈ step1Fam F :=
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, rfl⟩)
              have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
              change p.1.length + p.2.tail.length - 1 ≤ lenFam (step1Fam F) at hle
              rw [List.length_tail] at hle; omega
            · omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp [lenFam]
      -- `tauK H k = 0` for all `k ≥ d`, and `tauK H k ≤ tauK H' k + 1` for `1 ≤ k ≤ d - 1`!
      have htau_drop : ∀ k ∈ Finset.Icc 1 (D - 1),
          tauK H k ≤ tauK H' k + (if k ≤ d - 1 then 1 else 0) := by
        intro k hk
        split_ifs with hkd
        · exact tauK_deleteVertex_le H v₀ k
        · have hkge : d ≤ k := by omega
          rw [tauK_eq_zero_of_deg_le (fun v => le_trans (hdeg_le_d v) hkge)]; omega
      have hsum_drop : ∑ k ∈ Finset.Icc 1 (D - 1), tauK H k ≤
          (∑ k ∈ Finset.Icc 1 (D - 1), tauK H' k) + (d - 1) := by
        calc ∑ k ∈ Finset.Icc 1 (D - 1), tauK H k
            ≤ ∑ k ∈ Finset.Icc 1 (D - 1), (tauK H' k + (if k ≤ d - 1 then 1 else 0)) :=
              Finset.sum_le_sum htau_drop
          _ = (∑ k ∈ Finset.Icc 1 (D - 1), tauK H' k) +
              ∑ k ∈ Finset.Icc 1 (D - 1), (if k ≤ d - 1 then 1 else 0) := Finset.sum_add_distrib
          _ = (∑ k ∈ Finset.Icc 1 (D - 1), tauK H' k) + (Finset.Icc 1 (d - 1)).card := by
              congr 1; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          _ = (∑ k ∈ Finset.Icc 1 (D - 1), tauK H' k) + (d - 1) := by rw [Nat.card_Icc]; omega
      have htau1_drop : tauK H 1 ≤ tauK H' 1 + 1 := tauK_deleteVertex_le H v₀ 1
      omega

/-! ### Part 2: Edge-Minimal Lovász Extraction & Iterated `Small`-Component Decomposition -/

/-- Delete ONLY internal edges of `K` from `G`, preserving all boundary edges of `K`! -/
def delIntEdges {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) : SimpleGraph (Fin N) :=
  G \ inducedOn G K

lemma delIntEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    delIntEdges G K ≤ G := sdiff_le

lemma delIntEdges_adj {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (u v : Fin N) :
    (delIntEdges G K).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ K ∧ v ∈ K) := by
  simp only [delIntEdges, sdiff_adj, inducedOn_adj]
  tauto

/-- Delete internal edges of a list of vertex sets `Ks`. -/
def delIntEdgesList {N : ℕ} (G : SimpleGraph (Fin N)) : List (Finset (Fin N)) → SimpleGraph (Fin N)
  | [] => G
  | K :: Ks => delIntEdgesList (delIntEdges G K) Ks

lemma delIntEdgesList_le {N : ℕ} (G : SimpleGraph (Fin N)) (Ks : List (Finset (Fin N))) :
    delIntEdgesList G Ks ≤ G := by
  induction Ks generalizing G with
  | nil => exact le_rfl
  | cons K Ks ih => exact le_trans (ih (delIntEdges G K)) (delIntEdges_le G K)

lemma delIntEdgesList_append {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ Ks₂ : List (Finset (Fin N))) :
    delIntEdgesList G (Ks₁ ++ Ks₂) = delIntEdgesList (delIntEdgesList G Ks₁) Ks₂ := by
  induction Ks₁ generalizing G with
  | nil => rfl
  | cons K Ks₁ ih => exact ih (delIntEdges G K)

lemma delIntEdges_degree_outside {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (v : Fin N) (hv : v ∉ K) : (delIntEdges G K).degree v = G.degree v := by
  rw [← (delIntEdges G K).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [mem_neighborFinset, delIntEdges_adj, hv, false_and, not_false_eq_true, and_true]

lemma delIntEdges_degree_inside {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (v : Fin N) (hv : v ∈ K) : (delIntEdges G K).degree v + degIn G K v = G.degree v := by
  rw [← (delIntEdges G K).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  unfold degIn
  have hunion : (delIntEdges G K).neighborFinset v ∪ K.filter (G.Adj v) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_union, mem_neighborFinset, delIntEdges_adj, Finset.mem_filter, hv, true_and]
    by_cases hw : w ∈ K <;> tauto
  have hdisj : Disjoint ((delIntEdges G K).neighborFinset v) (K.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rw [mem_neighborFinset, delIntEdges_adj] at h1
    exact h1.2 ⟨hv, (Finset.mem_filter.mp h2).1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma delIntEdges_edges {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    (delIntEdges G K).edgeSet.ncard + (inducedOn G K).edgeSet.ncard = G.edgeSet.ncard := by
  have hdisj : Disjoint (delIntEdges G K).edgeFinset (inducedOn G K).edgeFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, delIntEdges_adj] at h1
    rw [mem_edgeFinset, mem_edgeSet, inducedOn_adj] at h2
    exact h1.2 ⟨h2.1, h2.2.1⟩
  have hunion : (delIntEdges G K).edgeFinset ∪ (inducedOn G K).edgeFinset = G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, delIntEdges_adj, inducedOn_adj]
    by_cases h : u ∈ K ∧ v ∈ K <;> tauto
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset,
      ← Set.ncard_coe_finset, coe_edgeFinset] at *
  omega

lemma inducedOn_twice_edges {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    2 * (inducedOn G K).edgeSet.ncard = ∑ v ∈ K, degIn G K v := by
  have hhand := (inducedOn G K).sum_degrees_eq_twice_card_edges
  have hcard : (inducedOn G K).edgeFinset.card = (inducedOn G K).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hcard] at hhand
  have hdeg_in : ∀ v ∈ K, (inducedOn G K).degree v = degIn G K v := by
    intro v hv; rw [← (inducedOn G K).card_neighborFinset_eq_degree]; unfold degIn
    congr 1; ext w; simp only [mem_neighborFinset, inducedOn_adj, Finset.mem_filter, hv, true_and]
  have hdeg_out : ∀ v ∉ K, (inducedOn G K).degree v = 0 := by
    intro v hv; rw [← (inducedOn G K).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [mem_neighborFinset, inducedOn_adj] at hw; exact hv hw.1
  rw [← Finset.sum_subset (Finset.subset_univ K) (fun v _ hv => hdeg_out v hv)] at hhand
  rw [← hhand]; exact Finset.sum_congr rfl hdeg_in

/-- Boundary deficit `∑ v ∈ K, (D - degIn G K v)`. -/
noncomputable def bdryDef {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (K : Finset (Fin N)) : ℕ :=
  ∑ v ∈ K, (D - degIn G K v)

/-- Certified properties of an extracted Lovász `Small` component `K` in `G` for `(D, α, β)`. -/
structure LovaszComp {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ) (K : Finset (Fin N)) : Prop where
  hconn : IsConnOn G K
  hodd : Odd K.card
  hge : D + 1 ≤ K.card
  hge_odd : Odd D → D + 2 ≤ K.card
  hdeg_G : ∀ v ∈ K, G.degree v = D
  hb_le : bdryDef G D K ≤ D - 2
  hb_par : (D - bdryDef G D K) % 2 = 0
  hab_lt : α * bdryDef G D K < D
  hcol_b0 : bdryDef G D K = 0 → ∀ v₀ ∈ K, HasABColoring (deleteVertsEdges (inducedOn G K) {v₀}) α β
  hcol_bpos : 1 ≤ bdryDef G D K → HasABColoring (inducedOn G K) α β

lemma lovaszComp_card_eq {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ} {K : Finset (Fin N)}
    (hK : LovaszComp G D α β K) : K.card = 2 * ((K.card - 1) / 2) + 1 := by
  rcases hK.hodd with ⟨w, hw⟩; omega

lemma lovaszComp_edges {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ} {K : Finset (Fin N)}
    (hK : LovaszComp G D α β K) :
    (inducedOn G K).edgeSet.ncard = D * ((K.card - 1) / 2) + (D - bdryDef G D K) / 2 := by
  have h2 := inducedOn_twice_edges G K
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have hle : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at hle; exact hle
  have hsum : ∑ v ∈ K, degIn G K v + bdryDef G D K = D * K.card := by
    unfold bdryDef
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ K, (degIn G K v + (D - degIn G K v)) = ∑ _v ∈ K, D :=
          Finset.sum_congr rfl (fun v hv => by have := hdeg_le v hv; omega)
      _ = D * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard := lovaszComp_card_eq hK
  rw [hcard] at hsum
  have hpar := hK.hb_par
  have hble := hK.hb_le
  have hmul : D * (2 * ((K.card - 1) / 2) + 1) = 2 * (D * ((K.card - 1) / 2)) + D := by ring
  omega

/-- Helper: every `C` from `lovasz_ab_factor_criterion_parity` with `Odd (β * C.card + e(C, S))`
contains a **connected** component `K ⊆ C` of `G[C]` with `Odd (β * K.card + e(K, S))`! -/
private lemma exists_conn_odd_subcomp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C S : Finset (Fin N)) (β : ℕ)
    (hodd : Odd (β * C.card + (crossEdges G C S).card)) :
    ∃ K : Finset (Fin N), K ⊆ C ∧ K.Nonempty ∧ IsConnOn G K ∧
      (∀ u ∈ K, ∀ v ∈ C, G.Adj u v → v ∈ K) ∧
      Odd (β * K.card + (crossEdges G K S).card) := by
  let HC := inducedOn G C
  let Cs := (Finset.univ : Finset HC.ConnectedComponent).filter (fun c => ∃ v ∈ C, HC.connectedComponentMk v = c)
  let toSet : HC.ConnectedComponent → Finset (Fin N) := fun c => Finset.univ.filter (fun v => HC.connectedComponentMk v = c)
  have hsub_C : ∀ c ∈ Cs, toSet c ⊆ C := by
    intro c hc v hv
    obtain ⟨u, huC, huc⟩ := (Finset.mem_filter.mp hc).2
    have hreach : HC.Reachable u v := ConnectedComponent.eq.mp (huc.trans (Finset.mem_filter.mp hv).2.symm)
    rcases hreach with ⟨p⟩
    cases p with
    | nil => exact huC
    | cons hadj q0 =>
      have : ∀ {x y : Fin N} (q : HC.Walk x y), x ∈ C → y ∈ C := by
        intro x y q; induction q with
        | nil => exact id
        | cons h _ ih => intro _; exact ih h.2.1
      exact this (.cons hadj q0) huC
  have hdisj : (Cs : Set HC.ConnectedComponent).PairwiseDisjoint toSet := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion : Cs.biUnion toSet = C := by
    ext v; simp only [Finset.mem_biUnion, Cs, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, ⟨u, huC, huc⟩, hvc⟩ => hsub_C c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huC, huc⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩), fun hvC => ⟨HC.connectedComponentMk v, ⟨v, hvC, rfl⟩, rfl⟩⟩
  have hsum : ∑ c ∈ Cs, (β * (toSet c).card + (crossEdges G (toSet c) S).card) =
      β * C.card + (crossEdges G C S).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [← hunion, Finset.card_biUnion hdisj]
    · rw [← hunion, card_crossEdges_eq_sum, Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl (fun c _ => card_crossEdges_eq_sum G (toSet c) S)
  -- Since the sum is odd, at least one term `c ∈ Cs` is odd!
  have hex : ∃ c ∈ Cs, Odd (β * (toSet c).card + (crossEdges G (toSet c) S).card) := by
    by_contra hall; push Not at hall
    have hev : Even (∑ c ∈ Cs, (β * (toSet c).card + (crossEdges G (toSet c) S).card)) :=
      Finset.sum_induction _ Even (fun _ _ h1 h2 => h1.add h2) ⟨0, rfl⟩
        (fun c hc => Nat.not_odd_iff_even.mp (hall c hc))
    rw [hsum] at hev
    rcases hev with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩; omega
  obtain ⟨c, hcCs, hc_odd⟩ := hex
  refine ⟨toSet c, hsub_C c hcCs, ?_, ?_, ?_, hc_odd⟩
  · obtain ⟨u, huC, huc⟩ := (Finset.mem_filter.mp hcCs).2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩⟩
  · -- Prove `IsConnOn G (toSet c)`!
    intro A B hAB hdisjAB ⟨a, ha⟩ ⟨b, hb⟩
    have haK : a ∈ toSet c := by rw [← hAB]; exact Finset.mem_union_left _ ha
    have hbK : b ∈ toSet c := by rw [← hAB]; exact Finset.mem_union_right _ hb
    have hreach : HC.Reachable a b := ConnectedComponent.eq.mp
      ((Finset.mem_filter.mp haK).2.trans (Finset.mem_filter.mp hbK).2.symm)
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {x y : Fin N} (q : HC.Walk x y), x ∈ A → y ∈ B →
        (∀ z ∈ q.support, z ∈ A ∪ B) → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by
      intro x y q
      induction q with
      | nil => intro hxA hxB _; exact absurd hxB (Finset.disjoint_left.mp hdisjAB hxA)
      | @cons x z y hxz q' ih =>
        intro hxA hyB hsupp
        have hzAB : z ∈ A ∪ B := hsupp z (by simp)
        rcases Finset.mem_union.mp hzAB with hzA | hzB
        · exact ih hzA hyB (fun w hw => hsupp w (by simp [hw]))
        · exact ⟨x, hxA, z, hzB, hxz.2.2⟩
    refine hwalk p ha hb (fun z hz => ?_)
    rw [hAB]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hrz : HC.Reachable a z := ⟨p.takeUntil z hz⟩
    exact (ConnectedComponent.eq.mpr hrz.symm).trans (Finset.mem_filter.mp haK).2
  · intro u hu v hvC hadj
    have huC : u ∈ C := hsub_C c hcCs hu
    have hHC : HC.Adj u v := ⟨huC, hvC, hadj⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    exact (ConnectedComponent.eq.mpr hHC.reachable.symm).trans (Finset.mem_filter.mp hu).2

/-- **Single-Step Edge-Minimal Lovász `Small`-Component Extraction**:
Given `G` with `Δ(G) ≤ D = α + β` (`1 ≤ α`, `1 ≤ β`, `3 ≤ D`, `¬ (Even α ∧ Even β)`) and
`¬ HasABColoring G α β`, extract a list `Ks` of pairwise disjoint `LovaszComp G D α β` components:
- Odd `D` (with `Odd α, Even β`): `D ≤ β * Ks.length`, `2 ≤ Ks.length`, `∀ K ∈ Ks, 1 ≤ b(K)`.
- Even `D` (both `α, β` odd, `α ≤ β`): EITHER `Ks = [K]` with `b(K) = 0`, OR `α < β`,
  `D ≤ (β - α) * Ks.length`, `2 ≤ Ks.length`, and `∀ K ∈ Ks, 2 ≤ b(K)`. -/
theorem lovasz_min_extract_small {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      ((Even D ∧ Ks.length = 1 ∧ ∀ K ∈ Ks, bdryDef G D K = 0) ∨
       (Odd D ∧ D ≤ β * Ks.length ∧ 2 ≤ Ks.length ∧ ∀ K ∈ Ks, 1 ≤ bdryDef G D K) ∨
       (Even D ∧ α < β ∧ D ≤ (β - α) * Ks.length ∧ 2 ≤ Ks.length ∧ ∀ K ∈ Ks, 2 ≤ bdryDef G D K)) := by
  -- Step 1: Pick an EDGE-MINIMAL subgraph `H ≤ G` with `¬ HasABColoring H α β`!
  let Bad : Finset (Finset (Sym2 (Fin N))) :=
    G.edgeFinset.powerset.filter (fun E => ¬ HasABColoring (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) α β)
  have hBad_ne : Bad.Nonempty := by
    refine ⟨G.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩⟩
    have hEq : SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin N))) = G := by
      rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    rwa [hEq]
  obtain ⟨E_min, hE_mem, hE_min⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  let H : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_min : Set (Sym2 (Fin N)))
  have hE_sub : E_min ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE_mem).1
  have hH_noCol : ¬ HasABColoring H α β := (Finset.mem_filter.mp hE_mem).2
  have hH_le : H ≤ G := fun u v huv => by
    have hm : s(u, v) ∈ E_min := huv.1
    exact mem_edgeFinset.mp (hE_sub hm)
  have hH_edgeFinset : H.edgeFinset = E_min := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, H, fromEdgeSet_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj (mem_edgeFinset.mp (hE_sub h))⟩⟩
  have hH_min : ∀ H' : SimpleGraph (Fin N), H' ≤ H → H'.edgeFinset.card < H.edgeFinset.card → HasABColoring H' α β := by
    intro H' hH'le hlt
    by_contra hno'
    have hmem : H'.edgeFinset ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro e he; exact mem_edgeFinset.mpr (edgeSet_mono (le_trans hH'le hH_le) (mem_edgeFinset.mp he))
      · rw [coe_edgeFinset, fromEdgeSet_edgeSet]; exact hno'
    have hge := hE_min H'.edgeFinset hmem
    rw [← hH_edgeFinset] at hge; omega
  have hH_deg : ∀ v : Fin N, H.degree v ≤ α + β := fun v => by
    rw [hsum]
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hH_le hw
    calc H.degree v = (H.neighborFinset v).card := (H.card_neighborFinset_eq_degree v).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ D := hdeg v
  -- Step 2: Apply `lovasz_ab_factor_criterion_parity` to `H`!
  obtain ⟨S, T, Cs, hST, hCs_sub, hCs_ne, hCs_disj, hCs_comp, hCs_deg, hviol, hCs_par⟩ :=
    lovasz_ab_factor_criterion_parity N H α β hα hβ hH_deg hH_noCol
  set Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hA_le : lovaszA H α β S T ≤ (Cs.card : ℤ) - 1 := by omega
  have hA_ineq := lovaszA_ineq H α β hH_deg S T hST
  -- Helper: any vertex `v` with `H.degree v = D` has IDENTICAL incident edges in `H` and `G`!
  have hdeg_eq_G : ∀ v : Fin N, H.degree v = D → G.degree v = D ∧ ∀ w : Fin N, G.Adj v w ↔ H.Adj v w := by
    intro v hvH
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hH_le hw
    have hle1 : D ≤ (G.neighborFinset v).card := by
      rw [← hvH, ← H.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
    have hle2 : (G.neighborFinset v).card ≤ D := by rw [G.card_neighborFinset_eq_degree]; exact hdeg v
    have heq_nb : H.neighborFinset v = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree]; omega)
    refine ⟨by rw [← G.card_neighborFinset_eq_degree]; omega, fun w => ?_⟩
    rw [← mem_neighborFinset, ← mem_neighborFinset, heq_nb]
  -- Helper: boundary edges of any subset `K ⊆ C ∈ Cs` closed in `H[C]` equal `crossEdges H K S + crossEdges H K T`!
  have hbdry_sub : ∀ C ∈ Cs, ∀ K ⊆ C, (∀ u ∈ K, ∀ v ∈ C, H.Adj u v → v ∈ K) →
      bdryDef G D K = (crossEdges H K S).card + (crossEdges H K T).card := by
    intro C hC K hKC hKclosed
    have hKdegH : ∀ v ∈ K, H.degree v = D := fun v hv => by rw [← hsum]; exact hCs_deg C hC v (hKC hv)
    have hKeq : ∀ v ∈ K, ∀ w : Fin N, G.Adj v w ↔ H.Adj v w := fun v hv => (hdeg_eq_G v (hKdegH v hv)).2
    have hdegIn_eq : ∀ v ∈ K, degIn G K v = (K.filter (H.Adj v)).card := fun v hv => by
      unfold degIn; congr 1; ext w; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => hKeq v hv w)
    -- For each `v ∈ K`, `H.degree v - degIn H K v = (S.filter (H.Adj v)).card + (T.filter (H.Adj v)).card`!
    have hpt : ∀ v ∈ K, D - degIn G K v = (S.filter (H.Adj v)).card + (T.filter (H.Adj v)).card := by
      intro v hv
      rw [hdegIn_eq v hv, ← hKdegH v hv, ← H.card_neighborFinset_eq_degree]
      have hunion : K.filter (H.Adj v) ∪ (S ∪ T).filter (H.Adj v) = H.neighborFinset v := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hadj
          by_cases hwST : w ∈ S ∪ T
          · exact Or.inr ⟨Finset.mem_union.mp hwST, hadj⟩
          · have hwC : w ∈ C := hCs_comp C hC v (hKC hv) w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwST⟩) hadj
            exact Or.inl ⟨hKclosed v hv w hwC hadj, hadj⟩
      have hdisj1 : Disjoint (K.filter (H.Adj v)) ((S ∪ T).filter (H.Adj v)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (hCs_sub C hC (hKC (Finset.mem_filter.mp h1).1))).2 (Finset.mem_filter.mp h2).1
      have hdisj2 : Disjoint (S.filter (H.Adj v)) (T.filter (H.Adj v)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST
      have hunion2 : S.filter (H.Adj v) ∪ T.filter (H.Adj v) = (S ∪ T).filter (H.Adj v) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj1, ← hunion2, Finset.card_union_of_disjoint hdisj2]
      omega
    unfold bdryDef
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← card_crossEdges_eq_sum, ← card_crossEdges_eq_sum]
  -- Helper: construct `LovaszComp G D α β K` from a connected odd-parity subcomponent `K ⊆ C ∈ Cs` with `b < D` and `α * b < D`!
  have mk_comp : ∀ C ∈ Cs, ∀ K ⊆ C, K.Nonempty → IsConnOn H K →
      (∀ u ∈ K, ∀ v ∈ C, H.Adj u v → v ∈ K) →
      Odd K.card → (Odd D → D + 2 ≤ K.card) →
      α * bdryDef G D K < D → bdryDef G D K < D →
      LovaszComp G D α β K := by
    intro C hC K hKC hKne hKconnH hKclosed hKodd hKge_odd hab_lt hb_lt
    have hKdegH : ∀ v ∈ K, H.degree v = D := fun v hv => by rw [← hsum]; exact hCs_deg C hC v (hKC hv)
    have hKeq : ∀ v ∈ K, ∀ w : Fin N, G.Adj v w ↔ H.Adj v w := fun v hv => (hdeg_eq_G v (hKdegH v hv)).2
    have hKdegG : ∀ v ∈ K, G.degree v = D := fun v hv => (hdeg_eq_G v (hKdegH v hv)).1
    have hKconnG : IsConnOn G K := fun A B hAB hd hA hB => by
      obtain ⟨u, hu, v, hv, hadj⟩ := hKconnH A B hAB hd hA hB
      exact ⟨u, hu, v, hv, hH_le hadj⟩
    have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
      have : degIn G K v ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]; unfold degIn
        exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
      rw [hKdegG v hv] at this; exact this
    have hKge : D + 1 ≤ K.card := card_ge_succ_of_deficit_lt G D K hKne hdegIn_le hb_lt
    rcases hKodd with ⟨w, hw⟩
    have hpar := (deficit_parity G D K hdegIn_le).1
    have hble_DK := (deficit_parity G D K hdegIn_le).2
    have hb_par : (D - bdryDef G D K) % 2 = 0 := by
      unfold bdryDef at hble_DK ⊢
      rcases hpar with ⟨r, hr⟩
      rw [hw] at hr hble_DK
      have hmul : D * (2 * w + 1) = 2 * (D * w) + D := by ring
      have hle_b : ∑ v ∈ K, (D - degIn G K v) < D := hb_lt
      omega
    have hb_le : bdryDef G D K ≤ D - 2 := by omega
    -- Edge-minimality gives `hcol_b0` and `hcol_bpos`!
    have hind_le : inducedOn G K ≤ H := fun u v ⟨hu, hv, hadj⟩ => (hKeq u hu v).mp hadj
    have hcol_b0 : bdryDef G D K = 0 → ∀ v₀ ∈ K, HasABColoring (deleteVertsEdges (inducedOn G K) {v₀}) α β := by
      intro hb0 v₀ hv₀
      have hleH : deleteVertsEdges (inducedOn G K) {v₀} ≤ H := le_trans (deleteVertsEdges_le _ _) hind_le
      -- `v₀` has `degIn G K v₀ = D ≥ 3`, so `deleteVertsEdges (inducedOn G K) {v₀}` is missing at least 1 edge of `H`!
      have hdef0 : D - degIn G K v₀ = 0 := by
        have := Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv₀
        change D - degIn G K v₀ ≤ bdryDef G D K at this; omega
      have hpos : 0 < degIn G K v₀ := by omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
      have hw₀K : w₀ ∈ K := (Finset.mem_filter.mp hw₀).1
      have hadj0 : H.Adj v₀ w₀ := (hKeq v₀ hv₀ w₀).mp (Finset.mem_filter.mp hw₀).2
      have hlt : (deleteVertsEdges (inducedOn G K) {v₀}).edgeFinset.card < H.edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset] at he ⊢; exact hleH he, ?_⟩
        intro hsub
        have hm := hsub (show s(v₀, w₀) ∈ H.edgeFinset from mem_edgeFinset.mpr hadj0)
        rw [mem_edgeFinset, mem_edgeSet] at hm
        exact hm.2.1 (Finset.mem_singleton_self v₀)
      exact hH_min _ hleH hlt
    have hcol_bpos : 1 ≤ bdryDef G D K → HasABColoring (inducedOn G K) α β := by
      intro hb1
      -- Since `bdryDef G D K ≥ 1`, some `u ∈ K` has `degIn G K u < D = H.degree u`, so `H` has a boundary edge leaving `K`!
      have hex : ∃ u ∈ K, degIn G K u < D := by
        by_contra hall; push Not at hall
        have h0 : bdryDef G D K = 0 := Finset.sum_eq_zero (fun v hv => by have := hall v hv; omega)
        omega
      obtain ⟨u, huK, hult⟩ := hex
      have hsub_nb : K.filter (G.Adj u) ⊆ H.neighborFinset u := fun w hw => by
        rw [mem_neighborFinset]; exact (hKeq u huK w).mp (Finset.mem_filter.mp hw).2
      have hne_nb : (H.neighborFinset u \ K.filter (G.Adj u)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub_nb, H.card_neighborFinset_eq_degree, hKdegH u huK]
        change (K.filter (G.Adj u)).card < D at hult; omega
      obtain ⟨w₀, hw₀⟩ := hne_nb
      have hadj0 : H.Adj u w₀ := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw₀).1
      have hw₀_notK : w₀ ∉ K := fun hwK => (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_filter.mpr ⟨hwK, (hKeq u huK w₀).mpr hadj0⟩)
      have hlt : (inducedOn G K).edgeFinset.card < H.edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset] at he ⊢; exact hind_le he, ?_⟩
        intro hsub
        have hm := hsub (show s(u, w₀) ∈ H.edgeFinset from mem_edgeFinset.mpr hadj0)
        rw [mem_edgeFinset, mem_edgeSet, inducedOn_adj] at hm
        exact hw₀_notK hm.2.1
      exact hH_min _ hind_le hlt
    exact ⟨hKconnG, ⟨w, hw⟩, hKge, hKge_odd, hKdegG, hb_le, hb_par, hab_lt, hcol_b0, hcol_bpos⟩
  -- Helper sums `∑ C ∈ Cs, e(C, S) ≤ e(S, Y)` and `∑ C ∈ Cs, e(C, T) ≤ e(T, Y)`:
  have hsum_CS : ∑ C ∈ Cs, (crossEdges H C S).card ≤ (crossEdges H S Y).card := by
    rw [crossEdges_symm H S Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges H C S).card = (crossEdges H (Cs.biUnion id) S).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum H C S)
      _ ≤ (crossEdges H Y S).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  have hsum_CT : ∑ C ∈ Cs, (crossEdges H C T).card ≤ (crossEdges H T Y).card := by
    rw [crossEdges_symm H T Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges H C T).card = (crossEdges H (Cs.biUnion id) T).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum H C T)
      _ ≤ (crossEdges H Y T).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  let wt : Finset (Fin N) → ℕ := fun C => α * (crossEdges H C S).card + β * (crossEdges H C T).card
  let Small : Finset (Finset (Fin N)) := Cs.filter (fun C => wt C < D)
  -- Split by parity of `D`!
  rcases Nat.even_or_odd D with hDeven | hDodd
  · -- EVEN `D`: both `α, β` odd and `α ≤ β`!
    obtain ⟨hα_odd, hβ_odd, hαleβ⟩ := hpar_orient.2 hDeven
    -- Check if ANY `C ∈ Small` has `e(C, S) = 0 ∧ e(C, T) = 0` (isolated odd `D`-regular component, `b = 0`)!
    by_cases hiso : ∃ C ∈ Cs, (crossEdges H C S).card = 0 ∧ (crossEdges H C T).card = 0
    · obtain ⟨C, hC, hCS0, hCT0⟩ := hiso
      obtain ⟨K, hKC, hKne, hKconn, hKclosed, hKpar⟩ := exists_conn_odd_subcomp H C S β (hCs_par C hC)
      have hKS0 : (crossEdges H K S).card = 0 :=
        Nat.eq_zero_of_le_zero (hCS0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
      have hKT0 : (crossEdges H K T).card = 0 :=
        Nat.eq_zero_of_le_zero (hCT0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
      have hb0 : bdryDef G D K = 0 := by rw [hbdry_sub C hC K hKC hKclosed, hKS0, hKT0]
      have hKodd : Odd K.card := by
        rw [hKS0, add_zero] at hKpar; exact (Nat.odd_mul.mp hKpar).2
      have hcomp := mk_comp C hC K hKC hKne hKconn hKclosed hKodd
        (fun h => absurd h (Nat.not_odd_iff_even.mpr hDeven)) (by rw [hb0]; omega) (by rw [hb0]; omega)
      refine ⟨[K], by simp, by simp, fun K' hK' => by simp at hK'; subst hK'; exact hcomp,
        Or.inl ⟨hDeven, rfl, fun K' hK' => by simp at hK'; subst hK'; exact hb0⟩⟩
    · -- NO isolated component: every `C ∈ Cs` has `e(C, S) + e(C, T) ≥ 1`, and for `C ∈ Small`,
      -- `e(C, S) ≥ 2` (even!), `e(C, T) = 0`, `α < β`, and `D ≤ (β - α) * Small.card`!
      push Not at hiso
      have hSmall_props : ∀ C ∈ Small,
          (crossEdges H C T).card = 0 ∧ 2 ≤ (crossEdges H C S).card ∧
          α * (crossEdges H C S).card < D ∧ Even (crossEdges H C S).card := by
        intro C hC
        have hCmem := (Finset.mem_filter.mp hC).1
        have hwt : α * (crossEdges H C S).card + β * (crossEdges H C T).card < D := (Finset.mem_filter.mp hC).2
        have hpos : 1 ≤ (crossEdges H C S).card + (crossEdges H C T).card := by
          by_contra h0; push Not at h0
          exact hiso C hCmem (by omega) (by omega)
        have hCT0 : (crossEdges H C T).card = 0 := by
          by_contra hne
          have h1 : β ≤ β * (crossEdges H C T).card := Nat.le_mul_of_pos_right β (by omega)
          have hCS0 : (crossEdges H C S).card = 0 := by
            by_contra hne2
            have h2 : α ≤ α * (crossEdges H C S).card := Nat.le_mul_of_pos_right α (by omega)
            omega
          -- If `e(C, S) = 0` and `e(C, T) ≥ 1`: `Odd (β * C.card)` => `Odd C.card`!
          -- Then `D * C.card = 2 * e(C) + e(C, T)` => `Even (e(C, T))` => `e(C, T) ≥ 2` => `β * e(C, T) ≥ 2 * β ≥ D`!
          have hKpar := hCs_par C hCmem
          rw [hCS0, add_zero] at hKpar
          have hCodd : Odd C.card := (Nat.odd_mul.mp hKpar).2
          have hbdry : bdryDef G D C = (crossEdges H C T).card := by
            rw [hbdry_sub C hCmem C Subset.rfl (fun _ _ _ hv _ => hv), hCS0, zero_add]
          have hCdegG : ∀ v ∈ C, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v hv)).1
          have hdegIn_le : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
            have : degIn G C v ≤ G.degree v := by
              rw [← G.card_neighborFinset_eq_degree]; unfold degIn
              exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
            rw [hCdegG v hv] at this; exact this
          have hpar := (deficit_parity G D C hdegIn_le).1
          have hble := (deficit_parity G D C hdegIn_le).2
          change Even (D * C.card - bdryDef G D C) at hpar
          change bdryDef G D C ≤ D * C.card at hble
          rw [hbdry] at hpar hble
          rcases hDeven with ⟨r, hr⟩; rcases hpar with ⟨q, hq⟩
          have hmul : (r + r) * C.card = 2 * (r * C.card) := by ring
          rw [hr, hmul] at hq hble
          have hCT2 : 2 ≤ (crossEdges H C T).card := by omega
          have : 2 * β ≤ β * (crossEdges H C T).card := by rw [mul_comm]; exact Nat.mul_le_mul_left β hCT2
          omega
        -- Now `e(C, T) = 0` and `e(C, S) ≥ 1`, with `α * e(C, S) < D`!
        have hCS_pos : 1 ≤ (crossEdges H C S).card := by omega
        -- Check parity of `e(C, S)`! `D` even => `D * C.card = 2 * e(C) + e(C, S)` => `Even (e(C, S))`!
        have hCS_ev : Even (crossEdges H C S).card := by
          have hbdry : bdryDef G D C = (crossEdges H C S).card := by
            rw [hbdry_sub C hCmem C Subset.rfl (fun _ _ _ hv _ => hv), hCT0, add_zero]
          have hCdegG : ∀ v ∈ C, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v hv)).1
          have hdegIn_le : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
            have : degIn G C v ≤ G.degree v := by
              rw [← G.card_neighborFinset_eq_degree]; unfold degIn
              exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
            rw [hCdegG v hv] at this; exact this
          have hpar := (deficit_parity G D C hdegIn_le).1
          have hble := (deficit_parity G D C hdegIn_le).2
          change Even (D * C.card - bdryDef G D C) at hpar
          change bdryDef G D C ≤ D * C.card at hble
          rw [hbdry] at hpar hble
          rcases hDeven with ⟨r, hr⟩; rcases hpar with ⟨q, hq⟩
          have hmul : (r + r) * C.card = 2 * (r * C.card) := by ring
          rw [hr, hmul] at hq hble
          exact ⟨r * C.card - q, by omega⟩
        have hCS2 : 2 ≤ (crossEdges H C S).card := by rcases hCS_ev with ⟨r, hr⟩; omega
        rw [hCT0, mul_zero, add_zero] at hwt
        exact ⟨hCT0, hCS2, hwt, hCS_ev⟩
      -- Count bound: `D ≤ (β - α) * Small.card`!
      have hSmall_count : D ≤ (β - α) * Small.card ∧ α < β := by
        have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
          have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges H S Y).card + β * (crossEdges H T Y).card := by
            dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have h1' := Nat.mul_le_mul_left α hsum_CS
            have h2' := Nat.mul_le_mul_left β hsum_CT
            omega
          have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges H S Y).card + (β : ℤ) * (crossEdges H T Y).card := by
            exact_mod_cast h1
          have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
          rw [hsum] at hA_ineq
          nlinarith only [h1z, hA_ineq, hA_le, hD0]
        have hsum_wt_lb : 2 * α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
          have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
            rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
          have h1 : 2 * α * Small.card ≤ ∑ C ∈ Small, wt C := by
            calc 2 * α * Small.card = ∑ _C ∈ Small, (2 * α) := by simp [mul_comm]
              _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => by
                  have ⟨hCT0, hCS2, _, _⟩ := hSmall_props C hC
                  dsimp only [wt]; rw [hCT0, mul_zero, add_zero]
                  rw [mul_comm 2 α]; exact Nat.mul_le_mul_left α hCS2)
          have h2 : D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs \ Small, wt C := by
            have hcard : (Cs \ Small).card = Cs.card - Small.card := by
              have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => wt C < D) Cs)
              change (Cs \ Small).card + Small.card = Cs.card at this; omega
            calc D * (Cs.card - Small.card) = ∑ _C ∈ Cs \ Small, D := by rw [← hcard]; simp [mul_comm]
              _ ≤ ∑ C ∈ Cs \ Small, wt C := Finset.sum_le_sum (fun C hC => by
                  have hnot : ¬ (wt C < D) := fun h => (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, h⟩)
                  omega)
          omega
        have hsub_le : Small.card ≤ Cs.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hsum_wt_lb_z : 2 * (α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
          have hz : ((2 * α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
          zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
        have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by exact_mod_cast hsum.symm
        have hres : (D : ℤ) ≤ ((β : ℤ) - (α : ℤ)) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
        have hlt : α < β := by
          by_contra hge; push Not at hge
          have : (β : ℤ) - (α : ℤ) ≤ 0 := by omega
          have hS0 : (0 : ℤ) ≤ (Small.card : ℤ) := Nat.cast_nonneg _
          have : ((β : ℤ) - (α : ℤ)) * (Small.card : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hS0
          omega
        have hresN : D ≤ (β - α) * Small.card := by
          have : ((D : ℤ) ≤ (((β - α) * Small.card : ℕ) : ℤ)) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega)]; exact hres
          exact_mod_cast this
        exact ⟨hresN, hlt⟩
      have hSmall_ge2 : 2 ≤ Small.card := by
        by_contra hlt; push Not at hlt
        have : Small.card ≤ 1 := by omega
        have : (β - α) * Small.card ≤ β - α := by simpa using Nat.mul_le_mul_left (β - α) this
        omega
      -- Inside each `C ∈ Small`, pick an odd-parity connected subcomponent `K(C) ⊆ C`!
      have hpick : ∀ C : {C // C ∈ Small}, ∃ K : Finset (Fin N), K ⊆ C.1 ∧
          LovaszComp G D α β K ∧ (bdryDef G D K = 0 ∨ 2 ≤ bdryDef G D K) := by
        rintro ⟨C, hC⟩
        have hCmem := (Finset.mem_filter.mp hC).1
        have ⟨hCT0, _, hαCS, _⟩ := hSmall_props C hC
        obtain ⟨K, hKC, hKne, hKconn, hKclosed, hKpar⟩ := exists_conn_odd_subcomp H C S β (hCs_par C hCmem)
        have hKT0 : (crossEdges H K T).card = 0 :=
          Nat.eq_zero_of_le_zero (hCT0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
            simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
        have hKS_le : (crossEdges H K S).card ≤ (crossEdges H C S).card :=
          Finset.card_le_card (fun ⟨u, w⟩ hp => by
            simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩)
        have hb_eq : bdryDef G D K = (crossEdges H K S).card := by
          rw [hbdry_sub C hCmem K hKC hKclosed, hKT0, add_zero]
        have hab_lt : α * bdryDef G D K < D := lt_of_le_of_lt (by rw [hb_eq]; exact Nat.mul_le_mul_left α hKS_le) hαCS
        have hb_lt : bdryDef G D K < D := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hα) hab_lt
        -- Parity of `bdryDef G D K`: since `D` is even, `bdryDef G D K` is EVEN, so `Odd (β * K.card + b)` => `Odd K.card`!
        have hKdegG : ∀ v ∈ K, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v (hKC hv))).1
        have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
          have : degIn G K v ≤ G.degree v := by
            rw [← G.card_neighborFinset_eq_degree]; unfold degIn
            exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
          rw [hKdegG v hv] at this; exact this
        have hpar_b := (deficit_parity G D K hdegIn_le).1
        have hble_b := (deficit_parity G D K hdegIn_le).2
        change Even (D * K.card - bdryDef G D K) at hpar_b
        change bdryDef G D K ≤ D * K.card at hble_b
        have hb_even : Even (bdryDef G D K) := by
          rcases hDeven with ⟨r, hr⟩; rcases hpar_b with ⟨q, hq⟩
          have hmul : D * K.card = 2 * (r * K.card) := by rw [hr]; ring
          rw [hmul] at hq hble_b
          exact ⟨r * K.card - q, by omega⟩
        have hKodd : Odd K.card := by
          rw [← hb_eq] at hKpar
          rcases hb_even with ⟨r, hr⟩
          have h1 : Odd (β * K.card) := by rcases hKpar with ⟨q, hq⟩; exact ⟨q - r, by omega⟩
          exact (Nat.odd_mul.mp h1).2
        have hcomp := mk_comp C hCmem K hKC hKne hKconn hKclosed hKodd
          (fun h => absurd h (Nat.not_odd_iff_even.mpr hDeven)) hab_lt hb_lt
        refine ⟨K, hKC, hcomp, ?_⟩
        rcases hb_even with ⟨r, hr⟩; omega
      choose fK hfK_sub hfK_comp hfK_b using hpick
      -- If ANY `C ∈ Small` gave `bdryDef G D (fK C) = 0`, return `[fK C]` directly!
      by_cases hex0 : ∃ C : {C // C ∈ Small}, bdryDef G D (fK C) = 0
      · obtain ⟨C, hC0⟩ := hex0
        refine ⟨[fK C], by simp, by simp, fun K' hK' => by simp at hK'; subst hK'; exact hfK_comp C,
          Or.inl ⟨hDeven, rfl, fun K' hK' => by simp at hK'; subst hK'; exact hC0⟩⟩
      · push Not at hex0
        let L := Small.attach.toList.map fK
        have hdisj_f : ∀ C₁ C₂ : {C // C ∈ Small}, C₁ ≠ C₂ → Disjoint (fK C₁) (fK C₂) := fun C₁ C₂ hne =>
          Disjoint.mono (hfK_sub C₁) (hfK_sub C₂)
            (hCs_disj (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 (fun h => hne (Subtype.ext h)))
        have hf_inj : Function.Injective fK := fun C₁ C₂ heq => by
          by_contra hne
          have hd := hdisj_f C₁ C₂ hne
          rw [heq, Finset.disjoint_self_iff_empty] at hd
          have hneK : (fK C₂).Nonempty := Finset.card_pos.mp (by rw [lovaszComp_card_eq (hfK_comp C₂)]; omega)
          exact hneK.ne_empty hd
        have hL_nodup : L.Nodup := (Finset.nodup_toList _).map hf_inj
        have hL_disj : L.Pairwise Disjoint :=
          List.pairwise_map.mpr ((Finset.nodup_toList _).imp_of_mem (fun {a b} _ _ hne => hdisj_f a b hne))
        have hL_len : L.length = Small.card := by simp [L]
        refine ⟨L, hL_nodup, hL_disj, ?_, Or.inr (Or.inr ⟨hDeven, hSmall_count.2, by rw [hL_len]; exact hSmall_count.1,
          by omega, ?_⟩)⟩
        · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩; exact hfK_comp C
        · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩
          exact (hfK_b C).resolve_left (hex0 C)
  · -- ODD `D`: `Odd α`, `Even β`!
    obtain ⟨hα_odd, hβ_even⟩ := hpar_orient.1 hDodd
    have hCS_odd : ∀ C ∈ Cs, Odd (crossEdges H C S).card := by
      intro C hC; rcases hCs_par C hC with ⟨r, hr⟩; rcases hβ_even with ⟨b, hb⟩
      rw [hb] at hr; have hmul : (b + b) * C.card = 2 * (b * C.card) := by ring
      rw [hmul] at hr; exact ⟨r - b * C.card, by omega⟩
    have hSmall_props : ∀ C ∈ Small,
        1 ≤ (crossEdges H C S).card ∧ (crossEdges H C T).card = 0 ∧ α * (crossEdges H C S).card < D := by
      intro C hC
      have hCmem := (Finset.mem_filter.mp hC).1
      have hwt : α * (crossEdges H C S).card + β * (crossEdges H C T).card < D := (Finset.mem_filter.mp hC).2
      have hCS1 : 1 ≤ (crossEdges H C S).card := by rcases hCS_odd C hCmem with ⟨r, hr⟩; omega
      have hCT0 : (crossEdges H C T).card = 0 := by
        by_contra hne
        have h1 : α ≤ α * (crossEdges H C S).card := Nat.le_mul_of_pos_right α hCS1
        have h2 : β ≤ β * (crossEdges H C T).card := Nat.le_mul_of_pos_right β (by omega)
        omega
      rw [hCT0, mul_zero, add_zero] at hwt
      exact ⟨hCS1, hCT0, hwt⟩
    have hSmall_count : D ≤ β * Small.card := by
      have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
        have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges H S Y).card + β * (crossEdges H T Y).card := by
          dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have h1' := Nat.mul_le_mul_left α hsum_CS
          have h2' := Nat.mul_le_mul_left β hsum_CT
          omega
        have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges H S Y).card + (β : ℤ) * (crossEdges H T Y).card := by
          exact_mod_cast h1
        have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
        rw [hsum] at hA_ineq
        nlinarith only [h1z, hA_ineq, hA_le, hD0]
      have hsum_wt_lb : α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
        have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
          rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
        have h1 : α * Small.card ≤ ∑ C ∈ Small, wt C := by
          calc α * Small.card = ∑ _C ∈ Small, α := by simp [mul_comm]
            _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => by
                have ⟨hCS1, hCT0, _⟩ := hSmall_props C hC
                dsimp only [wt]; rw [hCT0, mul_zero, add_zero]
                exact Nat.le_mul_of_pos_right α hCS1)
        have h2 : D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs \ Small, wt C := by
          have hcard : (Cs \ Small).card = Cs.card - Small.card := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => wt C < D) Cs)
            change (Cs \ Small).card + Small.card = Cs.card at this; omega
          calc D * (Cs.card - Small.card) = ∑ _C ∈ Cs \ Small, D := by rw [← hcard]; simp [mul_comm]
            _ ≤ ∑ C ∈ Cs \ Small, wt C := Finset.sum_le_sum (fun C hC => by
                have hnot : ¬ (wt C < D) := fun h => (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, h⟩)
                omega)
        omega
      have hsub_le : Small.card ≤ Cs.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hsum_wt_lb_z : (α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
        have hz : ((α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
        zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
      have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by exact_mod_cast hsum.symm
      have hres : (D : ℤ) ≤ (β : ℤ) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
      exact_mod_cast hres
    have hSmall_ge2 : 2 ≤ Small.card := by
      by_contra hlt; push Not at hlt
      have : Small.card ≤ 1 := by omega
      have : β * Small.card ≤ β := by simpa using Nat.mul_le_mul_left β this
      omega
    have hpick : ∀ C : {C // C ∈ Small}, ∃ K : Finset (Fin N), K ⊆ C.1 ∧
        LovaszComp G D α β K ∧ 1 ≤ bdryDef G D K := by
      rintro ⟨C, hC⟩
      have hCmem := (Finset.mem_filter.mp hC).1
      have ⟨_, hCT0, hαCS⟩ := hSmall_props C hC
      obtain ⟨K, hKC, hKne, hKconn, hKclosed, hKpar⟩ := exists_conn_odd_subcomp H C S β (hCs_par C hCmem)
      have hKT0 : (crossEdges H K T).card = 0 :=
        Nat.eq_zero_of_le_zero (hCT0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
      have hKS_le : (crossEdges H K S).card ≤ (crossEdges H C S).card :=
        Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩)
      have hb_eq : bdryDef G D K = (crossEdges H K S).card := by
        rw [hbdry_sub C hCmem K hKC hKclosed, hKT0, add_zero]
      have hab_lt : α * bdryDef G D K < D := lt_of_le_of_lt (by rw [hb_eq]; exact Nat.mul_le_mul_left α hKS_le) hαCS
      have hb_lt : bdryDef G D K < D := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hα) hab_lt
      have hb_odd : Odd (bdryDef G D K) := by
        rw [hb_eq]; rcases hKpar with ⟨r, hr⟩; rcases hβ_even with ⟨b, hb⟩
        rw [hb] at hr; have hmul : (b + b) * K.card = 2 * (b * K.card) := by ring
        rw [hmul] at hr; exact ⟨r - b * K.card, by omega⟩
      have hb_pos : 1 ≤ bdryDef G D K := by rcases hb_odd with ⟨r, hr⟩; omega
      have hKdegG : ∀ v ∈ K, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v (hKC hv))).1
      have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
        have : degIn G K v ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; unfold degIn
          exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
        rw [hKdegG v hv] at this; exact this
      have hpar_K := (deficit_parity G D K hdegIn_le).1
      have hble_K := (deficit_parity G D K hdegIn_le).2
      change Even (D * K.card - bdryDef G D K) at hpar_K
      change bdryDef G D K ≤ D * K.card at hble_K
      have hKodd : Odd K.card := by
        rcases hDodd with ⟨d, hd⟩; rcases hb_odd with ⟨r, hr⟩; rcases hpar_K with ⟨q, hq⟩
        by_contra hnot; rcases Nat.not_odd_iff_even.mp hnot with ⟨t, ht⟩
        have hmul : D * K.card = 2 * ((2 * d + 1) * t) := by rw [hd, ht]; ring
        rw [hmul, hr] at hq hble_K; omega
      have hKge1 : D + 1 ≤ K.card := card_ge_succ_of_deficit_lt G D K hKne hdegIn_le hb_lt
      have hKge2 : D + 2 ≤ K.card := by
        rcases hDodd with ⟨d, hd⟩; rcases hKodd with ⟨t, ht⟩; omega
      have hcomp := mk_comp C hCmem K hKC hKne hKconn hKclosed hKodd (fun _ => hKge2) hab_lt hb_lt
      exact ⟨K, hKC, hcomp, hb_pos⟩
    choose fK hfK_sub hfK_comp hfK_b using hpick
    let L := Small.attach.toList.map fK
    have hdisj_f : ∀ C₁ C₂ : {C // C ∈ Small}, C₁ ≠ C₂ → Disjoint (fK C₁) (fK C₂) := fun C₁ C₂ hne =>
      Disjoint.mono (hfK_sub C₁) (hfK_sub C₂)
        (hCs_disj (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 (fun h => hne (Subtype.ext h)))
    have hf_inj : Function.Injective fK := fun C₁ C₂ heq => by
      by_contra hne
      have hd := hdisj_f C₁ C₂ hne
      rw [heq, Finset.disjoint_self_iff_empty] at hd
      have hneK : (fK C₂).Nonempty := Finset.card_pos.mp (by rw [lovaszComp_card_eq (hfK_comp C₂)]; omega)
      exact hneK.ne_empty hd
    have hL_nodup : L.Nodup := (Finset.nodup_toList _).map hf_inj
    have hL_disj : L.Pairwise Disjoint :=
      List.pairwise_map.mpr ((Finset.nodup_toList _).imp_of_mem (fun {a b} _ _ hne => hdisj_f a b hne))
    have hL_len : L.length = Small.card := by simp [L]
    refine ⟨L, hL_nodup, hL_disj, ?_, Or.inr (Or.inl ⟨hDodd, by rw [hL_len]; exact hSmall_count, by omega, ?_⟩)⟩
    · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩; exact hfK_comp C
    · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩; exact hfK_b C

/-! ### Telescoping `d_drop(K)` Bounds for `tauAB` under `delIntEdges` -/

/-- **1-Vertex `tauAB` Drop when `b(K) ≤ 1`** (from edge-minimality of `LovaszComp`):
If `hK : LovaszComp G D α β K` has `bdryDef G D K ≤ 1`, then `tauAB G α β ≤ tauAB (delIntEdges G K) α β + 1`! -/
theorem tauAB_delIntEdges_drop_b_le_one {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {K : Finset (Fin N)} (_hsum : α + β = D) (hK : LovaszComp G D α β K) (hb1 : bdryDef G D K ≤ 1) :
    tauAB G α β ≤ tauAB (delIntEdges G K) α β + 1 := by
  obtain ⟨U, ⟨R', hR'le, hR'deg, hB'deg⟩, hUcard⟩ := exists_min_tauAB (delIntEdges G K) α β
  -- Pick the 1 vertex `v₀ ∈ K` to delete: if `b = 0`, any `v₀ ∈ K`; if `b = 1`, the unique boundary vertex `v₀ ∈ K`!
  have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at this; exact this
  have hex_v0 : ∃ v₀ ∈ K, HasABColoring (deleteVertsEdges (inducedOn G K) {v₀}) α β ∧
      ∀ v ∈ K, v ≠ v₀ → degIn G K v = D := by
    by_cases hb0 : bdryDef G D K = 0
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [lovaszComp_card_eq hK]; omega : 0 < K.card)
      refine ⟨v₀, hv₀, hK.hcol_b0 hb0 v₀ hv₀, fun v hv _ => ?_⟩
      have h0 : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      have := hdegIn_le v hv; omega
    · have hb_eq1 : bdryDef G D K = 1 := by omega
      have hex : ∃ v₀ ∈ K, degIn G K v₀ < D := by
        by_contra hall; push Not at hall
        have : bdryDef G D K = 0 := Finset.sum_eq_zero (fun v hv => by have := hall v hv; omega)
        omega
      obtain ⟨v₀, hv₀, hv₀_lt⟩ := hex
      refine ⟨v₀, hv₀, hasABColoring_mono (deleteVertsEdges_le _ _) (hK.hcol_bpos (by omega)), fun v hv hne => ?_⟩
      have hpair : (D - degIn G K v₀) + (D - degIn G K v) ≤ bdryDef G D K := by
        unfold bdryDef
        have hsub : ({v₀, v} : Finset (Fin N)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv₀; exact hv
        have := Finset.sum_le_sum_of_subset (f := fun x => D - degIn G K x) hsub
        rwa [Finset.sum_pair hne.symm] at this
      have := hdegIn_le v hv; omega
  obtain ⟨v₀, hv₀K, ⟨RK, hRKle, hRKdeg, hBKdeg⟩, hother_full⟩ := hex_v0
  -- In `deleteVertsEdges G (insert v₀ U)`, EVERY vertex `v ∈ K \ {v₀}` has NO edges leaving `K`!
  have hno_cross : ∀ v ∈ K, v ≠ v₀ → ∀ w : Fin N, G.Adj v w → w ∈ K := by
    intro v hv hne w hadj
    have hfull := hother_full v hv hne
    have hsub : K.filter (G.Adj v) ⊆ G.neighborFinset v := fun z hz => by
      rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hz).2
    have heq : K.filter (G.Adj v) = G.neighborFinset v := Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree, hK.hdeg_G v hv]; exact hfull.symm.le)
    have hw_nb : w ∈ K.filter (G.Adj v) := by rw [heq, mem_neighborFinset]; exact hadj
    exact (Finset.mem_filter.mp hw_nb).1
  set U' := insert v₀ U
  let G' := deleteVertsEdges G U'
  -- Color `G'` by `RK ⊔ R'` restricted to `G'`!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧ (RK.Adj x y ∨ R'.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun a => a.symm) (fun b => b.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hcol : HasABColoring G' α β := by
    refine ⟨R, hRle, fun v => ?_, fun v => ?_⟩
    · by_cases hvK : v ∈ K
      · by_cases hv0 : v = v₀
        · subst hv0
          have h0 : R.degree v = 0 := by
            rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 (Finset.mem_insert_self _ _)
          omega
        · have hsub : R.neighborFinset v ⊆ RK.neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with h1 | h2
            · exact h1
            · exfalso
              have hwK := hno_cross v hvK hv0 w hw.1.1
              have hdel := (hR'le h2).1
              rw [delIntEdges_adj] at hdel; exact hdel.2 ⟨hvK, hwK⟩
          rw [← R.card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) (by rw [RK.card_neighborFinset_eq_degree]; exact hRKdeg v)
      · have hsub : R.neighborFinset v ⊆ R'.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw.2 with h1 | h2
          · exfalso; exact hvK (hRKle h1).1.1
          · exact h2
        rw [← R.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [R'.card_neighborFinset_eq_degree]; exact hR'deg v)
    · by_cases hvK : v ∈ K
      · by_cases hv0 : v = v₀
        · subst hv0
          have h0 : (G' \ R).degree v = 0 := by
            rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1.2.1 (Finset.mem_insert_self _ _)
          omega
        · have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (inducedOn G K) {v₀} \ RK).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset, sdiff_adj] at hw ⊢
            have hwK := hno_cross v hvK hv0 w hw.1.1
            have hw0 : w ≠ v₀ := fun h => hw.1.2.2 (by rw [h]; exact Finset.mem_insert_self _ _)
            exact ⟨⟨⟨hvK, hwK, hw.1.1⟩, by simp [hv0], by simp [hw0]⟩, fun hRK => hw.2 ⟨hw.1, Or.inl hRK⟩⟩
          rw [← (G' \ R).card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub)
            (by rw [(deleteVertsEdges (inducedOn G K) {v₀} \ RK).card_neighborFinset_eq_degree]; exact hBKdeg v)
      · have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (delIntEdges G K) U \ R').neighborFinset v := fun w hw => by
          rw [mem_neighborFinset, sdiff_adj] at hw ⊢
          have hvU : v ∉ U := fun h => hw.1.2.1 (Finset.mem_insert_of_mem h)
          have hwU : w ∉ U := fun h => hw.1.2.2 (Finset.mem_insert_of_mem h)
          refine ⟨⟨?_, hvU, hwU⟩, fun hR' => hw.2 ⟨hw.1, Or.inr hR'⟩⟩
          rw [delIntEdges_adj]; exact ⟨hw.1.1, fun h => hvK h.1⟩
        rw [← (G' \ R).card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub)
          (by rw [(deleteVertsEdges (delIntEdges G K) U \ R').card_neighborFinset_eq_degree]; exact hB'deg v)
  have hle := tauAB_le_of_coloring hcol
  have hcard : U'.card ≤ U.card + 1 := Finset.card_insert_le v₀ U
  rw [hUcard] at hcard; exact le_trans hle hcard

/-- **Universal `(1, D - 1)` `tauAB` Drop Bound via `usd_general` and `usd_D4`**:
For any `K` with `LovaszComp G D 1 (D - 1) K` (`D ≥ 4`):
1. `tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + (D - bdryDef G D K) / 2 + ((K.card - 1) / 2 - domNumOn G K)`,
2. If `D = 4`: `tauAB G 1 3 ≤ tauAB (delIntEdges G K) 1 3 + ((K.card - 1) / 2 - domNumOn G K)`. -/
theorem tauAB_delIntEdges_drop_usd {N : ℕ} {G : SimpleGraph (Fin N)} {D : ℕ} (hD : 4 ≤ D)
    {K : Finset (Fin N)} (hK : LovaszComp G D 1 (D - 1) K) :
    tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + (D - bdryDef G D K) / 2 + ((K.card - 1) / 2 - domNumOn G K) ∧
    (D = 4 → tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + ((K.card - 1) / 2 - domNumOn G K)) := by
  obtain ⟨U, ⟨R', hR'le, hR'deg, hB'deg⟩, hUcard⟩ := exists_min_tauAB (delIntEdges G K) 1 (D - 1)
  -- Define `R_bdry` = vertices of `K \ U` that have a Red incident edge in `R'` (necessarily a boundary edge!).
  let R_bdry : Finset (Fin N) := (K \ U).filter (fun v => ∃ w : Fin N, R'.Adj v w)
  have hRK : R_bdry ⊆ K := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hR_lt : ∀ v ∈ R_bdry, degIn G K v < D := by
    intro v hv
    have hvK : v ∈ K := hRK hv
    obtain ⟨w, hwR'⟩ := (Finset.mem_filter.mp hv).2
    have hdel := (hR'le hwR').1
    rw [delIntEdges_adj] at hdel
    have hw_notK : w ∉ K := fun hwK => hdel.2 ⟨hvK, hwK⟩
    have hsub : K.filter (G.Adj v) ⊆ (G.neighborFinset v).erase w := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hzK, hadj⟩
      exact Finset.mem_erase.mpr ⟨fun h => hw_notK (h ▸ hzK), (mem_neighborFinset _ _ _).mpr hadj⟩
    have hle := Finset.card_le_card hsub
    have hw_nb : w ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hdel.1
    rw [Finset.card_erase_of_mem hw_nb, G.card_neighborFinset_eq_degree, hK.hdeg_G v hvK] at hle
    change (K.filter (G.Adj v)).card < D; omega
  -- Take a maximum matching `M_K` of `inducedOn G (K \ R_bdry)` and let `U_unm` = unmatched vertices of `K \ R_bdry`!
  set H₁ := inducedOn G (K \ R_bdry)
  obtain ⟨M_K, hMKle, hMKdeg, hMKcard⟩ := hasMatchingOfSize_matchingNum H₁
  let U_unm : Finset (Fin N) := (K \ R_bdry).filter (fun v => M_K.degree v = 0)
  have hUnm_card : U_unm.card = (K \ R_bdry).card - 2 * matchingNum H₁ := by
    have hdeg_out : ∀ v ∉ K \ R_bdry, M_K.degree v = 0 := fun v hv => by
      rw [← M_K.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw; exact hv (hMKle hw).1
    have hhand := M_K.sum_degrees_eq_twice_card_edges
    have hMcard' : M_K.edgeFinset.card = matchingNum H₁ := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]; exact hMKcard
    rw [hMcard', ← Finset.sum_subset (Finset.subset_univ (K \ R_bdry)) (fun v _ hv => hdeg_out v hv)] at hhand
    have hsum1 : ∑ v ∈ K \ R_bdry, M_K.degree v = ((K \ R_bdry).filter (fun v => M_K.degree v ≠ 0)).card := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun v => M_K.degree v ≠ 0) (K \ R_bdry))
        (fun v hv hnot => by simp only [Finset.mem_filter, hv, true_and, not_not] at hnot; exact hnot)]
      calc ∑ v ∈ (K \ R_bdry).filter (fun v => M_K.degree v ≠ 0), M_K.degree v
          = ∑ _v ∈ (K \ R_bdry).filter (fun v => M_K.degree v ≠ 0), 1 := Finset.sum_congr rfl (fun v hv => by
              have := hMKdeg v; have := (Finset.mem_filter.mp hv).2; omega)
        _ = _ := by simp
    have hpart := Finset.card_filter_add_card_filter_not (s := K \ R_bdry) (fun v => M_K.degree v = 0)
    change U_unm.card + ((K \ R_bdry).filter (fun v => M_K.degree v ≠ 0)).card = (K \ R_bdry).card at hpart
    omega
  -- Now color `G' = deleteVertsEdges G (U ∪ U_unm)` with Red = `(R' ⊔ M_K) ⊓ G'`!
  set U' := U ∪ U_unm
  let G' := deleteVertsEdges G U'
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧ (R'.Adj x y ∨ M_K.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun a => a.symm) (fun b => b.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hcol : HasABColoring G' 1 (D - 1) := by
    refine ⟨R, fun _ _ h => h.1, fun v => ?_, fun v => ?_⟩
    · -- Red degree `≤ 1`:
      by_cases hvK : v ∈ K
      · by_cases hvU : v ∈ U
        · have h0 : R.degree v = 0 := by
            rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 (Finset.mem_union_left _ hvU)
          omega
        · by_cases hvR : v ∈ R_bdry
          · -- `v ∈ R_bdry`: NO edges in `M_K`, so `R.neighborFinset v ⊆ R'.neighborFinset v`!
            have hsub : R.neighborFinset v ⊆ R'.neighborFinset v := fun w hw => by
              rw [mem_neighborFinset] at hw ⊢
              rcases hw.2 with h1 | h2
              · exact h1
              · exfalso; exact (Finset.mem_sdiff.mp (hMKle h2).1).2 hvR
            rw [← R.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card hsub) (by rw [R'.card_neighborFinset_eq_degree]; exact hR'deg v)
          · -- `v ∈ K \ (U ∪ R_bdry)`: NO edges in `R'`, so `R.neighborFinset v ⊆ M_K.neighborFinset v`!
            have hsub : R.neighborFinset v ⊆ M_K.neighborFinset v := fun w hw => by
              rw [mem_neighborFinset] at hw ⊢
              rcases hw.2 with h1 | h2
              · exfalso; exact hvR (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvK, hvU⟩, ⟨w, h1⟩⟩)
              · exact h2
            rw [← R.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card hsub) (by rw [M_K.card_neighborFinset_eq_degree]; exact hMKdeg v)
      · -- `v ∉ K`: NO edges in `M_K`, so `R.neighborFinset v ⊆ R'.neighborFinset v`!
        have hsub : R.neighborFinset v ⊆ R'.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw.2 with h1 | h2
          · exact h1
          · exfalso; exact hvK (Finset.mem_sdiff.mp (hMKle h2).1).1
        rw [← R.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [R'.card_neighborFinset_eq_degree]; exact hR'deg v)
    · -- Blue degree `≤ D - 1`:
      by_cases hvU' : v ∈ U'
      · have h0 : (G' \ R).degree v = 0 := by
          rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1.2.1 hvU'
        omega
      · have hvU : v ∉ U := fun h => hvU' (Finset.mem_union_left _ h)
        have hvUnm : v ∉ U_unm := fun h => hvU' (Finset.mem_union_right _ h)
        by_cases hvK : v ∈ K
        · -- `v ∈ K \ U'`: show EITHER `G'.degree v < D` OR `1 ≤ R.degree v` (since `G'.degree v = R.degree v + (G' \ R).degree v`)!
          have hdeg_split : R.degree v + (G' \ R).degree v = G'.degree v := by
            rw [← R.card_neighborFinset_eq_degree, ← (G' \ R).card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
            have hunion : R.neighborFinset v ∪ (G' \ R).neighborFinset v = G'.neighborFinset v := by
              ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
              constructor
              · rintro (h | ⟨h, _⟩); exact h.1; exact h
              · intro h; by_cases hR : R.Adj v w; exact Or.inl hR; exact Or.inr ⟨h, hR⟩
            have hdisj : Disjoint (R.neighborFinset v) ((G' \ R).neighborFinset v) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              rw [mem_neighborFinset] at h1; rw [mem_neighborFinset, sdiff_adj] at h2; exact h2.2 h1
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hG'le : G'.degree v ≤ D := by rw [← hK.hdeg_G v hvK]; exact deleteVertsEdges_degree_le G U' v
          by_cases hvR : v ∈ R_bdry
          · -- `v ∈ R_bdry`: has a Red neighbor `w` in `R'`, so `w ∉ U` AND `w ∉ K` (hence `w ∉ U_unm`), so `R.Adj v w`!
            obtain ⟨w, hwR'⟩ := (Finset.mem_filter.mp hvR).2
            have hwG : G.Adj v w := (hR'le hwR').1.1
            have hw_notU : w ∉ U := (hR'le hwR').2.2
            have hw_notK : w ∉ K := fun hwK => (delIntEdges_adj G K v w).mp (hR'le hwR').1 |>.2 ⟨hvK, hwK⟩
            have hw_notU' : w ∉ U' := fun h => by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hw_notU h1
              · exact hw_notK (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
            have hRpos : 1 ≤ R.degree v := by
              rw [← R.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨⟨hwG, hvU', hw_notU'⟩, Or.inl hwR'⟩⟩
            omega
          · -- `v ∈ K \ (U' ∪ R_bdry)`: `v ∉ U_unm` so `v` has a matched neighbor `w` in `M_K`!
            have hvKR : v ∈ K \ R_bdry := Finset.mem_sdiff.mpr ⟨hvK, hvR⟩
            have hMpos : 0 < M_K.degree v := by
              by_contra h0; push Not at h0
              exact hvUnm (Finset.mem_filter.mpr ⟨hvKR, by omega⟩)
            obtain ⟨w, hwM⟩ := Finset.card_pos.mp (by rwa [M_K.card_neighborFinset_eq_degree])
            rw [mem_neighborFinset] at hwM
            have hwG : G.Adj v w := (hMKle hwM).2.2
            have hw_notUnm : w ∉ U_unm := fun h => by
              have h0 := (Finset.mem_filter.mp h).2
              have hpos : 0 < M_K.degree w := by
                rw [← M_K.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hwM.symm⟩
              omega
            by_cases hwU : w ∈ U
            · -- `w ∈ U ⊆ U'`, so edge `(v, w)` is DELETED from `G'`, hence `G'.degree v ≤ D - 1`!
              have hsub : G'.neighborFinset v ⊆ (G.neighborFinset v).erase w := fun z hz => by
                rw [mem_neighborFinset] at hz
                refine Finset.mem_erase.mpr ⟨fun h => hz.2.2 (h ▸ Finset.mem_union_left _ hwU),
                  (mem_neighborFinset _ _ _).mpr hz.1⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hwG),
                  G.card_neighborFinset_eq_degree, hK.hdeg_G v hvK, G'.card_neighborFinset_eq_degree] at hle
              omega
            · -- `w ∉ U'`, so `R.Adj v w` survives in `R`!
              have hw_notU' : w ∉ U' := fun h => (Finset.mem_union.mp h).elim hwU hw_notUnm
              have hRpos : 1 ≤ R.degree v := by
                rw [← R.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨⟨hwG, hvU', hw_notU'⟩, Or.inr hwM⟩⟩
              omega
        · -- `v ∉ K`: `(G' \ R).neighborFinset v ⊆ (deleteVertsEdges (delIntEdges G K) U \ R').neighborFinset v`!
          have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (delIntEdges G K) U \ R').neighborFinset v := fun w hw => by
            rw [mem_neighborFinset, sdiff_adj] at hw ⊢
            have hwU : w ∉ U := fun h => hw.1.2.2 (Finset.mem_union_left _ h)
            refine ⟨⟨?_, hvU, hwU⟩, fun hR' => hw.2 ⟨hw.1, Or.inl hR'⟩⟩
            rw [delIntEdges_adj]; exact ⟨hw.1.1, fun h => hvK h.1⟩
          rw [← (G' \ R).card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub)
            (by rw [(deleteVertsEdges (delIntEdges G K) U \ R').card_neighborFinset_eq_degree]; exact hB'deg v)
  have htau_le : tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + ((K \ R_bdry).card - 2 * matchingNum H₁) := by
    calc tauAB G 1 (D - 1) ≤ U'.card := tauAB_le_of_coloring hcol
      _ ≤ U.card + U_unm.card := Finset.card_union_le U U_unm
      _ = tauAB (delIntEdges G K) 1 (D - 1) + ((K \ R_bdry).card - 2 * matchingNum H₁) := by rw [hUcard, hUnm_card]
  have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at this; exact this
  have husd := usd_general G K R_bdry D ((K.card - 1) / 2) (bdryDef G D K) hD (lovaszComp_card_eq hK)
    hK.hconn hdegIn_le rfl (by have := hK.hb_le; omega) hRK hR_lt
  change (K \ R_bdry).card - 2 * matchingNum H₁ ≤ (D - bdryDef G D K) / 2 + ((K.card - 1) / 2 - domNumOn G K) at husd
  refine ⟨by omega, fun hD4 => ?_⟩
  subst hD4
  have husd4 := usd_D4 G K R_bdry ((K.card - 1) / 2) (bdryDef G 4 K) (lovaszComp_card_eq hK)
    hK.hconn hdegIn_le rfl (by have := hK.hb_le; omega) hRK hR_lt
  change (K \ R_bdry).card - 2 * matchingNum H₁ ≤ (K.card - 1) / 2 - domNumOn G K at husd4
  omega

/-- A sublist of the extracted components suffices for colorability. The unused
component in the final positive-boundary round pays the uniform reserve. -/
def LovaszExtractionReserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (Ks : List (Finset (Fin N))) : Prop :=
  3 ≤ α → 5 ≤ D → ∃ L : List (Finset (Fin N)), L.Sublist Ks ∧
    HasABColoring (delIntEdgesList G L) α β ∧
    (L.map (fun K => max 1 (bdryDef G D K))).sum + (D - 1) / 3 ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum

/-- Strengthened reserve when another component is available. Every specified
component may withhold its credit while the others cover the coloring charge. -/
def LovaszExtractionOmitReserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (Ks : List (Finset (Fin N))) : Prop :=
  3 ≤ α → 5 ≤ D → ∃ L : List (Finset (Fin N)), L.Sublist Ks ∧
    HasABColoring (delIntEdgesList G L) α β ∧
    (L.map (fun K => max 1 (bdryDef G D K))).sum + (D - 1) / 3 ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    (∀ J ∈ Ks, 2 ≤ Ks.length →
      (L.map (fun K => max 1 (bdryDef G D K))).sum + (D - bdryDef G D J) / 2 ≤
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) ∧
    (L.length < Ks.length ∨ ∀ K ∈ Ks, bdryDef G D K = 0)

private theorem third_bdry_lt {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {K : Finset (Fin N)} (hα : 3 ≤ α) (hK : LovaszComp G D α β K) :
    3 * bdryDef G D K < D :=
  (Nat.mul_le_mul_right _ hα).trans_lt hK.hab_lt

private theorem reserve_charge_le_credit {D b : ℕ} (hD : 5 ≤ D) (hb : 3 * b < D) :
    max 1 b ≤ (D - b) / 2 := by omega

private theorem reserve_le_credit {D b : ℕ} (hb : 3 * b < D) :
    (D - 1) / 3 ≤ (D - b) / 2 := by omega

private theorem reserve_after_zero {D : ℕ} (hD : 5 ≤ D) : 1 + (D - 1) / 3 ≤ D / 2 := by omega

set_option maxHeartbeats 350000 in
/-- **Iterated Edge-Minimal Lovász `Small`-Component Extraction**:
Given `G` with `Δ(G) ≤ D = α + β` (`3 ≤ D`, `1 ≤ α`, `1 ≤ β`) and `¬ HasABColoring G α β`,
extracts a list `Ks` of pairwise disjoint `LovaszComp G D α β` components such that:
1. `HasABColoring (delIntEdgesList G Ks) α β`,
2. `G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard`,
3. Every `v ∈ K ∈ Ks` has `(delIntEdgesList G Ks).degree v ≤ bdryDef G D K < D`,
4. Global USD & structural lower bounds:
   - For `(α, β) = (1, D - 1)`: `tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)` (ALL `D ≥ 3`!),
   - For `D = 4, (α, β) = (1, 3)`: `tauAB G 1 3 ≤ w_tot - γ_tot` AND `5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot`,
   - For `D = 3, (α, β) = (1, 2)`: `tauAB G 1 2 + 1 ≤ Ks.length` AND `e_const = Ks.length`,
   - For ALL `(α, β)`: if `b_tot = 0`, then `tauAB G α β ≤ Ks.length`; if `1 ≤ b_tot`, then `2 ≤ Ks.length`,
     and (`Odd D → D ≤ β * Ks.length`) and (`Even D → α < β ∧ D ≤ (β - α) * Ks.length`)! -/
theorem iterated_lovasz_extraction_with_omit_reserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      LovaszExtractionOmitReserve G D α β Ks ∧
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      HasABColoring (delIntEdgesList G Ks) α β ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let b_tot := (Ks.map (bdryDef G D)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      let γ_tot := (Ks.map (domNumOn G)).sum
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)) ∧
      (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤ w_tot - γ_tot ∧ 5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot) ∧
      (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧ e_const = Ks.length) ∧
      (b_tot = 0 → tauAB G α β ≤ Ks.length) ∧
      (1 ≤ b_tot → 2 ≤ Ks.length ∧ (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) := by
  -- Strong induction on `G.edgeSet.ncard`!
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)),
      G.edgeSet.ncard = m →
      (∀ v : Fin N, G.degree v ≤ D) →
      ¬ HasABColoring G α β →
      ∃ Ks : List (Finset (Fin N)),
        LovaszExtractionOmitReserve G D α β Ks ∧ Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
        (∀ K ∈ Ks, LovaszComp G D α β K) ∧
        HasABColoring (delIntEdgesList G Ks) α β ∧
        (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
        (G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard) ∧
        (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
            ((Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum)) ∧
        (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤
            (Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum ∧
          5 * (Ks.map (domNumOn G)).sum ≤ 2 * (2 * (Ks.map (fun K => (K.card - 1) / 2)).sum + Ks.length) +
            (Ks.map (bdryDef G D)).sum) ∧
        (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum = Ks.length) ∧
        ((Ks.map (bdryDef G D)).sum = 0 → tauAB G α β ≤ Ks.length) ∧
        (1 ≤ (Ks.map (bdryDef G D)).sum → 2 ≤ Ks.length ∧
          (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) by
    obtain ⟨Ks, hreserve, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hmain G.edgeSet.ncard G rfl hdeg hnoCol
    exact ⟨Ks, hreserve, h1, h2, h3, h4, h5, h7, h6, h8, h9, h10, h11, h12⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hdegG hnoG
    -- Priority: extract any isolated `b = 0` `LovaszComp` FIRST (so once none remain, NONE can ever appear in `G₁`!)
    have hstep_extract : ∃ Ks0 : List (Finset (Fin N)),
        Ks0.Nodup ∧ Ks0.Pairwise Disjoint ∧ (∀ K ∈ Ks0, LovaszComp G D α β K) ∧
        ((Even D ∧ Ks0.length = 1 ∧ ∀ K ∈ Ks0, bdryDef G D K = 0) ∨
         (Odd D ∧ D ≤ β * Ks0.length ∧ 2 ≤ Ks0.length ∧ (∀ K ∈ Ks0, 1 ≤ bdryDef G D K) ∧
           (∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K)) ∨
         (Even D ∧ α < β ∧ D ≤ (β - α) * Ks0.length ∧ 2 ≤ Ks0.length ∧ (∀ K ∈ Ks0, 2 ≤ bdryDef G D K) ∧
           (∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K))) := by
      by_cases hex0 : ∃ K : Finset (Fin N), LovaszComp G D α β K ∧ bdryDef G D K = 0
      · obtain ⟨K₀, hK₀, hb₀⟩ := hex0
        have hDev : Even D := by
          have := hK₀.hb_par; rw [hb₀, Nat.sub_zero] at this
          exact Nat.even_iff.mpr this
        exact ⟨[K₀], by simp, by simp, fun K hK => by simp at hK; subst hK; exact hK₀,
          Or.inl ⟨hDev, rfl, fun K hK => by simp at hK; subst hK; exact hb₀⟩⟩
      · push Not at hex0
        have hno0 : ∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K := fun K hK => by
          have := hex0 K hK; omega
        obtain ⟨Ks0, hnd, hd, hc, hk⟩ := lovasz_min_extract_small G D α β hD hα hβ hsum hdegG hnoG hpar_orient
        refine ⟨Ks0, hnd, hd, hc, ?_⟩
        rcases hk with ⟨_, h1, hb0⟩ | ⟨hDo, hcnt, h2, hbp⟩ | ⟨hDe, hlt, hcnt, h2, hbp⟩
        · exfalso
          rcases Ks0 with _ | ⟨K₀, _⟩
          · simp at h1
          · exact absurd (hb0 K₀ (by simp)) (hex0 K₀ (hc K₀ (by simp)))
        · exact Or.inr (Or.inl ⟨hDo, hcnt, h2, hbp, hno0⟩)
        · exact Or.inr (Or.inr ⟨hDe, hlt, hcnt, h2, hbp, hno0⟩)
    obtain ⟨Ks0, hKs0_nodup, hKs0_disj, hKs0_comp, hKs0_kind⟩ := hstep_extract
    have hKs0_ne : Ks0 ≠ [] := by
      rcases hKs0_kind with ⟨_, h1, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨_, _, _, h2, _, _⟩
      · intro h; subst h; simp at h1
      · intro h; subst h; simp at h2
      · intro h; subst h; simp at h2
    -- Extract the first component `K₁ := Ks0.head hKs0_ne`!
    rcases Ks0 with _ | ⟨K₁, Ks_tail⟩
    · exact absurd rfl hKs0_ne
    have hK₁_comp : LovaszComp G D α β K₁ := hKs0_comp K₁ (by simp)
    have hK₁_edges : (inducedOn G K₁).edgeSet.ncard = D * ((K₁.card - 1) / 2) + (D - bdryDef G D K₁) / 2 :=
      lovaszComp_edges hK₁_comp
    have hK₁_edges_pos : 1 ≤ (inducedOn G K₁).edgeSet.ncard := by
      have hec1 : 1 ≤ (D - bdryDef G D K₁) / 2 := by have := hK₁_comp.hb_le; have := hK₁_comp.hb_par; omega
      rw [hK₁_edges]; omega
    set G₁ := delIntEdges G K₁
    have hG₁_edges : G₁.edgeSet.ncard + (inducedOn G K₁).edgeSet.ncard = G.edgeSet.ncard :=
      delIntEdges_edges G K₁
    have hG₁_deg : ∀ v : Fin N, G₁.degree v ≤ D := fun v => by
      by_cases hv : v ∈ K₁
      · have hsp : G₁.degree v + degIn G K₁ v = G.degree v := delIntEdges_degree_inside G K₁ v hv
        rw [hK₁_comp.hdeg_G v hv] at hsp; omega
      · rw [delIntEdges_degree_outside G K₁ v hv]; exact hdegG v
    have hG₁_deg_K₁ : ∀ v ∈ K₁, G₁.degree v ≤ bdryDef G D K₁ := fun v hv => by
      have hsp : G₁.degree v + degIn G K₁ v = G.degree v := delIntEdges_degree_inside G K₁ v hv
      rw [hK₁_comp.hdeg_G v hv] at hsp
      have hle : D - degIn G K₁ v ≤ bdryDef G D K₁ :=
        Finset.single_le_sum (f := fun x => D - degIn G K₁ x) (fun _ _ => Nat.zero_le _) hv
      omega
    -- Helper: for ANY `K` with `LovaszComp G D α β K`, `domNumOn G K ≤ (K.card - 1) / 2`,
    -- and if `D ≥ 4`, `domNumOn G K + (D - 2) / 2 ≤ (K.card - 1) / 2`, and if `D = 4`, `5 * domNumOn G K ≤ 2 * K.card + b`!
    have hdom_le_w : ∀ K : Finset (Fin N), LovaszComp G D α β K →
        domNumOn G K ≤ (K.card - 1) / 2 ∧
        (4 ≤ D → domNumOn G K + (D - 2) / 2 ≤ (K.card - 1) / 2) ∧
        (D = 4 → 5 * domNumOn G K ≤ 2 * K.card + bdryDef G D K) := by
      intro K hK
      have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
        have : degIn G K v ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; unfold degIn
          exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
        rw [hK.hdeg_G v hv] at this; exact this
      have hno_iso : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := fun v hv => by
        have hdef : D - degIn G K v ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
        have hpos : 0 < degIn G K v := by have := hK.hb_le; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      have hore := ore_domination_le_half G K hno_iso
      have hKc := lovaszComp_card_eq hK
      refine ⟨by omega, fun hD4 => ?_, fun hD4 => ?_⟩
      · have hsm := small_comp_domination hD4 G K hKc hK.hge hdegIn_le
          (by change bdryDef G D K ≤ D - 1; have := hK.hb_le; omega)
        have hw_ge : (D - 2) / 2 ≤ (K.card - 1) / 2 := by have := hK.hge; omega
        omega
      · subst hD4
        exact two_factor_domination_D4 G K hdegIn_le
    -- Split: does `G₁` STILL fail `(α, β)`-colorability?
    by_cases hG₁_col : HasABColoring G₁ α β
    · -- FINAL STEP: `G₁ = delIntEdges G K₁` is ALREADY `(α, β)`-colorable!
      -- Extract ALL of `K₁ :: Ks_tail`!
      set Ks := K₁ :: Ks_tail
      have hdel_col : HasABColoring (delIntEdgesList G Ks) α β :=
        hasABColoring_mono (delIntEdgesList_le G₁ Ks_tail) hG₁_col
      -- Since `Ks` are pairwise disjoint, deleting internal edges of `Ks` deletes edges of each `K ∈ Ks` independently!
      have hdel_edges : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
          ∀ (H : SimpleGraph (Fin N)), (∀ K ∈ L, ∀ u ∈ K, ∀ v ∈ K, H.Adj u v ↔ G.Adj u v) →
          H.edgeSet.ncard = (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum + (delIntEdgesList H L).edgeSet.ncard := by
        intro L; induction L with
        | nil => intro _ H _; simp [delIntEdgesList]
        | cons K L' ihL =>
          intro hdisj H hagree
          rcases List.pairwise_cons.mp hdisj with ⟨hK_disj, hL'_disj⟩
          have hEqInd : inducedOn H K = inducedOn G K := by
            ext u v; simp only [inducedOn_adj]
            exact ⟨fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hagree K (by simp) u hu v hv).mp h⟩,
                   fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hagree K (by simp) u hu v hv).mpr h⟩⟩
          have hstep := delIntEdges_edges H K
          rw [hEqInd] at hstep
          have hagree' : ∀ K' ∈ L', ∀ u ∈ K', ∀ v ∈ K', (delIntEdges H K).Adj u v ↔ G.Adj u v := by
            intro K' hK' u hu v hv
            rw [delIntEdges_adj]
            have hu_notK : u ∉ K := Finset.disjoint_right.mp (hK_disj K' hK') hu
            simp only [hu_notK, false_and, not_false_eq_true, and_true]
            exact hagree K' (by simp [hK']) u hu v hv
          have hrec := ihL hL'_disj (delIntEdges H K) hagree'
          simp only [delIntEdgesList, List.map_cons, List.sum_cons] at hrec ⊢
          omega
      have hG_edges_eq : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard := by
        have h1 := hdel_edges Ks hKs0_disj G (fun _ _ _ _ _ _ => Iff.rfl)
        have hsum_ind : (Ks.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
            D * (Ks.map (fun K => (K.card - 1) / 2)).sum + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
          have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G D α β K) →
              (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
              D * (L.map (fun K => (K.card - 1) / 2)).sum + (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons K L' ihL =>
              intro hL
              have hK := hL K (by simp)
              have he := lovaszComp_edges hK
              have hrec := ihL (fun K' hK' => hL K' (by simp [hK']))
              simp only [List.map_cons, List.sum_cons, mul_add]
              rw [he, hrec]; ring
          exact haux Ks hKs0_comp
        omega
      have hdeg_rem : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := by
        intro K hK v hv
        have hKcomp := hKs0_comp K hK
        -- Every edge of `delIntEdgesList G Ks` incident to `v ∈ K` is NOT internal to `K`!
        have hno_int : ∀ w ∈ K, ¬ (delIntEdgesList G Ks).Adj v w := by
          intro w hw
          have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
            intro L hKL; induction L with
            | nil => simp at hKL
            | cons K' L' ihL =>
              intro H
              rcases List.mem_cons.mp hKL with rfl | hmem
              · intro hadj; have h1 := delIntEdgesList_le (delIntEdges H K) L' hadj
                rw [delIntEdges_adj] at h1; exact h1.2 ⟨hv, hw⟩
              · exact ihL hmem (delIntEdges H K')
          exact haux Ks hK G
        have hle_del : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
          rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree, ← (delIntEdges G K).card_neighborFinset_eq_degree]
          refine Finset.card_le_card (fun w hw => ?_)
          rw [mem_neighborFinset] at hw ⊢
          rw [delIntEdges_adj]
          exact ⟨delIntEdgesList_le G Ks hw, fun ⟨_, hwK⟩ => hno_int w hwK hw⟩
        have hsp := delIntEdges_degree_inside G K v hv
        rw [hKcomp.hdeg_G v hv] at hsp
        have hle_b : D - degIn G K v ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
        omega
      -- `tauAB G₁ α β = 0` since `G₁` is `(α, β)`-colorable!
      have htauG₁_0 : tauAB G₁ α β = 0 := by
        have hle : tauAB G₁ α β ≤ (∅ : Finset (Fin N)).card := by
          apply tauAB_le_of_coloring
          exact hasABColoring_mono (deleteVertsEdges_le G₁ ∅) hG₁_col
        simp at hle; exact hle
      -- Helper: `sum (domNumOn G) ≤ sum ((K.card - 1)/2)` over any list of `LovaszComp`!
      have hsum_dom_le : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G D α β K) →
          (L.map (domNumOn G)).sum ≤ (L.map (fun K => (K.card - 1) / 2)).sum ∧
          (4 ≤ D → (L.map (domNumOn G)).sum + L.length * ((D - 2) / 2) ≤ (L.map (fun K => (K.card - 1) / 2)).sum) ∧
          (D = 4 → 5 * (L.map (domNumOn G)).sum ≤ 2 * (2 * (L.map (fun K => (K.card - 1) / 2)).sum + L.length) +
            (L.map (bdryDef G D)).sum) ∧
          (L.length ≤ (L.map (fun K => (D - bdryDef G D K) / 2)).sum) := by
        intro L; induction L with
        | nil => intro _; simp
        | cons K L' ihL =>
          intro hL
          have hK := hL K (by simp)
          obtain ⟨hd1, hd2, hd3⟩ := hdom_le_w K hK
          obtain ⟨hr1, hr2, hr3, hr4⟩ := ihL (fun K' hK' => hL K' (by simp [hK']))
          have hec : 1 ≤ (D - bdryDef G D K) / 2 := by have := hK.hb_le; have := hK.hb_par; omega
          have hKc := lovaszComp_card_eq hK
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          refine ⟨by omega, fun hD4 => ?_, fun hD4 => ?_, by omega⟩
          · have := hd2 hD4; have := hr2 hD4
            have hmul : (L'.length + 1) * ((D - 2) / 2) = L'.length * ((D - 2) / 2) + (D - 2) / 2 := by ring
            omega
          · have := hd3 hD4; have := hr3 hD4; omega
      obtain ⟨hdom_tail1, hdom_tail2, hdom_tail3, hec_tail⟩ := hsum_dom_le Ks_tail (fun K hK => hKs0_comp K (List.mem_cons_of_mem _ hK))
      obtain ⟨hdom_all1, _, hdom_all3, _⟩ := hsum_dom_le Ks hKs0_comp
      have reserve : LovaszExtractionOmitReserve G D α β Ks := by
        intro hα₃ hD₅
        refine ⟨[K₁], List.Sublist.cons_cons _ (List.nil_sublist _), hG₁_col, ?_, ?_, ?_⟩
        · simp only [Ks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hb₁ := third_bdry_lt hα₃ hK₁_comp
          by_cases htail : Ks_tail = []
          · have hz : bdryDef G D K₁ = 0 := by
              rcases hKs0_kind with ⟨_, _, hall⟩ | ⟨_, _, hlen, _, _⟩ | ⟨_, _, _, hlen, _, _⟩
              · exact hall K₁ (List.mem_cons_self ..)
              · change 2 ≤ (K₁ :: Ks_tail).length at hlen
                simp [htail] at hlen
              · change 2 ≤ (K₁ :: Ks_tail).length at hlen
                simp [htail] at hlen
            simp only [hz, Nat.sub_zero, htail, List.map_nil, List.sum_nil, add_zero]
            exact reserve_after_zero hD₅
          · obtain ⟨K₂, h₂⟩ := List.exists_mem_of_ne_nil _ htail
            have hb₂ := third_bdry_lt hα₃ (hKs0_comp K₂ (List.mem_cons_of_mem _ h₂))
            have hcredit : (D - bdryDef G D K₂) / 2 ≤
                (Ks_tail.map (fun K => (D - bdryDef G D K) / 2)).sum :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, h₂, rfl⟩)
            exact Nat.add_le_add (reserve_charge_le_credit hD₅ hb₁) ((reserve_le_credit hb₂).trans hcredit)
        · intro J mem multiple
          have hb₁ := third_bdry_lt hα₃ hK₁_comp
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          by_cases eq : J=K₁
          · subst J
            have ne : Ks_tail≠[] := by intro eq; simp [Ks,eq] at multiple
            obtain ⟨Q, q⟩ := List.exists_mem_of_ne_nil _ ne
            have hbQ := third_bdry_lt hα₃ (hKs0_comp Q (List.mem_cons_of_mem _ q))
            have le := List.le_sum_of_mem (List.mem_map_of_mem
              (f:=fun K=>(D-bdryDef G D K)/2) q)
            simp only [Ks,List.map_cons,List.sum_cons]
            omega
          · have jm : J∈Ks_tail := (List.mem_cons.mp mem).resolve_left eq
            have le := List.le_sum_of_mem (List.mem_map_of_mem
              (f:=fun K=>(D-bdryDef G D K)/2) jm)
            simp only [Ks,List.map_cons,List.sum_cons]
            exact Nat.add_le_add (reserve_charge_le_credit hD₅ hb₁) le
        · rcases hKs0_kind with ⟨_, _, zero⟩ | ⟨_, _, two, _, _⟩ | ⟨_, _, _, two, _, _⟩
          · exact Or.inr zero
          · exact Or.inl two
          · exact Or.inl two
      refine ⟨Ks, reserve, hKs0_nodup, hKs0_disj, List.cons_ne_nil _ _, hKs0_comp, hdel_col, hdeg_rem, hG_edges_eq, ?_, ?_, ?_, ?_, ?_⟩
      · -- `(α, β) = (1, D - 1)` USD global bound!
        rintro ⟨rfl, rfl⟩
        by_cases hD3 : D = 3
        · subst hD3
          have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
          rw [htauG₁_0, zero_add] at hdrop
          have hlen2 : 2 ≤ Ks.length := by
            rcases hKs0_kind with ⟨he, _, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨he, _, _, _, _, _⟩
            · exact absurd he (by decide)
            · exact h2
            · exact absurd he (by decide)
          have h1 : Ks.length ≤ (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum := (hsum_dom_le Ks hKs0_comp).2.2.2
          omega
        · have hD4 : 4 ≤ D := by omega
          rcases hKs0_kind with ⟨hDev, hlen1, hb0_all⟩ | ⟨_, _, hlen2, _, _⟩ | ⟨_, _, _, hlen2, _, _⟩
          · -- `b = 0` single component: `d_drop = 1`, while `e_const + (w - γ) ≥ D/2 + (D-2)/2 = D - 1 ≥ 3 ≥ 1 + 1`!
            have hb1_0 : bdryDef G D K₁ = 0 := hb0_all K₁ (List.mem_cons_self ..)
            have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by omega)
            rw [htauG₁_0, zero_add] at hdrop
            have hK₁_d := (hdom_le_w K₁ hK₁_comp).2.1 hD4
            have hK₁_ec : 2 ≤ (D - bdryDef G D K₁) / 2 := by rw [hb1_0]; omega
            simp only [Ks, List.map_cons, List.sum_cons]
            omega
          · -- `Ks_tail` nonempty (`Ks.length ≥ 2`): `K₁` absorbs `tauAB G`, and `Ks_tail` adds `+1` (in fact `≥ +2`) bonus!
            have hdrop := (tauAB_delIntEdges_drop_usd hD4 hK₁_comp).1
            rw [htauG₁_0, zero_add] at hdrop
            have htail_len : 1 ≤ Ks_tail.length := by simp only [Ks, List.length_cons] at hlen2; omega
            have hK₁_dom := (hdom_le_w K₁ hK₁_comp).1
            simp only [Ks, List.map_cons, List.sum_cons]
            omega
          · have hdrop := (tauAB_delIntEdges_drop_usd hD4 hK₁_comp).1
            rw [htauG₁_0, zero_add] at hdrop
            have htail_len : 1 ≤ Ks_tail.length := by simp only [Ks, List.length_cons] at hlen2; omega
            have hK₁_dom := (hdom_le_w K₁ hK₁_comp).1
            simp only [Ks, List.map_cons, List.sum_cons]
            omega
      · -- `D = 4, (α, β) = (1, 3)` bound!
        rintro ⟨rfl, rfl, rfl⟩
        have hdrop := (tauAB_delIntEdges_drop_usd (by omega) hK₁_comp).2 rfl
        norm_num at hdrop
        rw [htauG₁_0, zero_add] at hdrop
        have hK₁_dom := (hdom_le_w K₁ hK₁_comp).1
        refine ⟨?_, hdom_all3 rfl⟩
        simp only [Ks, List.map_cons, List.sum_cons]
        omega
      · -- `D = 3, (α, β) = (1, 2)` bound!
        rintro ⟨rfl, rfl, rfl⟩
        have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
        rw [htauG₁_0, zero_add] at hdrop
        have hlen2 : 2 ≤ Ks.length := by
          rcases hKs0_kind with ⟨he, _, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨he, _, _, _, _, _⟩
          · exact absurd he (by decide)
          · exact h2
          · exact absurd he (by decide)
        have hec_eq : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G 3 1 2 K) →
            (L.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = L.length := by
          intro L; induction L with
          | nil => intro _; simp
          | cons K L' ihL =>
            intro hL; have hK := hL K (by simp)
            have hb1 : bdryDef G 3 K = 1 := by have := hK.hb_le; have := hK.hb_par; omega
            simp only [List.map_cons, List.sum_cons, List.length_cons, hb1]
            have := ihL (fun K' hK' => hL K' (by simp [hK'])); omega
        exact ⟨by omega, hec_eq Ks hKs0_comp⟩
      · -- `b_tot = 0 → tauAB G α β ≤ Ks.length`!
        intro hb0
        have hb1_0 : bdryDef G D K₁ = 0 := by
          simp only [Ks, List.map_cons, List.sum_cons] at hb0; omega
        have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by omega)
        rw [htauG₁_0, zero_add] at hdrop
        simp only [Ks, List.length_cons]; omega
      · -- `1 ≤ b_tot → 2 ≤ Ks.length ∧ ...`!
        intro hbpos
        rcases hKs0_kind with ⟨_, _, hb0_all⟩ | ⟨hDo, hcnt, h2, _, _⟩ | ⟨hDe, hlt, hcnt, h2, _, _⟩
        · exfalso
          have : (Ks.map (bdryDef G D)).sum = 0 :=
            List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨K, hK, rfl⟩; exact hb0_all K hK)
          omega
        · exact ⟨h2, fun _ => hcnt, fun hDe => absurd hDo (Nat.not_odd_iff_even.mpr hDe)⟩
        · exact ⟨h2, fun hDo => absurd hDo (Nat.not_odd_iff_even.mpr hDe), fun _ => ⟨hlt, hcnt⟩⟩
    · -- RECURSIVE STEP: `¬ HasABColoring G₁ α β`! Apply IH to `G₁`!
      obtain ⟨Ks_rec, hrec_reserve, hrec_nodup, hrec_disj, hrec_ne, hrec_comp, hrec_col, hrec_deg, hrec_edges,
          hrec_usd, hrec_D4, hrec_D3, hrec_b0, hrec_bpos⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ rfl hG₁_deg hG₁_col
      -- Every `K ∈ Ks_rec` has `∀ v ∈ K, G₁.degree v = D`, whereas every `v ∈ K₁` has `G₁.degree v ≤ b(K₁) < D`,
      -- so `K₁` is AUTOMATICALLY disjoint from EVERY `K ∈ Ks_rec`, and `LovaszComp G₁` lifts identically to `LovaszComp G`!
      have hK₁_disj_rec : ∀ K ∈ Ks_rec, Disjoint K₁ K := by
        intro K hK
        rw [Finset.disjoint_left]; intro v hvK₁ hvK
        have h1 := hG₁_deg_K₁ v hvK₁
        have h2 := (hrec_comp K hK).hdeg_G v hvK
        have h3 := hK₁_comp.hb_le; omega
      have hrec_adj_eq : ∀ K ∈ Ks_rec, ∀ u ∈ K, ∀ v : Fin N, G₁.Adj u v ↔ G.Adj u v := by
        intro K hK u hu v
        rw [delIntEdges_adj]
        have hu_not : u ∉ K₁ := Finset.disjoint_right.mp (hK₁_disj_rec K hK) hu
        simp [hu_not]
      have hrec_degIn_eq : ∀ K ∈ Ks_rec, ∀ v ∈ K, degIn G₁ K v = degIn G K v := fun K hK v hv => by
        unfold degIn; congr 1; ext w; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => hrec_adj_eq K hK v hv w)
      have hrec_bdry_eq : ∀ K ∈ Ks_rec, bdryDef G₁ D K = bdryDef G D K := fun K hK =>
        Finset.sum_congr rfl (fun v hv => by rw [hrec_degIn_eq K hK v hv])
      have hrec_dom_eq : ∀ K ∈ Ks_rec, domNumOn G₁ K = domNumOn G K := fun K hK => by
        unfold domNumOn; congr 2; ext Q
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine and_congr_right (fun _ => ?_)
        unfold IsDomSet; refine and_congr_right (fun hQK => forall₂_congr (fun v _ => ?_))
        refine or_congr_right (exists_congr (fun u => and_congr_right (fun huQ => hrec_adj_eq K hK u (hQK huQ) v)))
      have hrec_comp_G : ∀ K ∈ Ks_rec, LovaszComp G D α β K := by
        intro K hK
        have hC := hrec_comp K hK
        have hind_eq : inducedOn G₁ K = inducedOn G K := by
          ext u v; simp only [inducedOn_adj]
          exact ⟨fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hrec_adj_eq K hK u hu v).mp h⟩,
                 fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hrec_adj_eq K hK u hu v).mpr h⟩⟩
        have hb_eqK := hrec_bdry_eq K hK
        refine ⟨?_, hC.hodd, hC.hge, hC.hge_odd, ?_, by rw [← hb_eqK]; exact hC.hb_le,
          by rw [← hb_eqK]; exact hC.hb_par, by rw [← hb_eqK]; exact hC.hab_lt, ?_, ?_⟩
        · intro A B hAB hd hA hB
          obtain ⟨u, hu, v, hv, hadj⟩ := hC.hconn A B hAB hd hA hB
          exact ⟨u, hu, v, hv, delIntEdges_le G K₁ hadj⟩
        · intro v hv; rw [← delIntEdges_degree_outside G K₁ v (Finset.disjoint_right.mp (hK₁_disj_rec K hK) hv)]
          exact hC.hdeg_G v hv
        · rw [← hb_eqK, ← hind_eq]; exact hC.hcol_b0
        · rw [← hb_eqK, ← hind_eq]; exact hC.hcol_bpos
      set Ks := K₁ :: Ks_rec
      have hKs_comp : ∀ K ∈ Ks, LovaszComp G D α β K := fun K hK => by
        rcases List.mem_cons.mp hK with rfl | hmem; exact hK₁_comp; exact hrec_comp_G K hmem
      have hK₁_notMem : K₁ ∉ Ks_rec := fun h => by
        have hd := hK₁_disj_rec K₁ h; rw [Finset.disjoint_self_iff_empty] at hd
        have hne := Finset.card_pos.mp (by rw [lovaszComp_card_eq hK₁_comp]; omega : 0 < K₁.card)
        exact hne.ne_empty hd
      have hmap_bdry : Ks_rec.map (bdryDef G₁ D) = Ks_rec.map (bdryDef G D) :=
        List.map_congr_left hrec_bdry_eq
      have hmap_ec : Ks_rec.map (fun K => (D - bdryDef G₁ D K) / 2) = Ks_rec.map (fun K => (D - bdryDef G D K) / 2) :=
        List.map_congr_left (fun K hK => by rw [hrec_bdry_eq K hK])
      have hmap_dom : Ks_rec.map (domNumOn G₁) = Ks_rec.map (domNumOn G) :=
        List.map_congr_left hrec_dom_eq
      rw [hmap_ec] at hrec_edges hrec_usd hrec_D3
      rw [hmap_bdry] at hrec_D4 hrec_b0 hrec_bpos
      rw [hmap_dom] at hrec_usd hrec_D4
      have hrec_dom_le : (Ks_rec.map (domNumOn G)).sum ≤ (Ks_rec.map (fun K => (K.card - 1) / 2)).sum := by
        have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G D α β K) →
            (L.map (domNumOn G)).sum ≤ (L.map (fun K => (K.card - 1) / 2)).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons K L' ihL =>
            intro hL; simp only [List.map_cons, List.sum_cons]
            have := (hdom_le_w K (hL K (by simp))).1
            have := ihL (fun K' hK' => hL K' (by simp [hK'])); omega
        exact haux Ks_rec hrec_comp_G
      have hK₁_dom_le := (hdom_le_w K₁ hK₁_comp).1
      have reserve : LovaszExtractionOmitReserve G D α β Ks := by
        intro hα₃ hD₅
        obtain ⟨L, hsub, hcol, hreserve, homit, spare⟩ := hrec_reserve hα₃ hD₅
        refine ⟨K₁ :: L, List.Sublist.cons_cons _ hsub, hcol, ?_⟩
        have hcharge : L.map (fun K => max 1 (bdryDef G₁ D K)) =
            L.map (fun K => max 1 (bdryDef G D K)) :=
          List.map_congr_left (fun K hK => by rw [hrec_bdry_eq K (hsub.subset hK)])
        rw [hcharge, hmap_ec] at hreserve
        have hb₁ := third_bdry_lt hα₃ hK₁_comp
        refine ⟨?_, ?_, ?_⟩
        · simp only [Ks, List.map_cons, List.sum_cons, Nat.add_assoc]
          exact Nat.add_le_add (reserve_charge_le_credit hD₅ hb₁) hreserve
        · intro J jm _
          simp only [Ks,List.map_cons,List.sum_cons]
          rcases List.mem_cons.mp jm with eq | jt
          · rw [eq]
            have pay : max 1 (bdryDef G D K₁) ≤ (D-1)/3 := by
              clear * - hD₅ hb₁
              omega
            clear * - pay hreserve
            omega
          by_cases large : 2 ≤ Ks_rec.length
          · have enough := homit J jt large
            rw [hcharge,hmap_ec,hrec_bdry_eq J jt] at enough
            have pay := reserve_charge_le_credit hD₅ hb₁
            clear * - enough pay
            omega
          · have zero : (Ks_rec.map (bdryDef G D)).sum=0 := by
              by_contra! pos
              exact large (hrec_bpos (Nat.pos_of_ne_zero pos)).1
            have each (Q) (hq : Q∈L) : bdryDef G D Q=0 := by
              have le := List.le_sum_of_mem (List.mem_map_of_mem
                (f:=bdryDef G D) (hsub.subset hq))
              clear * - le zero
              omega
            have ones : L.map (fun K => max 1 (bdryDef G D K)) = L.map (fun _=>1) :=
              List.map_congr_left fun K h => by simp [each K h]
            have small : (L.map (fun K => max 1 (bdryDef G D K))).sum≤1 := by
              rw [ones]
              simpa using (show L.length≤1 by have := hsub.length_le; omega)
            have le := List.le_sum_of_mem (List.mem_map_of_mem
              (f:=fun K=>(D-bdryDef G D K)/2) jt)
            have par := hK₁_comp.hb_par
            clear * - le par hb₁ hD₅ small
            omega
        · rcases spare with short | allZero
          · exact Or.inl (Nat.succ_lt_succ short)
          right
          have recZero (J) (hj : J∈Ks_rec) : bdryDef G D J=0 :=
            (hrec_bdry_eq J hj).symm.trans (allZero J hj)
          intro J hj
          rcases List.mem_cons.mp hj with eq | rest
          · rw [eq]
            rcases hKs0_kind with ⟨_,_,zero⟩ | ⟨_,_,_,_,positive⟩ | ⟨_,_,_,_,_,positive⟩
            · exact zero K₁ (List.mem_cons_self ..)
            all_goals
              obtain ⟨Q,q⟩ := List.exists_mem_of_ne_nil _ hrec_ne
              exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_eq (recZero Q q)))
                (positive Q (hrec_comp_G Q q)))
          · exact recZero J rest
      refine ⟨Ks, reserve, List.nodup_cons.mpr ⟨hK₁_notMem, hrec_nodup⟩, List.pairwise_cons.mpr ⟨hK₁_disj_rec, hrec_disj⟩,
        List.cons_ne_nil _ _, hKs_comp, hrec_col, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- Degree bound in `delIntEdgesList G Ks = delIntEdgesList G₁ Ks_rec`:
        intro K hK v hv
        rcases List.mem_cons.mp hK with hKeq | hmem
        · subst hKeq
          calc (delIntEdgesList G₁ Ks_rec).degree v ≤ G₁.degree v := by
                rw [← (delIntEdgesList G₁ Ks_rec).card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset] at hw ⊢; exact delIntEdgesList_le G₁ Ks_rec hw)
            _ ≤ bdryDef G D K := hG₁_deg_K₁ v hv
        · rw [← hrec_bdry_eq K hmem]; exact hrec_deg K hmem v hv
      · -- Edge count identity:
        change G.edgeSet.ncard = D * ((K₁.card - 1) / 2 + (Ks_rec.map (fun K => (K.card - 1) / 2)).sum) +
          ((D - bdryDef G D K₁) / 2 + (Ks_rec.map (fun K => (D - bdryDef G D K) / 2)).sum) +
          (delIntEdgesList G₁ Ks_rec).edgeSet.ncard
        rw [mul_add]; omega
      · -- USD global bound for `(α, β) = (1, D - 1)`!
        rintro ⟨rfl, rfl⟩
        have hrec_u := hrec_usd ⟨rfl, rfl⟩
        by_cases hD3 : D = 3
        · subst hD3
          have hdrop : tauAB G 1 2 ≤ tauAB G₁ 1 2 + 1 :=
            tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
          have hec1 : (3 - bdryDef G 3 K₁) / 2 = 1 := by have := hK₁_comp.hb_le; have := hK₁_comp.hb_par; omega
          norm_num at hrec_u ⊢
          simp only [Ks, List.map_cons, List.sum_cons, hec1]
          omega
        · have hD4 : 4 ≤ D := by omega
          have hdrop : tauAB G 1 (D - 1) ≤ tauAB G₁ 1 (D - 1) + (D - bdryDef G D K₁) / 2 + ((K₁.card - 1) / 2 - domNumOn G K₁) :=
            (tauAB_delIntEdges_drop_usd hD4 hK₁_comp).1
          simp only [Ks, List.map_cons, List.sum_cons]
          omega
      · -- `D = 4, (α, β) = (1, 3)` bound!
        rintro ⟨rfl, rfl, rfl⟩
        have ⟨h4a, h4b⟩ := hrec_D4 ⟨rfl, rfl, rfl⟩
        have hdrop : tauAB G 1 3 ≤ tauAB G₁ 1 3 + ((K₁.card - 1) / 2 - domNumOn G K₁) := by
          have := (tauAB_delIntEdges_drop_usd (by omega) hK₁_comp).2 rfl
          norm_num at this; exact this
        have hK₁_2f := (hdom_le_w K₁ hK₁_comp).2.2 rfl
        have hK₁_c := lovaszComp_card_eq hK₁_comp
        simp only [Ks, List.map_cons, List.sum_cons, List.length_cons] at h4a h4b ⊢
        exact ⟨by omega, by omega⟩
      · -- `D = 3, (α, β) = (1, 2)` bound!
        rintro ⟨rfl, rfl, rfl⟩
        have ⟨h3a, h3b⟩ := hrec_D3 ⟨rfl, rfl, rfl⟩
        have hdrop : tauAB G 1 2 ≤ tauAB G₁ 1 2 + 1 :=
          tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
        have hec1 : (3 - bdryDef G 3 K₁) / 2 = 1 := by have := hK₁_comp.hb_le; have := hK₁_comp.hb_par; omega
        simp only [Ks, List.map_cons, List.sum_cons, List.length_cons, hec1]
        omega
      · -- `b_tot = 0 → tauAB G α β ≤ Ks.length`!
        intro hb0
        simp only [Ks, List.map_cons, List.sum_cons] at hb0
        have hb1_0 : bdryDef G D K₁ = 0 := by omega
        have hbrec_0 : (Ks_rec.map (bdryDef G D)).sum = 0 := by omega
        have hdrop : tauAB G α β ≤ tauAB G₁ α β + 1 := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by omega)
        have hrec_le := hrec_b0 hbrec_0
        simp only [Ks, List.length_cons]; omega
      · -- `1 ≤ b_tot`: note `Ks_rec` has `1 ≤ b_tot(Ks_rec)` OR `b(K₁) ≥ 1` (in which case `Ks_rec ≠ []`, wait:
        -- if `b_tot(Ks_rec) = 0`, could `Ks_rec` have length 1 while `D ≤ β * Ks.length` needs `Ks_rec`?
        -- WAIT: if `b(K₁) ≥ 1` and `b_tot(Ks_rec) = 0`: `Ks_rec` has ONLY `b = 0` components (so `Even D`!),
        -- AND `K₁` came from `Ks0` with `1 ≤ b(K₁)` so `Ks0` had `D ≤ (β - α) * Ks0.length` — wait, `Ks_rec` only extracted `b = 0` components!
        -- Actually in `Even D`, `b = 0` components ARE isolated in `G` itself, so we can extract `b = 0` FIRST (or note `Ks0` has `K₂ ∈ Ks_tail` disjoint from `K₁`, and if `b_tot(Ks_rec) = 0`, all `b = 0` components are isolated, so `Ks_rec` cannot touch `K₁` or `K₂`!)
        -- Even cleaner: check `b_tot(Ks_rec) = 0` vs `1 ≤ b_tot(Ks_rec)`!)
        intro hbpos
        by_cases hbrec : 1 ≤ (Ks_rec.map (bdryDef G D)).sum
        · obtain ⟨h2, ho, he⟩ := hrec_bpos hbrec
          simp only [Ks, List.length_cons]
          refine ⟨by omega, fun hDo => ?_, fun hDe => ?_⟩
          · have := ho hDo; exact le_trans this (Nat.mul_le_mul_left β (by omega))
          · obtain ⟨hlt, hcnt⟩ := he hDe
            exact ⟨hlt, le_trans hcnt (Nat.mul_le_mul_left (β - α) (by omega))⟩
        · -- `b_tot(Ks_rec) = 0` AND `1 ≤ b(K₁)` -> impossible because we extracted `b = 0` components FIRST!
          exfalso
          have hno0 : ∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K := by
            rcases hKs0_kind with ⟨_, _, hb0_all⟩ | ⟨_, _, _, _, hno0⟩ | ⟨_, _, _, _, _, hno0⟩
            · have hb1_0 := hb0_all K₁ (by simp)
              simp only [Ks, List.map_cons, List.sum_cons] at hbpos; omega
            · exact hno0
            · exact hno0
          rcases Ks_rec with _ | ⟨Kr, _⟩
          · exact hrec_ne rfl
          · have hKr_pos := hno0 Kr (hrec_comp_G Kr (by simp))
            simp only [List.map_cons, List.sum_cons] at hbrec; omega

theorem iterated_lovasz_extraction_with_reserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      LovaszExtractionReserve G D α β Ks ∧
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      HasABColoring (delIntEdgesList G Ks) α β ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let b_tot := (Ks.map (bdryDef G D)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      let γ_tot := (Ks.map (domNumOn G)).sum
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)) ∧
      (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤ w_tot - γ_tot ∧ 5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot) ∧
      (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧ e_const = Ks.length) ∧
      (b_tot = 0 → tauAB G α β ≤ Ks.length) ∧
      (1 ≤ b_tot → 2 ≤ Ks.length ∧ (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) := by
  obtain ⟨Ks, res, rest⟩ := iterated_lovasz_extraction_with_omit_reserve
    G D α β hD hα hβ hsum hdeg hnoCol hpar_orient
  refine ⟨Ks, ?_, rest⟩
  intro hα hD
  obtain ⟨L, sub, col, bound, _⟩ := res hα hD
  exact ⟨L, sub, col, bound⟩

theorem iterated_lovasz_extraction {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      HasABColoring (delIntEdgesList G Ks) α β ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let b_tot := (Ks.map (bdryDef G D)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      let γ_tot := (Ks.map (domNumOn G)).sum
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)) ∧
      (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤ w_tot - γ_tot ∧ 5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot) ∧
      (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧ e_const = Ks.length) ∧
      (b_tot = 0 → tauAB G α β ≤ Ks.length) ∧
      (1 ≤ b_tot → 2 ≤ Ks.length ∧ (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) := by
  obtain ⟨Ks, _, remaining⟩ :=
    iterated_lovasz_extraction_with_reserve G D α β hD hα hβ hsum hdeg hnoCol hpar_orient
  exact ⟨Ks, remaining⟩

/-! ### Part 3: Greedy Degree-`t_deg` Extraction `X` and the 7 Elementary Coloring / Peeling Lemmas -/

/-- **Greedy Degree-`t_deg` Vertex Extraction `X`**:
Given `G_rem` and `1 ≤ t_deg`, greedily extracts vertices of degree `≥ t_deg` until `Δ ≤ t_deg - 1`,
producing `X : Finset (Fin N)` such that:
1. `∀ v, (deleteVertsEdges G_rem X).degree v ≤ t_deg - 1`,
2. `∀ v ∈ X, t_deg ≤ G_rem.degree v` (so `X` is automatically disjoint from any vertex set of `G_rem`-degree `< t_deg`),
3. `t_deg * X.card + (deleteVertsEdges G_rem X).edgeSet.ncard ≤ G_rem.edgeSet.ncard`. -/
theorem greedy_deg_extract {N : ℕ} (G_rem : SimpleGraph (Fin N)) (t_deg : ℕ) (ht : 1 ≤ t_deg) :
    ∃ X : Finset (Fin N),
      (∀ v : Fin N, (deleteVertsEdges G_rem X).degree v ≤ t_deg - 1) ∧
      (∀ v ∈ X, t_deg ≤ G_rem.degree v) ∧
      t_deg * X.card + (deleteVertsEdges G_rem X).edgeSet.ncard ≤ G_rem.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      ∃ X : Finset (Fin N),
        (∀ v : Fin N, (deleteVertsEdges H X).degree v ≤ t_deg - 1) ∧
        (∀ v ∈ X, t_deg ≤ H.degree v) ∧
        t_deg * X.card + (deleteVertsEdges H X).edgeSet.ncard ≤ H.edgeSet.ncard by
    exact hmain G_rem.edgeSet.ncard G_rem rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm
    by_cases hall : ∀ v : Fin N, H.degree v ≤ t_deg - 1
    · refine ⟨∅, fun v => ?_, fun _ h => by simp at h, ?_⟩
      · exact le_trans (deleteVertsEdges_degree_le H ∅ v) (hall v)
      · have hEq : deleteVertsEdges H ∅ = H := by ext x y; simp [deleteVertsEdges]
        rw [hEq, Finset.card_empty, mul_zero, zero_add]
    · push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hdv : t_deg ≤ H.degree v₀ := by omega
      set H' := deleteVertexEdges H v₀
      have hH'_edges : H'.edgeSet.ncard + H.degree v₀ = H.edgeSet.ncard := by
        have hinc : (H.edgeFinset \ H'.edgeFinset).card = H.degree v₀ := by
          have hbij : H.edgeFinset \ H'.edgeFinset = (H.neighborFinset v₀).image (fun w => s(v₀, w)) := by
            ext e; induction e using Sym2.ind with | _ x y =>
            simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_image, mem_neighborFinset]
            have hH'adj : H'.Adj x y ↔ H.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀ := Iff.rfl
            rw [hH'adj]
            constructor
            · rintro ⟨hH, hnot⟩
              have hor : x = v₀ ∨ y = v₀ := by by_contra h; push Not at h; exact hnot ⟨hH, h.1, h.2⟩
              rcases hor with rfl | rfl
              · exact ⟨y, hH, rfl⟩
              · exact ⟨x, hH.symm, Sym2.eq_swap⟩
            · rintro ⟨w, hw, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hw, fun h => h.2.1 rfl⟩
              · exact ⟨hw.symm, fun h => h.2.2 rfl⟩
          rw [hbij, Finset.card_image_of_injOn, H.card_neighborFinset_eq_degree]
          intro w₁ hw₁ w₂ hw₂ h
          have hne2 : v₀ ≠ w₂ := H.ne_of_adj ((mem_neighborFinset H v₀ w₂).mp hw₂)
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 hne2
        have hsub : H'.edgeFinset ⊆ H.edgeFinset := fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he.1
        have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
        rw [hinc] at hsdiff
        rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset] at *
        omega
      obtain ⟨X', hX'deg, hX'ge, hX'edges⟩ := ih H'.edgeSet.ncard (by omega) H' rfl
      have hv₀_not : v₀ ∉ X' := fun hv => by
        have h1 := hX'ge v₀ hv
        have h0 : H'.degree v₀ = 0 := by
          rw [← H'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 rfl
        omega
      have hEq : deleteVertsEdges H (insert v₀ X') = deleteVertsEdges H' X' := by
        ext x y; simp only [deleteVertsEdges, H', deleteVertexEdges, Finset.mem_insert, not_or]; tauto
      refine ⟨insert v₀ X', ?_, ?_, ?_⟩
      · intro v; rw [hEq]; exact hX'deg v
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hdv
        · have h1 := hX'ge v hv'
          have hsub : H'.neighborFinset v ⊆ H.neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢; exact hw.1
          calc t_deg ≤ H'.degree v := h1
            _ = (H'.neighborFinset v).card := (H'.card_neighborFinset_eq_degree v).symm
            _ ≤ (H.neighborFinset v).card := Finset.card_le_card hsub
            _ = H.degree v := H.card_neighborFinset_eq_degree v
      · rw [hEq, Finset.card_insert_of_notMem hv₀_not, mul_add, mul_one]; omega

/-- Repeated vertex-deletion arrowing on `dkFam`: deleting any `X` shifts `d ↦ d + X.card`! -/
theorem arrowsFam_deleteVertsEdges_dkFam {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k)) (X : Finset (Fin N)) :
    ArrowsFam (deleteVertsEdges G X) (dkFam n m (d + X.card) k) := by
  induction X using Finset.induction with
  | empty =>
    have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
    rw [hEq, Finset.card_empty, add_zero]; exact hG
  | @insert v S hvS ih =>
    rw [deleteVertsEdges_insert, Finset.card_insert_of_notMem hvS, ← add_assoc, ← step1Fam_dkFam hn hm]
    exact arrowsFam_deleteVertexEdges_step1 (isValidFam_dkFam hn hm _ _) ih v

/-- Singleton corollary: if `G → (a, b)`, then `deleteVertsEdges G X → dkFam a b X.card 0`! -/
theorem arrowsFam_deleteVertsEdges_pair {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hG : Arrows G (starForestL a) (starForestL b)) (X : Finset (Fin N)) :
    ArrowsFam (deleteVertsEdges G X) (dkFam a b X.card 0) := by
  have h0 : ArrowsFam G (dkFam a b 0 0) := by
    rw [dkFam_zero_zero ha hb]
    intro p hp; rw [Finset.mem_singleton.mp hp]; exact hG
  simpa using arrowsFam_deleteVertsEdges_dkFam ha hb h0 X

/-! #### Exact Surviving Sequence `exactRemSeq` & Master Internal-Edge Absorption -/

/-- Maximum number of elements of a sorted list `L` (at most `c_bud` elements) whose `(s + 1)`-sum is `≤ v_bud`. -/
def greedyAbsorbCount : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _, _, 0 => 0
  | s :: rest, v_bud, c_bud + 1 =>
    if s + 1 ≤ v_bud then 1 + greedyAbsorbCount rest (v_bud - (s + 1)) c_bud else 0

lemma greedyAbsorbCount_le_cap (L : List ℕ) (v_bud c_bud : ℕ) :
    greedyAbsorbCount L v_bud c_bud ≤ c_bud := by
  induction L generalizing v_bud c_bud with
  | nil => simp [greedyAbsorbCount]
  | cons s rest ih =>
    cases c_bud with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount]
      split_ifs
      · have := ih (v_bud - (s + 1)) c; omega
      · omega

lemma greedyAbsorbCount_mono_v {L : List ℕ} {v₁ v₂ c : ℕ} (hv : v₁ ≤ v₂) :
    greedyAbsorbCount L v₁ c ≤ greedyAbsorbCount L v₂ c := by
  induction L generalizing v₁ v₂ c with
  | nil => simp [greedyAbsorbCount]
  | cons s rest ih =>
    cases c with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount]
      split_ifs with h1 h2
      · have := ih (v₁ := v₁ - (s + 1)) (v₂ := v₂ - (s + 1)) (c := c) (by omega); omega
      · omega
      · omega
      · omega

/-- If `L` is sorted non-decreasing (`L.Pairwise (· ≤ ·)`) and `sub` is a sublist of `L` with
`sub.length ≤ c_bud` and `(sub.map (· + 1)).sum ≤ v_bud`, then `sub.length ≤ greedyAbsorbCount L v_bud c_bud`! -/
lemma sublist_length_le_greedyAbsorbCount {L sub : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hsub : sub.Sublist L) {v_bud c_bud : ℕ}
    (hc : sub.length ≤ c_bud) (hv : (sub.map (· + 1)).sum ≤ v_bud) :
    sub.length ≤ greedyAbsorbCount L v_bud c_bud := by
  induction L generalizing sub v_bud c_bud with
  | nil =>
    cases hsub; simp [greedyAbsorbCount]
  | cons a l₂ ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hle, hsort'⟩
    cases c_bud with
    | zero =>
      have : sub = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [greedyAbsorbCount]
    | succ c =>
      cases hsub with
      | cons _ h =>
        cases sub with
        | nil => simp [greedyAbsorbCount]
        | cons b rest =>
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hc hv ⊢
          have hab : a ≤ b := hle b (h.subset (List.mem_cons_self ..))
          have ha_le : a + 1 ≤ v_bud := by omega
          simp only [greedyAbsorbCount, ha_le, ↓reduceIte]
          have hsub_rest : rest.Sublist l₂ := List.Sublist.trans (List.sublist_cons_self b rest) h
          have hih := ih hsort' hsub_rest (v_bud := v_bud - (a + 1)) (c_bud := c) (by omega) (by omega)
          omega
      | cons_cons _ h =>
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hc hv ⊢
        have ha_le : a + 1 ≤ v_bud := by omega
        simp only [greedyAbsorbCount, ha_le, ↓reduceIte]
        have hih := ih hsort' h (v_bud := v_bud - (a + 1)) (c_bud := c) (by omega) (by omega)
        omega

/-- Exact eligible sorted list for `x` given `(a, t_cap, h_cap)`:
all entries of `a` in `[x, t_cap]` PLUS the `h_cap` smallest entries of `a` strictly above `t_cap` (and `≥ x`), sorted ascending! -/
def eligList (a : List ℕ) (x t_cap h_cap : ℕ) : List ℕ :=
  let lows := (a.filter (fun s => decide (x ≤ s ∧ s ≤ t_cap))).mergeSort (· ≤ ·)
  let highs := ((a.filter (fun s => decide (x ≤ s ∧ t_cap < s))).mergeSort (· ≤ ·)).take h_cap
  (lows ++ highs).mergeSort (· ≤ ·)

/-- Monotone surviving upper count at threshold `x` after absorption `(v_bud, c_bud, t_cap, h_cap)`. -/
def remCountAt (a : List ℕ) (v_bud c_bud t_cap h_cap x : ℕ) : ℕ :=
  (Finset.Icc x (a.headD 0)).sup (fun z =>
    countGe a z - greedyAbsorbCount (eligList a z t_cap h_cap) v_bud c_bud)

/-- Build an antitone positive list from a count function `f : ℕ → ℕ` supported on `1..M`. -/
def seqOfCounts (M : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range M).reverse.flatMap (fun i => List.replicate (f (i + 1) - f (i + 2)) (i + 1))

/-- Exact surviving star-size sequence `exactRemSeq a v_bud c_bud t_cap h_cap`. -/
def exactRemSeq (a : List ℕ) (v_bud c_bud t_cap h_cap : ℕ) : List ℕ :=
  seqOfCounts (a.headD 0) (remCountAt a v_bud c_bud t_cap h_cap)

/-- **Master Internal-Edge Absorption Theorem**:
Suppose `G → (a, b)` (`a, b` valid), `G_rem = delIntEdgesList G Ks` (with `Ks` pairwise disjoint),
`E_del := G \ G_rem`, and `R_K ≤ E_del` is ANY Red coloring of `E_del` (`B_K := E_del \ R_K`) such that:
- `R_K` has support `V_R ⊆ V(Fin N)` with `∑ v ∈ V_R, G_rem.degree v ≤ b_R`, star-count cap `c_R`
  (meaning every vertex-disjoint family of stars using an `R_K`-edge has size `≤ c_R`), and hitting-set cap
  `(t_R, h_R)` (meaning `∃ H_R, H_R.card ≤ h_R ∧ ∀ v ∈ V_R \ H_R, R_K.degree v + G_rem.degree v ≤ t_R`),
- `B_K` symmetrically has `(V_B, b_B, c_B, t_B, h_B)`.
Then setting `a' := exactRemSeq a (V_R.card + b_R) c_R t_R h_R` and `b' := exactRemSeq b (V_B.card + b_B) c_B t_B h_B`:
if `a' ≠ []` and `b' ≠ []`, then `Arrows G_rem (starForestL a') (starForestL b')`!
(And if `a' = []` or `b' = []`, wait: if `a'` is non-empty and `b'` is empty? No, if `a' = []`, Red could absorb ALL of `a`, so we only claim `Arrows G_rem` when BOTH `a' ≠ []` and `b' ≠ []`!) -/
lemma starForestL_isContained_of_countGe_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {r a' : List ℕ} (hr : IsValidSeq r) (ha' : IsValidSeq a')
    (hcnt : ∀ x : ℕ, 1 ≤ x → countGe r x ≤ countGe a' x)
    (hcont : (starForestL a').IsContained G) :
    (starForestL r).IsContained G := by
  obtain ⟨c⟩ := hcont
  -- Since `r` and `a'` are antitone positive, `∀ x ≥ 1, countGe r x ≤ countGe a' x` implies
  -- `r.length ≤ a'.length` and `∀ i < r.length, r[i] ≤ a'[i]`!
  have hlen : r.length ≤ a'.length := by
    have h1 := hcnt 1 le_rfl
    have hcr : countGe r 1 = r.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun i : Fin r.length => 1 ≤ r[i]) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hr i
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hca : countGe a' 1 = a'.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun i : Fin a'.length => 1 ≤ a'[i]) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha' i
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  have hpt : ∀ (i : ℕ) (hi : i < r.length), r[i] ≤ a'[i]'(lt_of_lt_of_le hi hlen) := by
    intro i hi
    by_contra hgt; push Not at hgt
    set x := r[i]
    have hx1 : 1 ≤ x := isValidSeq_pos hr ⟨i, hi⟩
    have hcr : i + 1 ≤ countGe r x := by
      rw [countGe_eq_card_fin]
      have hsub : (Finset.univ.filter (fun j : Fin r.length => j.val ≤ i)) ⊆
          Finset.univ.filter (fun j : Fin r.length => x ≤ r[j]) := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        exact isValidSeq_antitone hr (show j ≤ ⟨i, hi⟩ from hj.2)
      have hcard : (Finset.univ.filter (fun j : Fin r.length => j.val ≤ i)).card = i + 1 := by
        have hbij : Finset.univ.filter (fun j : Fin r.length => j.val ≤ i) =
            (Finset.range (i + 1)).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩,
                 fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv : k = j.val := congrArg Fin.val hEq; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      calc i + 1 = (Finset.univ.filter (fun j : Fin r.length => j.val ≤ i)).card := hcard.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hca : countGe a' x ≤ i := by
      rw [countGe_eq_card_fin]
      have hsub : (Finset.univ.filter (fun j : Fin a'.length => x ≤ a'[j])) ⊆
          Finset.univ.filter (fun j : Fin a'.length => j.val < i) := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hanti : a'[j] ≤ a'[i] := isValidSeq_antitone ha' (show ⟨i, lt_of_lt_of_le hi hlen⟩ ≤ j from hge)
        omega
      have hcard : (Finset.univ.filter (fun j : Fin a'.length => j.val < i)).card = i := by
        have hbij : Finset.univ.filter (fun j : Fin a'.length => j.val < i) =
            (Finset.range i).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨j.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
                 fun ⟨k, hk, hEq⟩ => by have hkr := Finset.mem_range.mp hk; have hv : k = j.val := congrArg Fin.val hEq; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    have := hcnt x hx1; omega
  -- Construct direct copy `starForestL r → starForestL a'` and compose with `c`!
  let emb : (starForestL r).Copy (starForestL a') :=
    { toHom :=
        { toFun := fun ⟨i, l⟩ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hlen⟩, ⟨l.val, by
            have h1 := hpt i.val i.isLt; have h2 := l.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩⟩
          map_rel' := by
            intro u v huv
            unfold starForestL at huv ⊢; rw [starForest_adj] at huv ⊢
            refine ⟨?_, Fin.ext (congrArg (fun x : Fin r.length => x.val) huv.2.1), ?_⟩
            · intro h; apply huv.1
              rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
              have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
              subst hij
              exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))
            · rcases huv.2.2 with h1 | h2
              · left; exact h1
              · right; exact h2 }
      injective' := by
        intro u v h
        rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
        have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
        subst hij
        exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h)) }
  exact ⟨c.comp emb⟩

/-- **1-Line Boundary-Edge Floor**:
If `G_rem = delIntEdgesList G Ks` (with `Ks` pairwise disjoint `LovaszComp G D α β`),
`X` is disjoint from `⋃ K ∈ Ks`, and every `v ∈ X` has degree `≤ D` in `G_rem` (actually `G.degree v ≤ D`),
then `b_tot - t_deg * X.card ≤ (deleteVertsEdges G_rem X).edgeSet.ncard` (even stronger: `b_tot - D * X.card`?
Wait: in `G_rem`, each `v ∈ X` has `G_rem.degree v ≤ D`, wait — in `greedy_deg_extract` we deleted `≥ t_deg * X.card` edges,
Wait: if `X` hits `b_X` edges incident to `K_tot`, those `b_X` edges are among the `G_rem.edgeSet.ncard - H⁺.edgeSet.ncard`
deleted edges, so `b_tot ≤ (G_rem.edgeSet.ncard - H⁺.edgeSet.ncard) + H⁺.edgeSet.ncard = G_rem.edgeSet.ncard` ALWAYS!!
WAIT: Look how much cleaner that is! `b_tot ≤ G_rem.edgeSet.ncard` ALREADY holds before extracting `X`, because ALL `b_tot`
boundary edges of `Ks` lie inside `G_rem` (and when `K_1, ..., K_k` are disjoint, could a boundary edge go BETWEEN `K_i` and `K_j`?
If it goes between `K_i` and `K_j`, it's counted TWICE in `b_tot = ∑ b_i`, so `b_tot ≤ 2 * G_rem.edgeSet.ncard` — WAIT A SECOND!!
STOP AND CHECK THAT!!). -/
lemma bdry_edges_le_twice_Grem {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    (Ks.map (bdryDef G D)).sum ≤ 2 * (delIntEdgesList G Ks).edgeSet.ncard := by
  set G_rem := delIntEdgesList G Ks
  have hhand := G_rem.sum_degrees_eq_twice_card_edges
  have hcard : G_rem.edgeFinset.card = G_rem.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hcard] at hhand
  -- For EVERY `K ∈ Ks` and `v ∈ K`, `G_rem.degree v = D - degIn G K v` (since `Ks` are pairwise disjoint,
  -- NO edge leaving `K` is internal to ANY `K' ∈ Ks`!)
  have hdeg_eq : ∀ K ∈ Ks, ∀ v ∈ K, G_rem.degree v = D - degIn G K v := by
    intro K hK v hv
    have hKcomp := hcomp K hK
    have hsp := delIntEdges_degree_inside G K v hv
    rw [hKcomp.hdeg_G v hv] at hsp
    -- Show `G_rem.neighborFinset v = (delIntEdges G K).neighborFinset v`!
    have hnb : G_rem.neighborFinset v = (delIntEdges G K).neighborFinset v := by
      ext w; simp only [mem_neighborFinset, delIntEdges_adj]
      constructor
      · intro hw
        refine ⟨delIntEdgesList_le G Ks hw, fun ⟨_, hwK⟩ => ?_⟩
        have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
          intro L hKL; induction L with
          | nil => simp at hKL
          | cons K' L' ihL =>
            intro H; rcases List.mem_cons.mp hKL with rfl | hmem
            · intro h1; exact ((delIntEdges_adj H K v w).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, hwK⟩
            · exact ihL hmem (delIntEdges H K')
        exact haux Ks hK G hw
      · rintro ⟨hGvw, hnotK⟩
        -- Since `v ∈ K` and `Ks` are pairwise disjoint, `v ∉ K'` for all `K' ∈ Ks` with `K' ≠ K`!
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            (∀ K' ∈ L, K' ≠ K → v ∉ K') → ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
          intro L; induction L with
          | nil => intro _ _ H hH; exact hH
          | cons K' L' ihL =>
            intro hpd hnot H hH
            refine ihL (List.pairwise_cons.mp hpd).2 (fun K'' hK'' => hnot K'' (List.mem_cons_of_mem _ hK'')) (delIntEdges H K') ?_
            rw [delIntEdges_adj]
            by_cases hEq : K' = K
            · subst hEq; exact ⟨hH, hnotK⟩
            · exact ⟨hH, fun h => hnot K' (List.mem_cons_self ..) hEq h.1⟩
        have hnot_other : ∀ K' ∈ Ks, K' ≠ K → v ∉ K' := by
          intro K' hK' hne hvK'
          have hdisjKK' : Disjoint K K' := by
            have haux_d : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K ∈ L → K' ∈ L → Disjoint K K' := by
              intro L; induction L with
              | nil => intro _ h1 _; simp at h1
              | cons A L' ihL =>
                intro hpd h1 h2
                rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
                rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
                · exact absurd h2eq hne
                · exact hA K' h2'
                · rw [h2eq]; exact (hA K h1').symm
                · exact ihL hL' h1' h2'
            exact haux_d Ks hdisj hK hK'
          exact Finset.disjoint_left.mp hdisjKK' hv hvK'
        exact haux Ks hdisj hnot_other G hGvw
    rw [← G_rem.card_neighborFinset_eq_degree, hnb, (delIntEdges G K).card_neighborFinset_eq_degree]
    omega
  -- Sum `G_rem.degree v` over `Ks.toFinset.biUnion id` ≤ `∑ v : Fin N, G_rem.degree v = 2 * e(G_rem)`!
  have hsum_K : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
      (∀ K ∈ L, ∀ v ∈ K, G_rem.degree v = D - degIn G K v) →
      (L.map (bdryDef G D)).sum = ∑ v ∈ L.toFinset.biUnion id, G_rem.degree v := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons K L' ihL =>
      intro hpd hdegL
      rcases List.pairwise_cons.mp hpd with ⟨hK_disj, hL'_pd⟩
      have hU_disj : Disjoint K (L'.toFinset.biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro K' hK'; exact hK_disj K' (List.mem_toFinset.mp hK')
      have hbi : (K :: L').toFinset.biUnion id = K ∪ L'.toFinset.biUnion id := by
        simp [List.toFinset_cons]
      rw [List.map_cons, List.sum_cons, hbi, Finset.sum_union hU_disj,
          ihL hL'_pd (fun K' hK' => hdegL K' (List.mem_cons_of_mem _ hK'))]
      congr 1; unfold bdryDef
      exact Finset.sum_congr rfl (fun v hv => (hdegL K (List.mem_cons_self ..) v hv).symm)
  rw [hsum_K Ks hdisj hdeg_eq, ← hhand]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Exact Vertex-Disjoint `K_{1, D}` Hitting Lemma (Branch II, `t_deg = D`)**:
If `G → (a, b)` with `b` having `q = countGe b D ≥ 1` copies of `D`, `G_rem = delIntEdgesList G Ks`
(with `Ks` pairwise disjoint `LovaszComp G D 1 (D - 1)`), and `H⁺ = deleteVertsEdges G_rem X` has `Δ(H⁺) ≤ D - 1`,
then `a.length + countGe b D - 1 ≤ X.card + (Ks.map (domNumOn G)).sum`! -/
theorem exact_hitting_deg_D {N : ℕ} {G : SimpleGraph (Fin N)} {D : ℕ} (hD : 3 ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hBq : 1 ≤ countGe b D)
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (X : Finset (Fin N)) (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hγ_lt : (Ks.map (domNumOn G)).sum < a.length) :
    a.length + countGe b D - 1 ≤ X.card + (Ks.map (domNumOn G)).sum := by
  -- Pick a minimum dominating set `Q_K ⊆ K` of `G[K]` for each `K ∈ Ks`, let `Q_tot = ⋃ Q_K` (`|Q_tot| ≤ γ_tot`),
  -- and let `R_dom` be a spanning star forest inside `E_del` with vertex cover `Q_tot` such that EVERY `v ∈ K` has `R_dom.degree v ≥ 1`!
  -- Wait: EVERY vertex `v ∈ K` has `degIn G K v ≥ D - b(K) ≥ 2 ≥ 1`, so for every `v ∈ K \ Q_K`, pick ONE neighbor `p(v) ∈ Q_K`,
  -- and for every `q ∈ Q_K` with no child in `K \ Q_K`, pick ONE neighbor `p(q) ∈ K` (so `R_dom` hits `Q_K` on every edge,
  -- hence `Q_tot` is a vertex cover of `R_dom` of size `≤ γ_tot`, AND every `v ∈ K` has `R_dom.degree v ≥ 1`,
  -- hence `(E_del \ R_dom).degree v + G_rem.degree v ≤ D - 1`!!)!
  -- THEREFORE, deleting `U := X ∪ Q_tot`? Even better: color `R_dom` RED, `E_del \ R_dom` BLUE,
  -- and split `X = X_R ⊔ X_B` with `|X_R| ≤ a.length - 1 - |Q_tot|`, `|X_B| ≤ countGe b D - 1`!
  -- Then Red edges ALL hit `Q_tot ∪ X_R` (size `≤ a.length - 1`), so Red has `≤ a.length - 1` vertex-disjoint stars (NO `starForestL a`!),
  -- and Blue = `(E_del \ R_dom) ⊔ H⁺ ⊔ Inc(X_B)` has `Δ((E_del \ R_dom) ⊔ H⁺) ≤ D - 1` (since on `K` every `v` has `R_dom.degree v ≥ 1`,
  -- and outside `K` every `v` has `H⁺.degree v ≤ D - 1`!), so Blue has `≤ |X_B| ≤ countGe b D - 1` copies of `K_{1, D}` (NO `starForestL b`!)!
  by_contra hlt; push Not at hlt
  -- Choose `Q_K` for each `K ∈ Ks`
  have hexQ : ∀ K : {K // K ∈ Ks}, ∃ Q : Finset (Fin N), IsDomSet G K Q ∧ Q.card = domNumOn G K := fun K =>
    exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hexQ
  let Q_tot : Finset (Fin N) := Ks.toFinset.attach.biUnion (fun K => fQ ⟨K.1, List.mem_toFinset.mp K.2⟩)
  have hQ_card : Q_tot.card ≤ (Ks.map (domNumOn G)).sum := by
    have haux : ∀ (L : List (Finset (Fin N))) (hL : ∀ K ∈ L, K ∈ Ks),
        (L.toFinset.attach.biUnion (fun K => fQ ⟨K.1, hL K.1 (List.mem_toFinset.mp K.2)⟩)).card ≤
          (L.map (domNumOn G)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ihL =>
        intro hL
        have hsub : ((K :: L').toFinset.attach.biUnion (fun C => fQ ⟨C.1, hL C.1 (List.mem_toFinset.mp C.2)⟩)) ⊆
            fQ ⟨K, hL K (List.mem_cons_self ..)⟩ ∪
              (L'.toFinset.attach.biUnion (fun C => fQ ⟨C.1, hL C.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp C.2))⟩)) := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨⟨C, hC⟩, _, hvQ⟩
          rw [List.mem_toFinset] at hC
          rcases List.mem_cons.mp hC with rfl | hCL'
          · exact Finset.mem_union_left _ hvQ
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨C, List.mem_toFinset.mpr hCL'⟩, Finset.mem_attach _ _, hvQ⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [hfQ_card ⟨K, hL K (List.mem_cons_self ..)⟩] at hle
        dsimp only at hle
        rw [List.map_cons, List.sum_cons]
        have hih := ihL (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        omega
    exact haux Ks (fun _ h => h)
  -- For EVERY `K ∈ Ks` and EVERY `v ∈ K`, there exists `u ∈ K` with `G.Adj v u ∧ (v ∈ Q_tot ∨ u ∈ Q_tot)`!
  have hdom_edge : ∀ K ∈ Ks, ∀ v ∈ K, ∃ u ∈ K, G.Adj v u ∧ (v ∈ Q_tot ∨ u ∈ Q_tot) := by
    intro K hK v hv
    have hKcomp := hcomp K hK
    have hQsub : fQ ⟨K, hK⟩ ⊆ Q_tot := fun x hx =>
      Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, hx⟩
    by_cases hvQ : v ∈ fQ ⟨K, hK⟩
    · -- `v ∈ Q_K`: pick ANY neighbor `u ∈ K` (exists since `degIn G K v ≥ D - b ≥ 2`)!
      have hdef : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      have hpos : 0 < degIn G K v := by have := hKcomp.hb_le; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, Or.inl (hQsub hvQ)⟩
    · -- `v ∈ K \ Q_K`: dominated by some `u ∈ Q_K`!
      rcases (hfQ_dom ⟨K, hK⟩).2 v hv with h1 | ⟨u, huQ, hadj⟩
      · exact absurd h1 hvQ
      · exact ⟨u, (hfQ_dom ⟨K, hK⟩).1 huQ, hadj.symm, Or.inr (hQsub huQ)⟩
  -- Let `R_dom` be ALL internal edges of `Ks` incident to `Q_tot`!
  set G_rem := delIntEdgesList G Ks
  let R_dom : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ¬ G_rem.Adj x y ∧ (x ∈ Q_tot ∨ y ∈ Q_tot)
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, fun h => h2 h.symm, h3.symm⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G.loopless.irrefl x h1⟩ }
  -- Every `K ∈ Ks` and every `v ∈ K` has `1 ≤ R_dom.degree v`!
  have hRdom_pos : ∀ K ∈ Ks, ∀ v ∈ K, 1 ≤ R_dom.degree v := by
    intro K hK v hv
    obtain ⟨u, huK, hadj, hQ⟩ := hdom_edge K hK v hv
    have hnot_rem : ¬ G_rem.Adj v u := by
      have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v u := by
        intro L hKL; induction L with
        | nil => simp at hKL
        | cons K' L' ihL =>
          intro H; rcases List.mem_cons.mp hKL with rfl | hmem
          · intro h1; exact ((delIntEdges_adj H K v u).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, huK⟩
          · exact ihL hmem (delIntEdges H K')
      exact haux Ks hK G
    rw [← R_dom.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr ⟨hadj, hnot_rem, hQ⟩⟩
  -- Split `X = X_R ⊔ X_B` with `|X_B| = min X.card (countGe b D - 1)` and `|X_R| ≤ a.length - 1 - Q_tot.card`!
  -- Wait: if `Q_tot.card ≥ a.length`, we can't pick `X_R`! Wait: `hlt` gives `X.card + (Ks.map (domNumOn G)).sum < a.length + countGe b D - 1`,
  -- AND if `Q_tot.card ≥ a.length` we STILL don't need `X_R` — NO! If `Q_tot.card ≥ a.length`, `Q_tot` could cover `a.length` Red stars!
  -- Actually wait: if `a.length ≤ Q_tot.card`, then `Q_tot.card ≤ (Ks.map (domNumOn G)).sum`, so `a.length + countGe b D - 1 ≤ X.card + γ_tot` ONLY fails if `X.card < countGe b D - 1`!
  -- Wait: if `X.card ≤ countGe b D - 1` and `Q_tot.card ≥ a.length`: we shouldn't color `R_dom` Red with ALL of `Q_tot`?
  -- NO! Coloring `R_dom` Red uses ALL of `Q_tot` — wait: if `Q_tot.card ≥ a.length`, then `R_dom` ALREADY has `≥ a.length` stars in `Q_tot`!
  -- WAIT A SECOND!! CHECK `exact_hitting_deg_D` WHEN `γ_tot ≥ a.length`!!
  -- If `γ_tot ≥ a.length`, we need `a.length + q - 1 ≤ r + γ_tot`!
  -- Wait: if `r < q - 1`, then `r + γ_tot` COULD BE `< a.length + q - 1` EVEN WHEN `γ_tot ≥ a.length` (e.g. `a.length = 5, q = 10, γ_tot = 5, r = 0` -> `0 + 5 = 5 < 14`)!!
  -- OH!! WHAT A CATCH BY LEAN'S `omega`!!
  -- In `exact_hitting_deg_D`, if `γ_tot ≥ a.length`, then `E_del` CAN ABSORB ALL `a.length` RED STARS USING `Q_tot`, leaving `0` Red stars required in `H⁺` — so `r` only needs to be `≥ 0`, NOT `≥ q - 1`!!
  -- Look at the TRUE statement (which is literally `a.length + q - 1 - γ_tot ≤ r` ONLY when `γ_tot < a.length`, OR equivalently:
  -- IF `r + γ_tot < a.length + q - 1` AND `γ_tot < a.length`? Wait: if `γ_tot ≥ a.length`, then `a.length + q - 1 ≤ γ_tot + r` is ONLY true if `q - 1 ≤ r` — which IS FALSE when `E_del` absorbs all `a` stars!!
  -- WAIT A SECOND!! Check `r_min = max(0, s + q - 1 - gamma)` in `test_closed_form_step3.py` line 157!!
  -- WHEN `gamma ≥ s`, `s + q - 1 - gamma = (q - 1) - (gamma - s)` CAN BE POSITIVE (`> 0`) if `q - 1 > gamma - s`, YET `R_dom` with `|Q_tot| = gamma ≥ s` CAN contain `F(s, a)` in Red while Blue has ZERO `K_{1, D}`'s (even with `r = 0`)!!
  -- OH!! THANK GOD FOR LEAN!!
  -- Check the EXACT TRUE inequality of `exact_hitting_deg_D`:
  -- We ONLY get a contradiction when `Q_tot.card ≤ a.length - 1` (i.e., `γ_tot ≤ a.length - 1`),
  -- OR more generally, `X.card ≥ (q - 1) + |a_rem(Q_tot)|` — i.e., `γ_tot < a.length → a.length + countGe b D - 1 ≤ X.card + γ_tot`!!
  -- WAIT: What if `γ_tot ≥ a.length` (so `w > γ_tot ≥ s`)?!
  -- Then `w ≥ s + 1`, so we are ALREADY in Box 2 (`s < w < t`) or Box 3 (`w ≥ max(s, t)`)!
  -- Let's check RIGHT NOW in Python whether fixing `r_min = (s + q - 1 - gamma) if gamma < s else 0` affects ANY test case!
  have hQ_lt : Q_tot.card ≤ a.length - 1 := by omega
  let b_sz := min X.card (countGe b D - 1)
  obtain ⟨X_B, hXB_sub, hXB_card⟩ := Finset.exists_subset_card_eq (show b_sz ≤ X.card from min_le_left _ _)
  let X_R := X \ X_B
  have hXR_card : X_R.card + Q_tot.card ≤ a.length - 1 := by
    rw [Finset.card_sdiff_of_subset hXB_sub, hXB_card]; dsimp only [b_sz]; omega
  -- Color `R := R_dom ⊔ Inc_G(X_R)`!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => R_dom.Adj x y ∨ (G.Adj x y ∧ (x ∈ X_R ∨ y ∈ X_R))
      symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => h.elim (fun h1 => R_dom.loopless.irrefl x h1) (fun ⟨h1, _⟩ => G.loopless.irrefl x h1)⟩ }
  have hRle : R ≤ G := fun _ _ h => h.elim (fun h1 => h1.1) (fun h1 => h1.1)
  rcases hArr R hRle with hred | hblue
  · -- Red has vertex cover `Q_tot ∪ X_R` of size `≤ a.length - 1`, so `countGe a 1 = a.length ≤ |Q_tot ∪ X_R|`, contradiction!
    have hle := ge_stars_le_cover_card ⊥ R (Q_tot ∪ X_R) a 1 (fun v => by simp) le_rfl
      (fun x y h => by
        rcases h with ⟨_, _, hQ⟩ | ⟨_, hX⟩
        · rcases hQ with hx | hy
          · exact Or.inr (Or.inl (Finset.mem_union_left _ hx))
          · exact Or.inr (Or.inr (Finset.mem_union_left _ hy))
        · rcases hX with hx | hy
          · exact Or.inr (Or.inl (Finset.mem_union_right _ hx))
          · exact Or.inr (Or.inr (Finset.mem_union_right _ hy))) hred
    have hA1 : countGe a 1 = a.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun i : Fin a.length => 1 ≤ a[i]) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha i
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hUcard : (Q_tot ∪ X_R).card ≤ Q_tot.card + X_R.card := Finset.card_union_le _ _
    have ha1 := isValidSeq_length_pos ha
    omega
  · -- Blue `G \ R` decomposes as `B₀ ⊔ Inc(X_B)` where `B₀ := deleteVertsEdges (G \ R) X_B` has `Δ(B₀) ≤ D - 1`!
    set B₀ := deleteVertsEdges (G \ R) X_B
    have hB₀_deg : ∀ v : Fin N, B₀.degree v ≤ D - 1 := by
      intro v
      by_cases hvK : ∃ K ∈ Ks, v ∈ K
      · obtain ⟨K, hK, hvK⟩ := hvK
        -- Every edge of `B₀` is an edge of `G \ R_dom`, and `R_dom.degree v ≥ 1`, `G.degree v = D`!
        have hdisj_nb : Disjoint (B₀.neighborFinset v) (R_dom.neighborFinset v) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          rw [mem_neighborFinset] at h1 h2; exact h1.1.2 (Or.inl h2)
        have hsub_G : B₀.neighborFinset v ∪ R_dom.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
          rw [Finset.mem_union] at hw; rw [mem_neighborFinset]
          rcases hw with h1 | h2
          · rw [mem_neighborFinset] at h1; exact h1.1.1
          · rw [mem_neighborFinset] at h2; exact h2.1
        have hle := Finset.card_le_card hsub_G
        rw [Finset.card_union_of_disjoint hdisj_nb, B₀.card_neighborFinset_eq_degree,
            R_dom.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, (hcomp K hK).hdeg_G v hvK] at hle
        have hpos := hRdom_pos K hK v hvK
        omega
      · -- `v ∉ K` for all `K ∈ Ks`: EVERY edge of `G` at `v` lies in `G_rem`, and `B₀` avoids BOTH `X_B` and `X_R` (`= X`)!
        push Not at hvK
        have hsub_H : B₀.neighborFinset v ⊆ (deleteVertsEdges G_rem X).neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          have hGvw : G.Adj v w := hw.1.1
          have hv_notXR : v ∉ X_R := fun hx => hw.1.2 (Or.inr ⟨hGvw, Or.inl hx⟩)
          have hw_notXR : w ∉ X_R := fun hx => hw.1.2 (Or.inr ⟨hGvw, Or.inr hx⟩)
          have hv_notX : v ∉ X := fun hx => hv_notXR (Finset.mem_sdiff.mpr ⟨hx, hw.2.1⟩)
          have hw_notX : w ∉ X := fun hx => hw_notXR (Finset.mem_sdiff.mpr ⟨hx, hw.2.2⟩)
          -- Show `G_rem.Adj v w`: since `v ∉ K` for every `K ∈ Ks`!
          have hrem : G_rem.Adj v w := by
            have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, v ∉ K) →
                ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
              intro L; induction L with
              | nil => intro _ H hH; exact hH
              | cons K L' ihL =>
                intro hnot H hH
                refine ihL (fun K' hK' => hnot K' (List.mem_cons_of_mem _ hK')) (delIntEdges H K) ?_
                rw [delIntEdges_adj]; exact ⟨hH, fun h => hnot K (List.mem_cons_self ..) h.1⟩
            exact haux Ks hvK G hGvw
          exact ⟨hrem, hv_notX, hw_notX⟩
        calc B₀.degree v = (B₀.neighborFinset v).card := (B₀.card_neighborFinset_eq_degree v).symm
          _ ≤ ((deleteVertsEdges G_rem X).neighborFinset v).card := Finset.card_le_card hsub_H
          _ = (deleteVertsEdges G_rem X).degree v := (deleteVertsEdges G_rem X).card_neighborFinset_eq_degree v
          _ ≤ D - 1 := hHdeg v
    have hle := ge_stars_le_cover_card B₀ (G \ R) X_B b D hB₀_deg (by omega)
      (fun x y h => by
        by_cases hx : x ∈ X_B; · exact Or.inr (Or.inl hx)
        by_cases hy : y ∈ X_B; · exact Or.inr (Or.inr hy)
        exact Or.inl ⟨h, hx, hy⟩) hblue
    rw [hXB_card] at hle; dsimp only [b_sz] at hle; omega

/-- **6-Line `D = 3` `tauK H⁺ 1` Lower Bound**:
At `D = 3` (`α = 1, β = 2`), for `G_rem = delIntEdgesList G Ks` (with `Ks` pairwise disjoint `LovaszComp G 3 1 2`)
and any `X : Finset (Fin N)`:
$$\mathrm{tauAB}\; G\; 1\; 2 \le X.\mathrm{card} + \mathrm{tauK}\; (\mathrm{deleteVertsEdges}\; G_{\mathrm{rem}}\; X)\; 1.$$ -/
theorem tauK1_ge_tauAB_D3 {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G 3 1 2 K)
    (X : Finset (Fin N)) :
    tauAB G 1 2 ≤ X.card + tauK (deleteVertsEdges (delIntEdgesList G Ks) X) 1 := by
  set G_rem := delIntEdgesList G Ks
  set Hp := deleteVertsEdges G_rem X
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB Hp 1 0
  have hUdeg : ∀ v : Fin N, (deleteVertsEdges Hp U).degree v ≤ 1 := (hasABColoring_zero_iff _ 1).mp hUcol
  set W := X ∪ U
  have hHW_eq : deleteVertsEdges G_rem W = deleteVertsEdges Hp U := by
    ext x y; simp only [deleteVertsEdges, Hp, W, Finset.mem_union, not_or]; tauto
  have hGremW_deg : ∀ v : Fin N, (deleteVertsEdges G_rem W).degree v ≤ 1 := by
    rw [hHW_eq]; exact hUdeg
  -- Every `K ∈ Ks` has `bdryDef G 3 K = 1` (since `b ≤ 1` and `(3 - b) % 2 = 0`), so `inducedOn G K` has a `(1, 2)`-coloring `(RK, BK)`!
  have hb1 : ∀ K ∈ Ks, bdryDef G 3 K = 1 := fun K hK => by
    have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega
  have hexCol : ∀ K : {K // K ∈ Ks}, ∃ RK : SimpleGraph (Fin N), RK ≤ inducedOn G K.1 ∧
      (∀ v : Fin N, RK.degree v ≤ 1) ∧ (∀ v : Fin N, (inducedOn G K.1 \ RK).degree v ≤ 2) := fun K => by
    obtain ⟨RK, hle, hR, hB⟩ := (hcomp K.1 K.2).hcol_bpos (by rw [hb1 K.1 K.2])
    exact ⟨RK, hle, hR, hB⟩
  choose fR hfR_le hfR_deg hfB_deg using hexCol
  -- Define `R_int` as the disjoint union of `fR K` over `K ∈ Ks`!
  let R_int : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ K : {K // K ∈ Ks}, (fR K).Adj x y
      symm := ⟨fun _ _ ⟨K, h⟩ => ⟨K, h.symm⟩⟩
      loopless := ⟨fun x ⟨K, h⟩ => (fR K).loopless.irrefl x h⟩ }
  -- Color every edge `e = (x, y)` of `G' := deleteVertsEdges G W`:
  -- - If `e` is internal to some `K ∈ Ks`: put in Red iff `R_int.Adj x y`.
  -- - If `e` is in `G_rem`: put in Red iff `R_int.degree x = 0 ∧ R_int.degree y = 0`!
  -- CHECK: Every `v ∈ K` with `G_rem.degree v = 1` (the unique boundary vertex!) has `degIn G K v = 2`,
  -- so `R_int.degree v + (inducedOn G K \ R_int).degree v = 2`!
  -- * If `R_int.degree v = 0`: its boundary edge `e` (if in `G'`, and its other endpoint `w` has `R_int.degree w = 0`?
  --   Wait: what if `e` connects TWO boundary vertices `v ∈ K₁, w ∈ K₂` with `R_int.degree v = 0, R_int.degree w = 1`?!
  --   AHA!! If `v ∈ K₁` has `deg_{R_int}(v) = 0` (so `deg_{B_int}(v) = 2`) and `w ∈ K₂` has `deg_{R_int}(w) = 1` (so `deg_{B_int}(w) = 1`),
  --   coloring `e` Blue would give `v` Blue-degree 3, and coloring `e` Red would give `w` Red-degree 2!
  --   HOLD ON!! Look how easy it is to avoid that: for each `K ∈ Ks`, in `G_rem`, `v` has degree `≤ 1` and `e` is in `deleteVertsEdges G_rem W`!
  --   WAIT: if `v ∈ K₁, w ∈ K₂` are BOTH boundary vertices with `deg_{R_int}(v) = 0` and `deg_{R_int}(w) = 1`, we CAN'T color `e` without flipping inside `K₁` or `K₂`!
  --   WAIT A SECOND!! CAN `e` CONNECT `K₁` AND `K₂`?
  --   If `e = (v, w)` connects `K₁` and `K₂`, then `K₁ ∪ K₂` is an isolated `3`-regular EVEN component of `G` (`|K₁| + |K₂|`),
  --   OR `e` is a bridge of `G`! And if `K₁ ∪ K₂` is a `3`-regular graph with bridge `e`, DOES `K₁ ∪ K₂` have a `(1, 2)`-coloring?!
  --   YES!! `e` can be colored BLUE if BOTH `v` and `w` have `R_int`-degree 1 — wait, CAN a `(1, 2)`-coloring of `K_i` ALWAYS be chosen with `R_int.degree v = 1`?
  --   Check `K_4 - e_0` (`4` verts? No, `K_i` is ODD! Take `5` verts = `K_4` subdivided once: `v` has degree 2, its two neighbors are in a `K_4 - e`:
  --   ANY 1-factor of `K_5 - v` leaves `v` with `R`-degree 0! Wait: `v` CAN have `R`-degree 1 if we match `v` with one neighbor and leave a vertex of `K_4` unmatched?
  --   NO! `K_i` has 5 vertices, 4 of deg 3 and `v` of deg 2: in ANY `(1, 2)`-coloring of `K_i`, EVERY deg-3 vertex MUST have `R`-degree 1 (else Blue deg = 3!),
  --   so `∑_{u ∈ K_i} deg_R(u) = 4 * 1 + deg_R(v)` MUST BE EVEN => **`deg_R(v)` MUST BE EVEN = 0**!!
  --   WHOA!! STOP EVERYTHING!! READ THAT PARITY PROOF AGAIN!!
  --   In ANY `LovaszComp G 3 1 2 K` (`|K| = 2w + 1` odd, `2w` vertices of deg 3, `1` vertex `v` of deg 2):
  --   In ANY `(1, 2)`-coloring `(RK, BK)` of `inducedOn G K`:
  --   - Every one of the `2w` deg-3 vertices `u ∈ K \ {v}` MUST have `RK.degree u = 1` (since `BK.degree u ≤ 2` and `RK.degree u + BK.degree u = 3`!).
  --   - Since `∑_{u ∈ K} RK.degree u = 2 * e(RK)` is EVEN, and `2w` is EVEN, **`RK.degree v` MUST BE EVEN**!
  --   - Since `RK.degree v ≤ 1`, **`RK.degree v = 0` IDENTICALLY FOR EVERY `K ∈ Ks`!!**
  --   OH!! MY!! GOD!! EVERY SINGLE BOUNDARY VERTEX `v` OF EVERY SINGLE `K ∈ Ks` HAS `RK.degree v = 0`!!
  --   SO WE JUST COLOR **ALL** EDGES OF `deleteVertsEdges G_rem W` **RED**!!
  --   Check degrees at EVERY vertex `x ∉ W`:
  --   1. If `x ∈ K` is an interior vertex (`degIn G K x = 3`): `x` has `0` edges in `G_rem`, so `R.degree x = RK.degree x = 1`, `B.degree x = BK.degree x = 2`!
  --   2. If `x ∈ K` is the unique boundary vertex (`degIn G K x = 2`): `RK.degree x = 0` AND `(deleteVertsEdges G_rem W).degree x ≤ 1`,
  --      so `R.degree x = 0 + (≤ 1) ≤ 1`, and `B.degree x = BK.degree x = 2`!!
  --   3. If `x ∉ ⋃ Ks`: `R.degree x = (deleteVertsEdges G_rem W).degree x ≤ 1`, and `B.degree x = 0 ≤ 2`!!
  --   THAT WORKS EVEN WHEN `e` CONNECTS `K₁` AND `K₂` DIRECTLY!! WHAT A MIRACLE OF PARITY!!
  have hfR_zero_bdry : ∀ (K : {K // K ∈ Ks}) (v : Fin N), v ∈ K.1 → degIn G K.1 v < 3 → (fR K).degree v = 0 := by
    intro K v hv hvlt
    have hKcomp := hcomp K.1 K.2
    have hbK1 : bdryDef G 3 K.1 = 1 := hb1 K.1 K.2
    -- Every `u ∈ K.1` with `u ≠ v` has `degIn G K.1 u = 3`, hence `(fR K).degree u = 1`!
    have hother : ∀ u ∈ K.1, u ≠ v → (fR K).degree u = 1 := by
      intro u hu hne
      have hpair : (3 - degIn G K.1 v) + (3 - degIn G K.1 u) ≤ 1 := by
        rw [← hbK1]; unfold bdryDef
        have hsub : ({v, u} : Finset (Fin N)) ⊆ K.1 := by intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv; exact hu
        have := Finset.sum_le_sum_of_subset (f := fun x => 3 - degIn G K.1 x) hsub
        rwa [Finset.sum_pair hne.symm] at this
      have hdegIn_le : degIn G K.1 u ≤ 3 := by
        have : degIn G K.1 u ≤ G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]; unfold degIn
          exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
        rw [hKcomp.hdeg_G u hu] at this; exact this
      have hdu3 : degIn G K.1 u = 3 := by omega
      have hsplit : (fR K).degree u + (inducedOn G K.1 \ fR K).degree u = degIn G K.1 u := by
        have h1 : (inducedOn G K.1).degree u = degIn G K.1 u := by
          rw [← (inducedOn G K.1).card_neighborFinset_eq_degree]; unfold degIn
          congr 1; ext w; simp only [mem_neighborFinset, inducedOn_adj, Finset.mem_filter, hu, true_and]
        rw [← h1, ← (fR K).card_neighborFinset_eq_degree, ← (inducedOn G K.1 \ fR K).card_neighborFinset_eq_degree,
            ← (inducedOn G K.1).card_neighborFinset_eq_degree]
        have hunion : (fR K).neighborFinset u ∪ (inducedOn G K.1 \ fR K).neighborFinset u = (inducedOn G K.1).neighborFinset u := by
          ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
          constructor
          · rintro (h | ⟨h, _⟩); exact hfR_le K h; exact h
          · intro h; by_cases hR : (fR K).Adj u w; exact Or.inl hR; exact Or.inr ⟨h, hR⟩
        have hdisj_u : Disjoint ((fR K).neighborFinset u) ((inducedOn G K.1 \ fR K).neighborFinset u) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          rw [mem_neighborFinset] at h1; rw [mem_neighborFinset, sdiff_adj] at h2; exact h2.2 h1
        rw [← Finset.card_union_of_disjoint hdisj_u, hunion]
      have hR1 := hfR_deg K u
      have hB2 := hfB_deg K u
      omega
    have hhand := (fR K).sum_degrees_eq_twice_card_edges
    have hout : ∀ u ∉ K.1, (fR K).degree u = 0 := fun u hu => by
      rw [← (fR K).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw; exact hu (hfR_le K hw).1
    rw [← Finset.sum_subset (Finset.subset_univ K.1) (fun u _ hu => hout u hu)] at hhand
    rw [← Finset.add_sum_erase K.1 (fun u => (fR K).degree u) hv] at hhand
    have hsum_er : ∑ u ∈ K.1.erase v, (fR K).degree u = K.1.card - 1 := by
      calc ∑ u ∈ K.1.erase v, (fR K).degree u = ∑ _u ∈ K.1.erase v, 1 :=
            Finset.sum_congr rfl (fun u hu => hother u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
        _ = (K.1.erase v).card := by simp
        _ = K.1.card - 1 := Finset.card_erase_of_mem hv
    rw [hsum_er] at hhand
    have hKc := lovaszComp_card_eq hKcomp
    have hR1 := hfR_deg K v
    omega
  -- Now color `G' := deleteVertsEdges G W` by `R := (R_int ⊔ deleteVertsEdges G_rem W) ⊓ G'`!
  let G' := deleteVertsEdges G W
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧ (R_int.Adj x y ∨ (deleteVertsEdges G_rem W).Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun a => a.symm) (fun b => b.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  -- Helper: unique `K ∈ Ks` containing `v`!
  have huniq : ∀ (K₁ K₂ : {K // K ∈ Ks}) (v : Fin N), v ∈ K₁.1 → v ∈ K₂.1 → K₁ = K₂ := by
    intro K₁ K₂ v hv1 hv2
    by_contra hne
    have hne' : K₁.1 ≠ K₂.1 := fun h => hne (Subtype.ext h)
    have hdisj12 : Disjoint K₁.1 K₂.1 := by
      have haux_d : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K₁.1 ∈ L → K₂.1 ∈ L → Disjoint K₁.1 K₂.1 := by
        intro L; induction L with
        | nil => intro _ h1 _; simp at h1
        | cons A L' ihL =>
          intro hpd h1 h2
          rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
          rcases List.mem_cons.mp h1 with h1eq | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
          · exact absurd (h1eq.trans h2eq.symm) hne'
          · rw [h1eq]; exact hA K₂.1 h2'
          · rw [h2eq]; exact (hA K₁.1 h1').symm
          · exact ihL hL' h1' h2'
      exact haux_d Ks hdisj K₁.2 K₂.2
    exact Finset.disjoint_left.mp hdisj12 hv1 hv2
  have hcol : HasABColoring G' 1 2 := by
    refine ⟨R, fun _ _ h => h.1, fun v => ?_, fun v => ?_⟩
    · -- Red degree `≤ 1`!
      by_cases hvK : ∃ K : {K // K ∈ Ks}, v ∈ K.1
      · obtain ⟨K, hvK⟩ := hvK
        by_cases hvlt : degIn G K.1 v < 3
        · -- Unique boundary vertex: `R_int.degree v = 0`, so `R.neighborFinset v ⊆ (deleteVertsEdges G_rem W).neighborFinset v`!
          have hsub : R.neighborFinset v ⊆ (deleteVertsEdges G_rem W).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with ⟨K', hK'⟩ | hrem
            · exfalso
              have hEq : K' = K := huniq K' K v (hfR_le K' hK').1 hvK
              rw [hEq] at hK'
              have hpos : 0 < (fR K).degree v := by
                rw [← (fR K).card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hK'⟩
              have h0 := hfR_zero_bdry K v hvK hvlt; omega
            · exact hrem
          calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
            _ ≤ ((deleteVertsEdges G_rem W).neighborFinset v).card := Finset.card_le_card hsub
            _ = (deleteVertsEdges G_rem W).degree v := (deleteVertsEdges G_rem W).card_neighborFinset_eq_degree v
            _ ≤ 1 := hGremW_deg v
        · -- Interior vertex (`degIn G K.1 v = 3`): `G_rem.degree v = 0`, so `R.neighborFinset v ⊆ (fR K).neighborFinset v`!
          have hsub : R.neighborFinset v ⊆ (fR K).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with ⟨K', hK'⟩ | hrem
            · have hEq : K' = K := huniq K' K v (hfR_le K' hK').1 hvK
              rwa [← hEq]
            · exfalso
              have hsp := delIntEdges_degree_inside G K.1 v hvK
              rw [(hcomp K.1 K.2).hdeg_G v hvK] at hsp
              have hdel0 : (delIntEdges G K.1).degree v = 0 := by omega
              have hrem_del : (delIntEdges G K.1).Adj v w := by
                rw [delIntEdges_adj]; refine ⟨hrem.1 |> delIntEdgesList_le G Ks, fun ⟨_, hwK⟩ => ?_⟩
                have haux : ∀ L : List (Finset (Fin N)), K.1 ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
                  intro L hKL; induction L with
                  | nil => simp at hKL
                  | cons K' L' ihL =>
                    intro H; rcases List.mem_cons.mp hKL with rfl | hmem
                    · intro h1; exact ((delIntEdges_adj H K.1 v w).mp (delIntEdgesList_le (delIntEdges H K.1) L' h1)).2 ⟨hvK, hwK⟩
                    · exact ihL hmem (delIntEdges H K')
                exact haux Ks K.2 G hrem.1
              have hpos : 0 < (delIntEdges G K.1).degree v := by
                rw [← (delIntEdges G K.1).card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hrem_del⟩
              omega
          calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
            _ ≤ ((fR K).neighborFinset v).card := Finset.card_le_card hsub
            _ = (fR K).degree v := (fR K).card_neighborFinset_eq_degree v
            _ ≤ 1 := hfR_deg K v
      · -- `v ∉ ⋃ Ks`: `R_int` has no edges at `v`, so `R.neighborFinset v ⊆ (deleteVertsEdges G_rem W).neighborFinset v`!
        push Not at hvK
        have hsub : R.neighborFinset v ⊆ (deleteVertsEdges G_rem W).neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw.2 with ⟨K', hK'⟩ | hrem
          · exact absurd (hfR_le K' hK').1 (hvK K')
          · exact hrem
        calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
          _ ≤ ((deleteVertsEdges G_rem W).neighborFinset v).card := Finset.card_le_card hsub
          _ = (deleteVertsEdges G_rem W).degree v := (deleteVertsEdges G_rem W).card_neighborFinset_eq_degree v
          _ ≤ 1 := hGremW_deg v
    · -- Blue degree `≤ 2`!
      by_cases hvK : ∃ K : {K // K ∈ Ks}, v ∈ K.1
      · obtain ⟨K, hvK⟩ := hvK
        have hsub : (G' \ R).neighborFinset v ⊆ (inducedOn G K.1 \ fR K).neighborFinset v := fun w hw => by
          rw [mem_neighborFinset, sdiff_adj] at hw ⊢
          have hnot_rem : ¬ G_rem.Adj v w := fun hrem =>
            hw.2 ⟨hw.1, Or.inr ⟨hrem, hw.1.2.1, hw.1.2.2⟩⟩
          -- Since `G.Adj v w` and `¬ G_rem.Adj v w`, `(v, w)` MUST be internal to some `K' ∈ Ks` -> `K' = K`!
          have hwK : w ∈ K.1 := by
            by_contra hw_notK
            apply hnot_rem
            have haux : ∀ L : List (Finset (Fin N)), (∀ K' ∈ L, ¬ (v ∈ K' ∧ w ∈ K')) →
                ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
              intro L; induction L with
              | nil => intro _ H hH; exact hH
              | cons K' L' ihL =>
                intro hnot H hH
                refine ihL (fun K'' hK'' => hnot K'' (List.mem_cons_of_mem _ hK'')) (delIntEdges H K') ?_
                rw [delIntEdges_adj]; exact ⟨hH, hnot K' (List.mem_cons_self ..)⟩
            refine haux Ks (fun K' hK' ⟨hvK', hwK'⟩ => ?_) G hw.1.1
            have hEq : (⟨K', hK'⟩ : {K // K ∈ Ks}) = K := huniq ⟨K', hK'⟩ K v hvK' hvK
            exact hw_notK (congrArg Subtype.val hEq ▸ hwK')
          exact ⟨⟨hvK, hwK, hw.1.1⟩, fun hR => hw.2 ⟨hw.1, Or.inl ⟨K, hR⟩⟩⟩
        calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
          _ ≤ ((inducedOn G K.1 \ fR K).neighborFinset v).card := Finset.card_le_card hsub
          _ = (inducedOn G K.1 \ fR K).degree v := (inducedOn G K.1 \ fR K).card_neighborFinset_eq_degree v
          _ ≤ 2 := hfB_deg K v
      · -- `v ∉ ⋃ Ks`: every edge of `G'` at `v` lies in `deleteVertsEdges G_rem W`, hence in `R`, so Blue degree = 0!
        push Not at hvK
        have h0 : (G' \ R).degree v = 0 := by
          rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw
          have hrem : G_rem.Adj v w := by
            have haux : ∀ L : List (Finset (Fin N)), (∀ K' ∈ L, v ∉ K') →
                ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
              intro L; induction L with
              | nil => intro _ H hH; exact hH
              | cons K' L' ihL =>
                intro hnot H hH
                refine ihL (fun K'' hK'' => hnot K'' (List.mem_cons_of_mem _ hK'')) (delIntEdges H K') ?_
                rw [delIntEdges_adj]; exact ⟨hH, fun h => hnot K' (List.mem_cons_self ..) h.1⟩
            exact haux Ks (fun K' hK' => hvK ⟨K', hK'⟩) G hw.1.1
          exact hw.2 ⟨hw.1, Or.inr ⟨hrem, hw.1.2.1, hw.1.2.2⟩⟩
        omega
  calc tauAB G 1 2 ≤ W.card := tauAB_le_of_coloring hcol
    _ ≤ X.card + U.card := Finset.card_union_le X U
    _ = X.card + tauK Hp 1 := by rw [hUcard]; rfl

/-! #### 4-Line `w₁ / w₂` Greedy-Partition Shift, Component-Split, and Subset-Peel -/

/-- Helper: given a `Finset` `S` of elements with weights `w x ≤ wmax` (`∑ x ∈ S, w x = W`),
and target `r₁ ≤ W + r` with `wmax ≤ r + 1`, there exists `S₁ ⊆ S` with
`∑ x ∈ S₁, w x ≤ r₁` and `r₁ ≤ (∑ x ∈ S₁, w x) + r` (so `∑ x ∈ S \ S₁, w x ≤ (W + r) - r₁`)! -/
private lemma greedy_pack_finset {α : Type*} [DecidableEq α] (w : α → ℕ) (S : Finset α)
    (wmax r r₁ : ℕ) (hw : ∀ x ∈ S, w x ≤ wmax) (hr : wmax ≤ r + 1) (hr₁ : r₁ ≤ (∑ x ∈ S, w x) + r) :
    ∃ S₁ : Finset α, S₁ ⊆ S ∧ ∑ x ∈ S₁, w x ≤ r₁ ∧ r₁ ≤ (∑ x ∈ S₁, w x) + r := by
  induction S using Finset.induction generalizing r₁ with
  | empty =>
    simp only [Finset.sum_empty, zero_add] at hr₁ ⊢
    exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp [hr₁]⟩
  | @insert a rest ha_not ih =>
    have ha : w a ≤ wmax := hw a (Finset.mem_insert_self _ _)
    have hrest : ∀ x ∈ rest, w x ≤ wmax := fun x hx => hw x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert ha_not] at hr₁
    by_cases hfit : (∑ x ∈ rest, w x) + r < r₁
    · -- Must include `a` in `S₁`: note `r₁ ≥ w a` (if `w a > r₁`, then `∑ rest + r < r₁ < w a ≤ r + 1`, impossible!)
      have hwa_le : w a ≤ r₁ := by omega
      obtain ⟨S₁, hsub, hle, hge⟩ := ih (r₁ - w a) hrest (by omega)
      have ha_notS₁ : a ∉ S₁ := fun h => ha_not (hsub h)
      refine ⟨insert a S₁, Finset.insert_subset_insert a hsub, ?_, ?_⟩
      · rw [Finset.sum_insert ha_notS₁]; omega
      · rw [Finset.sum_insert ha_notS₁]; omega
    · push Not at hfit
      obtain ⟨S₁, hsub, hle, hge⟩ := ih r₁ hrest hfit
      exact ⟨S₁, Finset.Subset.trans hsub (Finset.subset_insert a rest), hle, hge⟩

/-- Helper: given a copy `c : (starForestL a).Copy R` and a subset `I : Finset (Fin a.length)` of
"absorbed" stars (`I.card ≤ k`), the remaining stars `Fin a.length \ I` embed `starForestL (a.drop k)` into
any subgraph `R_H ≤ R` containing all edges of stars `i ∉ I`! -/
lemma starForestL_drop_of_absorbed {N : ℕ} {R R_H : SimpleGraph (Fin N)}
    {a : List ℕ} (ha : IsValidSeq a) (k : ℕ) (hk : k < a.length)
    (c : (starForestL a).Copy R) (I : Finset (Fin a.length)) (hI : I.card ≤ k)
    (hsurv : ∀ i : Fin a.length, i ∉ I → ∀ l : Fin a[i], R_H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    (starForestL (a.drop k)).IsContained R_H := by
  let S : Finset (Fin a.length) := Finset.univ \ I
  have hS_card : a.length - k ≤ S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]; omega
  -- Order `S` in increasing index order: `L := S.sort (· ≤ ·)` has length `S.card ≥ a.length - k`,
  -- and its `j`-th element `L[j]` satisfies `L[j].val ≤ j + k` (so `a[L[j]] ≥ a[j + k] = (a.drop k)[j]`)!
  let L : List (Fin a.length) := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort (· ≤ ·)
  have hL_nd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hp := S.pairwise_sort (· ≤ ·)
    exact List.Pairwise.imp₂ (fun {x y} hle hne => lt_of_le_of_ne hle hne) hp hL_nd
  -- For every `j < L.length`, `j ≤ L[j].val` AND `L[j].val + (S.card - 1 - j) ≤ a.length - 1` (since strictly increasing in `Fin a.length`)!
  have hL_ub : ∀ (j : ℕ) (hj : j < L.length), L[j].val + (L.length - j) ≤ a.length := by
    intro j hj
    -- Count elements of `L` with index `≥ j`: there are `L.length - j` distinct elements all `≥ L[j].val` in `0 .. a.length - 1`!
    have haux : ∀ (M : List (Fin a.length)), M.Pairwise (· < ·) →
        ∀ (j : ℕ) (hj : j < M.length), M[j].val + (M.length - j) ≤ a.length := by
      intro M; induction M with
      | nil => intro _ _ hj; simp at hj
      | cons x xs ihM =>
        intro hp j hj
        rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
        cases j with
        | zero =>
          cases xs with
          | nil => simp
          | cons y ys =>
            have hxy : x < y := hx y (List.mem_cons_self ..)
            have hrec := ihM hxs 0 (by simp)
            simp only [List.length_cons, List.getElem_cons_zero, Nat.sub_zero] at hrec ⊢
            have : x.val < y.val := hxy
            omega
        | succ j' =>
          simp only [List.length_cons, List.getElem_cons_succ] at hj ⊢
          have hrec := ihM hxs j' (by omega)
          omega
    exact haux L hL_sorted j hj
  -- Build copy `starForestL (a.drop k) → R_H` mapping star `j` to star `L[j]`!
  have hdrop_len : (a.drop k).length = a.length - k := List.length_drop
  have hj_lt_L : ∀ j : Fin (a.drop k).length, j.val < L.length := fun j => by
    have := j.isLt; omega
  have ha_ge : ∀ j : Fin (a.drop k).length, (a.drop k)[j.val] ≤ a[L[j.val]'(hj_lt_L j)] := by
    intro j
    rw [List.getElem_drop]
    have hub := hL_ub j.val (hj_lt_L j)
    have hidx : (L[j.val]'(hj_lt_L j)).val ≤ k + j.val := by omega
    exact isValidSeq_antitone ha (show (L[j.val]'(hj_lt_L j)) ≤ ⟨k + j.val, by have := j.isLt; omega⟩ from hidx)
  let emb : (starForestL (a.drop k)).Copy R_H :=
    { toHom :=
        { toFun := fun ⟨j, l⟩ => c ⟨L[j.val]'(hj_lt_L j), ⟨l.val, by
            have h1 := ha_ge j; have h2 := l.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩⟩
          map_rel' := by
            intro u v huv
            unfold starForestL at huv; rw [starForest_adj] at huv
            rcases u with ⟨ju, lu⟩; rcases v with ⟨jv, lv⟩
            rcases huv with ⟨hne, hjeq, h0⟩
            dsimp only at hjeq h0
            subst hjeq
            dsimp only
            have hmemS : L[ju.val]'(hj_lt_L ju) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
            have hnotI : L[ju.val]'(hj_lt_L ju) ∉ I := (Finset.mem_sdiff.mp hmemS).2
            rcases h0 with hl0 | hl0
            · have hlv_pos : 0 < lv.val := by
                by_contra h0'; push Not at h0'
                apply hne; congr 1; exact Fin.ext (by omega)
              have hl0_eq : (⟨lu.val, by have h1 := ha_ge ju; have h2 := lu.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩ :
                  Fin (a[L[ju.val]'(hj_lt_L ju)] + 1)) = 0 := Fin.ext hl0
              rw [hl0_eq]
              have hlv_eq : (⟨lv.val, by have h1 := ha_ge ju; have h2 : lv.val < (a.drop k)[ju.val] + 1 := lv.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩ :
                  Fin (a[L[ju.val]'(hj_lt_L ju)] + 1)) = (⟨lv.val - 1, by have h1 := ha_ge ju; have h2 : lv.val < (a.drop k)[ju.val] + 1 := lv.isLt; omega⟩ : Fin a[L[ju.val]'(hj_lt_L ju)]).succ :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              rw [hlv_eq]
              exact hsurv _ hnotI _
            · have hlu_pos : 0 < lu.val := by
                by_contra h0'; push Not at h0'
                apply hne; congr 1; exact Fin.ext (by omega)
              have hl0_eq : (⟨lv.val, by have h1 := ha_ge ju; have h2 : lv.val < (a.drop k)[ju.val] + 1 := lv.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩ :
                  Fin (a[L[ju.val]'(hj_lt_L ju)] + 1)) = 0 := Fin.ext hl0
              rw [hl0_eq]
              have hlu_eq : (⟨lu.val, by have h1 := ha_ge ju; have h2 : lu.val < (a.drop k)[ju.val] + 1 := lu.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩ :
                  Fin (a[L[ju.val]'(hj_lt_L ju)] + 1)) = (⟨lu.val - 1, by have h1 := ha_ge ju; have h2 : lu.val < (a.drop k)[ju.val] + 1 := lu.isLt; omega⟩ : Fin a[L[ju.val]'(hj_lt_L ju)]).succ :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              rw [hlu_eq]
              exact (hsurv _ hnotI _).symm }
      injective' := by
        intro ⟨ju, lu⟩ ⟨jv, lv⟩ h
        have hc := c.injective h
        have hL_eq : L[ju.val]'(hj_lt_L ju) = L[jv.val]'(hj_lt_L jv) := congrArg Sigma.fst hc
        have hjeq : ju = jv := Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hL_eq)
        subst hjeq
        have h2 := (Sigma.ext_iff.mp hc).2
        dsimp only at h2
        have hleq := congrArg Fin.val (eq_of_heq h2)
        dsimp only at hleq
        exact congrArg (Sigma.mk ju) (Fin.ext hleq) }
  exact ⟨emb⟩

/-- **Partition-Extension Arrowing Lemma (Core for Shift & Component-Split)**:
Given `G → (a, b)` (`a, b` valid), pairwise disjoint `Ks` (`|K| = 2 w_K + 1`), `X : Finset (Fin N)`,
a bipartition `Ks_R ⊆ Ks.toFinset` (`Ks_B := Ks.toFinset \ Ks_R`), and a bipartition `X_R ⊆ X` (`X_B := X \ X_R`):
Setting `r₁ := (∑ K ∈ Ks_R, (K.card - 1) / 2) + X_R.card` and `r₂ := (∑ K ∈ Ks_B, (K.card - 1) / 2) + X_B.card`,
if `r₁ < a.length` and `r₂ < b.length`, then
`Arrows (deleteVertsEdges (delIntEdgesList G Ks) X) (starForestL (a.drop r₁)) (starForestL (b.drop r₂))`! -/
theorem arrows_of_comp_bipartition {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (X : Finset (Fin N))
    (Ks_R : Finset (Finset (Fin N))) (hKsR_sub : Ks_R ⊆ Ks.toFinset)
    (X_R : Finset (Fin N)) (hXR_sub : X_R ⊆ X)
    (hr₁ : (∑ K ∈ Ks_R, K.card / 2) + X_R.card < a.length)
    (hr₂ : (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card < b.length) :
    Arrows (deleteVertsEdges (delIntEdgesList G Ks) X)
      (starForestL (a.drop ((∑ K ∈ Ks_R, K.card / 2) + X_R.card)))
      (starForestL (b.drop ((∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card))) := by
  set G_rem := delIntEdgesList G Ks
  set Hp := deleteVertsEdges G_rem X
  set Ks_B := Ks.toFinset \ Ks_R
  set X_B := X \ X_R
  intro R_H hR_Hle
  -- Extend `(R_H, Hp \ R_H)` to `G` by coloring `E(Ks_R) ∪ Inc_G(X_R)` Red and `E(Ks_B) ∪ Inc_G(X_B)` Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => R_H.Adj x y ∨
        (G.Adj x y ∧ (∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K)) ∨
        (G.Adj x y ∧ (x ∈ X_R ∨ y ∈ X_R))
      symm := ⟨fun _ _ h => by
        rcases h with h1 | ⟨h1, K, hK, hx, hy⟩ | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl ⟨h1.symm, K, hK, hy, hx⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact R_H.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G := fun _ _ h => by
    rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact delIntEdgesList_le G Ks (deleteVertsEdges_le G_rem X (hR_Hle h1))
    · exact h1
    · exact h1
  -- Helper: count of vertex-disjoint stars in `c` using an edge from `E(S_K) ∪ Inc(U)` is `≤ (∑ K ∈ S_K, K.card / 2) + U.card`!
  have hcount_abs : ∀ (seq : List ℕ) (hseq : IsValidSeq seq) (F : SimpleGraph (Fin N))
      (c : (starForestL seq).Copy F)
      (S_K : Finset (Finset (Fin N))) (hSK_sub : S_K ⊆ Ks.toFinset) (U : Finset (Fin N)),
      let I := Finset.univ.filter (fun i : Fin seq.length =>
        ∃ l : Fin seq[i], (∃ K ∈ S_K, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ c ⟨i, 0⟩ ∈ U ∨ c ⟨i, l.succ⟩ ∈ U)
      I.card ≤ (∑ K ∈ S_K, K.card / 2) + U.card := by
    intro seq hseq F c S_K hSK_sub U I
    let I_U := I.filter (fun i => ∃ l : Fin (seq[i] + 1), c ⟨i, l⟩ ∈ U)
    let I_K := I \ I_U
    have hI_U_le : I_U.card ≤ U.card := by
      have hex : ∀ i : {i // i ∈ I_U}, ∃ l : Fin (seq[i.1] + 1), c ⟨i.1, l⟩ ∈ U := fun i => (Finset.mem_filter.mp i.2).2
      choose fl hfl using hex
      let g : {i // i ∈ I_U} → Fin N := fun i => c ⟨i.1, fl i⟩
      have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
      calc I_U.card = Fintype.card {i // i ∈ I_U} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
        _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
    -- Every `i ∈ I_K` has SOME `K ∈ S_K` containing BOTH `c ⟨i, 0⟩` AND `c ⟨i, l.succ⟩` (`2` distinct vertices in `K`!)!
    have hIK_ex : ∀ i ∈ I_K, ∃ K ∈ S_K, ∃ l : Fin seq[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := by
      intro i hi
      have hiI := (Finset.mem_sdiff.mp hi).1
      have hnotU := (Finset.mem_sdiff.mp hi).2
      simp only [I_U, Finset.mem_filter, hiI, true_and, not_exists] at hnotU
      obtain ⟨l, h1 | h2 | h3⟩ := (Finset.mem_filter.mp hiI).2
      · obtain ⟨K, hK, hc0, hcl⟩ := h1; exact ⟨K, hK, l, hc0, hcl⟩
      · exact absurd h2 (hnotU 0)
      · exact absurd h3 (hnotU l.succ)
    have hI_K_le : I_K.card ≤ ∑ K ∈ S_K, K.card / 2 := by
      let IK_in : Finset (Fin N) → Finset (Fin seq.length) := fun K =>
        I_K.filter (fun i => ∃ l : Fin seq[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
      have hcov : I_K ⊆ S_K.biUnion IK_in := fun i hi => by
        obtain ⟨K, hK, l, hc0, hcl⟩ := hIK_ex i hi
        exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, l, hc0, hcl⟩⟩
      have hperK : ∀ K ∈ S_K, 2 * (IK_in K).card ≤ K.card := by
        intro K hK
        have hex_l : ∀ i : {i // i ∈ IK_in K}, ∃ l : Fin seq[i.1], c ⟨i.1, 0⟩ ∈ K ∧ c ⟨i.1, l.succ⟩ ∈ K :=
          fun i => (Finset.mem_filter.mp i.2).2
        choose fl hfl using hex_l
        let S0 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, 0⟩)
        let S1 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, (fl i).succ⟩)
        have hdisj01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          rcases Finset.mem_image.mp hx0 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨j, _, hEq⟩
          have hc := c.injective hEq.symm
          have hij : i.1 = j.1 := congrArg Sigma.fst hc
          have h0s : (0 : Fin (seq[i.1] + 1)).val = ((fl j).succ : Fin (seq[j.1] + 1)).val := by
            have h2 := (Sigma.ext_iff.mp hc).2
            rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
            dsimp only at hij h2
            subst hij
            exact congrArg Fin.val (eq_of_heq h2)
          simp at h0s
        have hsubK : S0 ∪ S1 ⊆ K := Finset.union_subset
          (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).1)
          (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).2)
        have hc0 : S0.card = (IK_in K).card := by
          dsimp only [S0]
          rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, 0⟩) _
                (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
              Finset.card_univ, Fintype.card_coe]
        have hc1 : S1.card = (IK_in K).card := by
          dsimp only [S1]
          rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, (fl i).succ⟩) _
                (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
              Finset.card_univ, Fintype.card_coe]
        have hle := Finset.card_le_card hsubK
        rw [Finset.card_union_of_disjoint hdisj01, hc0, hc1] at hle; omega
      calc I_K.card ≤ (S_K.biUnion IK_in).card := Finset.card_le_card hcov
        _ ≤ ∑ K ∈ S_K, (IK_in K).card := Finset.card_biUnion_le
        _ ≤ ∑ K ∈ S_K, K.card / 2 := Finset.sum_le_sum (fun K hK => by have := hperK K hK; omega)
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i : Fin seq.length => ∃ l : Fin (seq[i] + 1), c ⟨i, l⟩ ∈ U) I)
    change I_K.card + I_U.card = I.card at hsplit
    omega
  rcases hArr R hRle with hred | hblue
  · -- Red copy `c : (starForestL a).Copy R`!
    obtain ⟨c⟩ := hred
    left
    let I := Finset.univ.filter (fun i : Fin a.length =>
      ∃ l : Fin a[i], (∃ K ∈ Ks_R, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ c ⟨i, 0⟩ ∈ X_R ∨ c ⟨i, l.succ⟩ ∈ X_R)
    have hI := hcount_abs a ha R c Ks_R hKsR_sub X_R
    refine starForestL_drop_of_absorbed ha _ hr₁ c I hI (fun i hi l => ?_)
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
    rcases hadj with hRH | ⟨_, hK⟩ | ⟨_, hX⟩
    · exact hRH
    · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inl hK⟩)
    · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inr hX⟩)
  · -- Blue copy `c : (starForestL b).Copy (G \ R)`!
    obtain ⟨c⟩ := hblue
    right
    let I := Finset.univ.filter (fun i : Fin b.length =>
      ∃ l : Fin b[i], (∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ c ⟨i, 0⟩ ∈ X_B ∨ c ⟨i, l.succ⟩ ∈ X_B)
    have hI := hcount_abs b hb (G \ R) c Ks_B Finset.sdiff_subset X_B
    refine starForestL_drop_of_absorbed hb _ hr₂ c I hI (fun i hi l => ?_)
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
    rcases hadj with ⟨hG, hnotR⟩
    have hnot_RH : ¬ R_H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun h => hnotR (Or.inl h)
    have hnot_KsR : ¬ ∃ K ∈ Ks_R, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun h => hnotR (Or.inr (Or.inl ⟨hG, h⟩))
    have hnot_KsB : ¬ ∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inl h⟩)
    have hnot_XR : ¬ (c ⟨i, 0⟩ ∈ X_R ∨ c ⟨i, l.succ⟩ ∈ X_R) := fun h => hnotR (Or.inr (Or.inr ⟨hG, h⟩))
    have hnot_XB : ¬ (c ⟨i, 0⟩ ∈ X_B ∨ c ⟨i, l.succ⟩ ∈ X_B) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inr h⟩)
    have hx_notX : c ⟨i, 0⟩ ∉ X := fun hx => by
      by_cases hxr : c ⟨i, 0⟩ ∈ X_R
      · exact hnot_XR (Or.inl hxr)
      · exact hnot_XB (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxr⟩))
    have hy_notX : c ⟨i, l.succ⟩ ∉ X := fun hy => by
      by_cases hyr : c ⟨i, l.succ⟩ ∈ X_R
      · exact hnot_XR (Or.inr hyr)
      · exact hnot_XB (Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyr⟩))
    have hGrem : G_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)) →
          ∀ (H : SimpleGraph (Fin N)), H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) → (delIntEdgesList H L).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        intro L; induction L with
        | nil => intro _ H hH; exact hH
        | cons K L' ihL =>
          intro hnot H hH
          refine ihL (fun K' hK' => hnot K' (List.mem_cons_of_mem _ hK')) (delIntEdges H K) ?_
          rw [delIntEdges_adj]; exact ⟨hH, hnot K (List.mem_cons_self ..)⟩
      refine haux Ks (fun K hK hboth => ?_) G hG
      by_cases hKR : K ∈ Ks_R
      · exact hnot_KsR ⟨K, hKR, hboth⟩
      · exact hnot_KsB ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hK, hKR⟩, hboth⟩
    exact ⟨⟨hGrem, hx_notX, hy_notX⟩, hnot_RH⟩

/-- **4-Line `w₁ / w₂` Greedy-Partition Shift Theorem**:
Given `G → dkFam n m d k`, pairwise disjoint `Ks` (`Ks.Nodup`, every `K ∈ Ks` odd of weight `w(K) = K.card / 2`),
total weight `w_tot = (Ks.map (fun K => K.card / 2)).sum`, and `X : Finset (Fin N)` (`r = X.card`):
If EITHER:
- `∀ K ∈ Ks, K.card / 2 ≤ r + 1` (the `w₁ ≤ r + 1` case), OR
- `∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ w_tot + r + 1 ∧ ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ r + 1` (the `w₂ ≤ r + 1` case),
then **`ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) (dkFam n m (d + w_tot + r) k)`**! -/
theorem shift_dkFam_w1_w2 {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (X : Finset (Fin N))
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (dkFam n m (d + (Ks.map (fun K => K.card / 2)).sum + X.card) k) := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set r := X.card
  have hsum_finset : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by
    rw [List.sum_toFinset _ hnd]
  intro p hp
  rcases mem_dkFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x', c, hx', hc, hp1, hp2⟩
  set y' := d + w_tot + r - x'
  set x₀ := min x' d
  set y₀ := d - x₀
  set r₁ := x' - x₀
  set r₂ := y' - y₀
  have hr12 : r₁ + r₂ = w_tot + r := by dsimp only [x₀, y₀, r₁, r₂, y']; omega
  have hx0_le : x₀ ≤ x' := min_le_left _ _
  have hy0_le : y₀ ≤ y' := by dsimp only [x₀, y₀, y']; omega
  set a := dropSeqIter (n.drop x₀) c
  set b := dropSeqIter (m.drop y₀) (k - c)
  have hp1_eq : p.1 = a.drop r₁ := by
    dsimp only [a]
    rw [hp1, ← dropSeqIter_drop_comm hn.2.2, ← dropSeqIter_drop_comm hn.2.2 (x := x₀), List.drop_drop]
    congr 2; omega
  have hp2_eq : p.2 = b.drop r₂ := by
    dsimp only [b]
    rw [hp2, ← dropSeqIter_drop_comm hm.2.2, ← dropSeqIter_drop_comm hm.2.2 (x := y₀), List.drop_drop]
    congr 2; omega
  have hr₁_lt : r₁ < a.length := by
    by_contra hge; push Not at hge
    have : p.1 = [] := by rw [hp1_eq, List.drop_eq_nil_iff]; omega
    exact hne1 this
  have hr₂_lt : r₂ < b.length := by
    by_contra hge; push Not at hge
    have : p.2 = [] := by rw [hp2_eq, List.drop_eq_nil_iff]; omega
    exact hne2 this
  have ha_ne : a ≠ [] := List.length_pos_iff.mp (by omega)
  have hb_ne : b ≠ [] := List.length_pos_iff.mp (by omega)
  have hq_mem : (a, b) ∈ dkFam n m d k :=
    mem_dkFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x₀, c, min_le_right _ _, hc, rfl, rfl⟩
  have hqa := (isValidFam_dkFam hn hm d k (a, b) hq_mem).1
  have hqb := (isValidFam_dkFam hn hm d k (a, b) hq_mem).2
  -- Find `Ks_R ⊆ Ks.toFinset` with `∑ K ∈ Ks_R, K.card / 2 ≤ r₁` and `r₁ ≤ (∑ K ∈ Ks_R, K.card / 2) + r`!
  have hex_KsR : ∃ Ks_R : Finset (Finset (Fin N)), Ks_R ⊆ Ks.toFinset ∧
      ∑ K ∈ Ks_R, K.card / 2 ≤ r₁ ∧ r₁ ≤ (∑ K ∈ Ks_R, K.card / 2) + r := by
    rcases hshift with hw1 | ⟨K₁, hK₁, h2w1, hw2⟩
    · exact greedy_pack_finset (fun K => K.card / 2) Ks.toFinset (r + 1) r r₁
        (fun K hK => hw1 K (List.mem_toFinset.mp hK)) le_rfl (by rw [hsum_finset]; omega)
    · have hK₁_mem : K₁ ∈ Ks.toFinset := List.mem_toFinset.mpr hK₁
      have hrest_sum : K₁.card / 2 + ∑ K ∈ Ks.toFinset.erase K₁, K.card / 2 = w_tot := by
        rw [Finset.add_sum_erase _ (fun K : Finset (Fin N) => K.card / 2) hK₁_mem, hsum_finset]
      by_cases hr1_ge : K₁.card / 2 ≤ r₁
      · -- Put `K₁` into `Ks_R` and greedily pack `Ks.toFinset.erase K₁` up to `r₁ - K₁.card / 2`!
        obtain ⟨S₁, hS₁_sub, hle, hge⟩ := greedy_pack_finset (fun K => K.card / 2) (Ks.toFinset.erase K₁)
          (r + 1) r (r₁ - K₁.card / 2) (fun K hK => hw2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))
            (Finset.ne_of_mem_erase hK)) le_rfl (by omega)
        have hnot : K₁ ∉ S₁ := fun h => (Finset.notMem_erase K₁ Ks.toFinset) (hS₁_sub h)
        refine ⟨insert K₁ S₁, Finset.insert_subset hK₁_mem (Finset.Subset.trans hS₁_sub (Finset.erase_subset _ _)), ?_, ?_⟩
        · rw [Finset.sum_insert hnot]; omega
        · rw [Finset.sum_insert hnot]; omega
      · -- `r₁ < K₁.card / 2`, so `r₂ ≥ K₁.card / 2`! Put `K₁` into `Ks_B` and greedily pack `Ks.toFinset.erase K₁` into `Ks_B` up to `r₂ - K₁.card / 2`!
        have hr2_ge : K₁.card / 2 ≤ r₂ := by omega
        obtain ⟨S₂, hS₂_sub, hle, hge⟩ := greedy_pack_finset (fun K => K.card / 2) (Ks.toFinset.erase K₁)
          (r + 1) r (r₂ - K₁.card / 2) (fun K hK => hw2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))
            (Finset.ne_of_mem_erase hK)) le_rfl (by omega)
        have hnot : K₁ ∉ S₂ := fun h => (Finset.notMem_erase K₁ Ks.toFinset) (hS₂_sub h)
        set Ks_B := insert K₁ S₂
        have hKsB_sub : Ks_B ⊆ Ks.toFinset := Finset.insert_subset hK₁_mem (Finset.Subset.trans hS₂_sub (Finset.erase_subset _ _))
        have hsum_B : ∑ K ∈ Ks_B, K.card / 2 = K₁.card / 2 + ∑ K ∈ S₂, K.card / 2 := Finset.sum_insert hnot
        have hsum_R : ∑ K ∈ Ks.toFinset \ Ks_B, K.card / 2 + ∑ K ∈ Ks_B, K.card / 2 = w_tot := by
          rw [Finset.sum_sdiff hKsB_sub, hsum_finset]
        exact ⟨Ks.toFinset \ Ks_B, Finset.sdiff_subset, by omega, by omega⟩
  obtain ⟨Ks_R, hKsR_sub, hR_le, hR_ge⟩ := hex_KsR
  have hsum_split : ∑ K ∈ Ks_R, K.card / 2 + ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 = w_tot := by
    rw [add_comm, Finset.sum_sdiff hKsR_sub, hsum_finset]
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := X) (n := r₁ - ∑ K ∈ Ks_R, K.card / 2) (by omega)
  have hXB_card : (X \ X_R).card = r₂ - ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 := by
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]; omega
  have hr1_eq : (∑ K ∈ Ks_R, K.card / 2) + X_R.card = r₁ := by rw [hXR_card]; omega
  have hr2_eq : (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card = r₂ := by rw [hXB_card]; omega
  have hres := arrows_of_comp_bipartition hqa hqb (hG (a, b) hq_mem) Ks hdisj X Ks_R hKsR_sub X_R hXR_sub
    (by rw [hr1_eq]; exact hr₁_lt) (by rw [hr2_eq]; exact hr₂_lt)
  rw [hr1_eq, hr2_eq, ← hp1_eq, ← hp2_eq] at hres
  exact hres

/-! ### Part 3B: `exactRemSeq` Master Internal-Edge Absorption & Concrete Colorings -/

lemma countGe_append (a b : List ℕ) (k : ℕ) : countGe (a ++ b) k = countGe a k + countGe b k := by
  simp [countGe, List.filter_append, List.length_append]

lemma countGe_replicate (m v k : ℕ) : countGe (List.replicate m v) k = if k ≤ v then m else 0 := by
  unfold countGe
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : k ≤ v <;> simp [List.replicate_succ, List.filter_cons, h, ih]

lemma seqOfCounts_succ (M : ℕ) (f : ℕ → ℕ) :
    seqOfCounts (M + 1) f = List.replicate (f (M + 1) - f (M + 2)) (M + 1) ++ seqOfCounts M f := by
  simp [seqOfCounts, List.range_succ, List.reverse_append]

lemma mem_seqOfCounts_bounds (M : ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ seqOfCounts M f) :
    1 ≤ x ∧ x ≤ M := by
  induction M with
  | zero => simp [seqOfCounts] at hx
  | succ M ih =>
    rw [seqOfCounts_succ, List.mem_append] at hx
    rcases hx with h1 | h2
    · rw [List.mem_replicate] at h1; omega
    · have := ih h2; omega

lemma seqOfCounts_pairwise_ge (M : ℕ) (f : ℕ → ℕ) :
    (seqOfCounts M f).Pairwise (· ≥ ·) := by
  induction M with
  | zero => simp [seqOfCounts]
  | succ M ih =>
    rw [seqOfCounts_succ, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_replicate]; exact Or.inr (le_refl _)
    · intro a ha b hb
      rw [List.mem_replicate] at ha
      have := mem_seqOfCounts_bounds M f hb
      omega

lemma countGe_seqOfCounts_aux (M : ℕ) (f : ℕ → ℕ)
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x) :
    (∀ x, M < x → countGe (seqOfCounts M f) x = 0) ∧
    (∀ x, 1 ≤ x → x ≤ M → countGe (seqOfCounts M f) x = f x - f (M + 1)) := by
  induction M with
  | zero =>
    refine ⟨fun x _ => by simp [seqOfCounts, countGe], fun x h1 h2 => by omega⟩
  | succ M ih =>
    rcases ih with ⟨hgt, hle⟩
    constructor
    · intro x hx
      rw [seqOfCounts_succ, countGe_append, countGe_replicate, if_neg (by omega), hgt x (by omega)]
    · intro x hx1 hxle
      rw [seqOfCounts_succ, countGe_append, countGe_replicate, if_pos hxle]
      change (f (M + 1) - f (M + 2)) + countGe (seqOfCounts M f) x = f x - f (M + 2)
      by_cases hEq : x = M + 1
      · subst hEq; rw [hgt (M + 1) (by omega)]; omega
      · have hxM : x ≤ M := by omega
        rw [hle x hx1 hxM]
        have hf1 : f (M + 2) ≤ f (M + 1) := hanti (M + 1) (M + 2) (by omega) (by omega)
        have hf2 : f (M + 1) ≤ f x := hanti x (M + 1) hx1 (by omega)
        omega

lemma countGe_seqOfCounts {M : ℕ} {f : ℕ → ℕ}
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hzero : ∀ x, M < x → f x = 0) :
    ∀ x, 1 ≤ x → countGe (seqOfCounts M f) x = f x := by
  intro x hx1
  rcases countGe_seqOfCounts_aux M f hanti with ⟨hgt, hle⟩
  by_cases hxM : x ≤ M
  · rw [hle x hx1 hxM, hzero (M + 1) (by omega), Nat.sub_zero]
  · rw [hgt x (by omega), hzero x (by omega)]

lemma isValidSeq_seqOfCounts {M : ℕ} {f : ℕ → ℕ}
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hzero : ∀ x, M < x → f x = 0) (hpos : 1 ≤ f 1) :
    IsValidSeq (seqOfCounts M f) := by
  have hcnt1 : countGe (seqOfCounts M f) 1 = f 1 := countGe_seqOfCounts hanti hzero 1 le_rfl
  have hne : seqOfCounts M f ≠ [] := by
    intro h; rw [h] at hcnt1; simp [countGe] at hcnt1; omega
  exact ⟨hne, fun x hx => (mem_seqOfCounts_bounds M f hx).1, seqOfCounts_pairwise_ge M f⟩

lemma remCountAt_antitone (a : List ℕ) (v c t h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    remCountAt a v c t h y ≤ remCountAt a v c t h x := by
  unfold remCountAt
  exact Finset.sup_mono (Finset.Icc_subset_Icc hxy le_rfl)

lemma remCountAt_gt_head (a : List ℕ) (v c t h : ℕ) {x : ℕ} (hx : a.headD 0 < x) :
    remCountAt a v c t h x = 0 := by
  unfold remCountAt
  have hemp : Finset.Icc x (a.headD 0) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.sup_empty]; rfl

lemma isValidSeq_exactRemSeq (a : List ℕ) (v c t h : ℕ)
    (hpos : 1 ≤ remCountAt a v c t h 1) :
    IsValidSeq (exactRemSeq a v c t h) :=
  isValidSeq_seqOfCounts (fun _ _ _ hxy => remCountAt_antitone a v c t h hxy)
    (fun _ hx => remCountAt_gt_head a v c t h hx) hpos

lemma countGe_exactRemSeq (a : List ℕ) (v c t h : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    countGe (exactRemSeq a v c t h) x = remCountAt a v c t h x :=
  countGe_seqOfCounts (fun _ _ _ hxy => remCountAt_antitone a v c t h hxy)
    (fun _ hx' => remCountAt_gt_head a v c t h hx') x hx

lemma list_eq_of_perm_sorted {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq (by simp)
    | cons b t₂ =>
      rcases List.pairwise_cons.mp h1 with ⟨ha, ht₁⟩
      rcases List.pairwise_cons.mp h2 with ⟨hb, ht₂⟩
      have hab : a = b := by
        have ha_mem : a ∈ b :: t₂ := hp.subset (List.mem_cons_self ..)
        have hb_mem : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb'
          · rfl
          · exact le_antisymm (ha b hb') (hb a ha')
      subst hab
      exact congrArg (a :: ·) (ih hp.cons_inv ht₁ ht₂)

lemma sublist_take_sum_le {L s : List ℕ} (hL : L.Pairwise (· ≤ ·)) (hsub : s.Sublist L) :
    ((L.take s.length).map (· + 1)).sum ≤ (s.map (· + 1)).sum := by
  induction L generalizing s with
  | nil =>
    cases hsub; simp
  | cons x L' ih =>
    rcases List.pairwise_cons.mp hL with ⟨hx, hL'⟩
    cases hsub with
    | cons _ h =>
      cases s with
      | nil => simp
      | cons b t =>
        simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
        have hxb : x ≤ b := hx b (h.subset (List.mem_cons_self ..))
        have ht_sub : t.Sublist L' := List.Sublist.trans (List.sublist_cons_self b t) h
        have hih := ih hL' ht_sub
        omega
    | cons_cons _ h =>
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      have hih := ih hL' h
      omega

lemma sort_sublist_of_subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (A.sort (· ≤ ·)).Sublist (B.sort (· ≤ ·)) := by
  have haux : ∀ (l₁ l₂ : List (Fin n)), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂ := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _ _; exact List.nil_sublist _
    | cons a t₁ ih₁ =>
      intro l₂ h1 h2 hsub
      induction l₂ with
      | nil => exact absurd (hsub a (List.mem_cons_self ..)) (by simp)
      | cons b t₂ ih₂ =>
        rcases List.pairwise_cons.mp h1 with ⟨ha, ht₁⟩
        rcases List.pairwise_cons.mp h2 with ⟨hb, ht₂⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso
          rcases List.mem_cons.mp (hsub a (List.mem_cons_self ..)) with hEq | ha2
          · exact ne_of_lt hlt hEq
          · exact not_lt.mpr (le_of_lt (hb a ha2)) hlt
        · refine List.Sublist.cons_cons a (ih₁ t₂ ht₁ ht₂ (fun x hx => ?_))
          rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem _ hx)) with rfl | hx2
          · exact absurd (ha x hx) (lt_irrefl _)
          · exact hx2
        · refine List.Sublist.cons b (ih₂ ht₂ (fun x hx => ?_))
          rcases List.mem_cons.mp (hsub x hx) with rfl | hx2
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd hgt (lt_irrefl _)
            · exact absurd (lt_trans hgt (ha x hx')) (lt_irrefl _)
          · exact hx2
  refine haux _ _
    (List.Pairwise.imp₂ (fun {_ _} hle hne => lt_of_le_of_ne hle hne) (A.pairwise_sort (· ≤ ·)) (A.sort_nodup (· ≤ ·)))
    (List.Pairwise.imp₂ (fun {_ _} hle hne => lt_of_le_of_ne hle hne) (B.pairwise_sort (· ≤ ·)) (B.sort_nodup (· ≤ ·))) ?_
  intro x hx; exact (Finset.mem_sort (· ≤ ·)).mpr (hAB ((Finset.mem_sort (· ≤ ·)).mp hx))

lemma sort_filter_univ_map_eq_filter {a : List ℕ} (P : ℕ → Bool) :
    ((Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).sort (· ≤ ·)).map (fun i => a[i]) =
      a.filter P := by
  have hfilt : (Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).sort (· ≤ ·) =
      (List.finRange a.length).filter (fun i => P a[i]) := by
    have h1 := List.Pairwise.imp₂ (fun {_ _} hle hne => lt_of_le_of_ne hle hne)
      ((Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).pairwise_sort (· ≤ ·))
      ((Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).sort_nodup (· ≤ ·))
    have h2 : ((List.finRange a.length).filter (fun i => P a[i])).Pairwise (· < ·) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange]; exact Fin.mk_lt_mk.mpr hij
    have hp : ((Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).sort (· ≤ ·)).Perm
        ((List.finRange a.length).filter (fun i => P a[i])) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_finRange _).filter _)).mpr ?_
      intro x; simp [Finset.mem_sort]
    have hval : ∀ (l₁ l₂ : List (Fin a.length)), l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ hp _ _; exact hp.nil_eq
      | cons x t₁ ih =>
        intro l₂ hp h1 h2
        cases l₂ with
        | nil => exact absurd hp.symm.nil_eq (by simp)
        | cons y t₂ =>
          rcases List.pairwise_cons.mp h1 with ⟨hx, ht₁⟩
          rcases List.pairwise_cons.mp h2 with ⟨hy, ht₂⟩
          have hxy : x = y := by
            rcases List.mem_cons.mp (hp.subset (List.mem_cons_self ..)) with rfl | hx2
            · rfl
            · rcases List.mem_cons.mp (hp.symm.subset (List.mem_cons_self ..)) with rfl | hy1
              · rfl
              · exact absurd (lt_trans (hy x hx2) (hx y hy1)) (lt_irrefl _)
          subst hxy; exact congrArg (x :: ·) (ih t₂ hp.cons_inv ht₁ ht₂)
    exact hval _ _ hp h1 h2
  rw [hfilt]
  have hfm : ∀ l : List (Fin a.length), (l.filter (fun i => P a[i])).map (fun i => a[i]) = (l.map (fun i => a[i])).filter P := by
    intro l; induction l with
    | nil => rfl
    | cons x t ih =>
      simp only [List.filter_cons, List.map_cons]
      cases h : P a[x]
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.map_cons]; exact congrArg (a[x] :: ·) ih
  have hmap : (List.finRange a.length).map (fun i => a[i]) = a := by
    apply List.ext_getElem <;> simp
  rw [hfm, hmap]

set_option maxHeartbeats 800000 in
/-- **Core Single-Color Internal-Edge Absorption Lemma**:
If `R_H ≤ G_rem`, `R_K ≤ G \ G_rem`, `R := R_H ⊔ R_K` contains `starForestL a`, and `R_K` satisfies
vertex support `V_R`, boundary budget `b_R`, star-count cap `c_R`, and hitting-set cap `(t_R, h_R)`,
then whenever `1 ≤ remCountAt a (V_R.card + b_R) c_R t_R h_R 1`, `R_H` contains
`starForestL (exactRemSeq a (V_R.card + b_R) c_R t_R h_R)`! -/
theorem surviving_starForestL_of_internal {N : ℕ} {G G_rem R_H R_K : SimpleGraph (Fin N)}
    (hRH_le : R_H ≤ G_rem) (hRK_le : R_K ≤ G \ G_rem)
    {a : List ℕ} (ha : IsValidSeq a)
    (hcopy : (starForestL a).IsContained (R_H ⊔ R_K))
    (V_R : Finset (Fin N)) (b_R c_R t_R h_R : ℕ) (H_R : Finset (Fin N))
    (hVR : ∀ x y, R_K.Adj x y → x ∈ V_R ∧ y ∈ V_R)
    (hbR : ∑ v ∈ V_R, G_rem.degree v ≤ b_R)
    (hcR : ∀ (c : (starForestL a).Copy (R_H ⊔ R_K)),
      (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ c_R)
    (hHR_card : H_R.card ≤ h_R)
    (hHR_deg : ∀ v ∈ V_R \ H_R, R_K.degree v + G_rem.degree v ≤ t_R)
    (hpos : 1 ≤ remCountAt a (V_R.card + b_R) c_R t_R h_R 1) :
    (starForestL (exactRemSeq a (V_R.card + b_R) c_R t_R h_R)).IsContained R_H := by
  obtain ⟨c⟩ := hcopy
  let I_abs : Finset (Fin a.length) :=
    Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let I_surv : Finset (Fin a.length) := Finset.univ \ I_abs
  let L_surv : List (Fin a.length) := I_surv.sort (· ≤ ·)
  let a_surv : List ℕ := L_surv.map (fun i => a[i])
  have hIabs_le : I_abs.card ≤ c_R := hcR c
  -- Step 1: Show `∀ x ≥ 1, remCountAt a (V_R.card + b_R) c_R t_R h_R x ≤ countGe a_surv x`!
  have hcnt_le : ∀ x, 1 ≤ x → remCountAt a (V_R.card + b_R) c_R t_R h_R x ≤ countGe a_surv x := by
    intro x hx1
    unfold remCountAt
    refine Finset.sup_le (fun z hz => ?_)
    have hxz : x ≤ z := (Finset.mem_Icc.mp hz).1
    let J := I_abs.filter (fun i => z ≤ a[i])
    let J_surv := I_surv.filter (fun i => z ≤ a[i])
    have hsplit_z : countGe a z = J_surv.card + J.card := by
      rw [countGe_eq_card_fin]
      have hun : Finset.univ.filter (fun i : Fin a.length => z ≤ a[i]) = J_surv ∪ J := by
        ext i; simp only [J_surv, J, I_surv, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint J_surv J := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [hun, Finset.card_union_of_disjoint hdisj]
    have hJsurv_le : J_surv.card ≤ countGe a_surv x := by
      have h1 : J_surv.card = (L_surv.filter (fun i => decide (z ≤ a[i]))).length := by
        have hperm : (L_surv.filter (fun i => decide (z ≤ a[i]))).Perm (J_surv.sort (· ≤ ·)) := by
          refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr ?_
          intro i; simp [L_surv, J_surv, Finset.mem_sort]
        rw [← Finset.length_sort (s := J_surv) (r := (· ≤ ·)), ← hperm.length_eq]
      have h2 : countGe a_surv z = (L_surv.filter (fun i => decide (z ≤ a[i]))).length := by
        simp only [countGe, a_surv, List.filter_map, Function.comp_def, List.length_map]
      have h3 : countGe a_surv z ≤ countGe a_surv x := by
        have hmono : ∀ l : List ℕ, countGe l z ≤ countGe l x := fun l => by
          simp only [countGe]
          exact List.Sublist.length_le (by
            induction l with
            | nil => simp
            | cons u t ih =>
              simp only [List.filter_cons]
              by_cases huz : z ≤ u
              · have hux : x ≤ u := le_trans hxz huz
                simp only [decide_eq_true_eq.mpr huz, decide_eq_true_eq.mpr hux]
                exact List.Sublist.cons_cons u ih
              · simp only [decide_eq_false huz]
                by_cases hux : x ≤ u
                · simp only [decide_eq_true_eq.mpr hux]; exact List.Sublist.cons u ih
                · simp only [decide_eq_false hux]; exact ih)
        exact hmono a_surv
      omega
    -- Step 2: Bound `J.card ≤ greedyAbsorbCount (eligList a z t_R h_R) (V_R.card + b_R) c_R`!
    have hVbud : ∑ i ∈ J, (a[i] + 1) ≤ V_R.card + b_R := by
      have hcen_in : ∀ i ∈ J, c ⟨i, 0⟩ ∈ V_R := fun i hi => by
        obtain ⟨l, hl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        exact (hVR _ _ hl).1
      let S_all : Finset (Fin N) := J.biUnion (fun i => (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩))
      have hS_card : S_all.card = ∑ i ∈ J, (a[i] + 1) := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.card_image_of_injective (f := fun l : Fin (a[i] + 1) => c ⟨i, l⟩) _ (fun l₁ l₂ h => by
            have := c.injective h; exact eq_of_heq (Sigma.ext_iff.mp this).2), Finset.card_univ, Fintype.card_fin]
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v h1 h2
          rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
          exact hne (congrArg Sigma.fst (c.injective hEq.symm))
      have hsplit_V : (S_all ∩ V_R).card + (S_all \ V_R).card = S_all.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_inter S_all V_R
      have hin_le : (S_all ∩ V_R).card ≤ V_R.card := Finset.card_le_card Finset.inter_subset_right
      have hout_sub : S_all \ V_R ⊆ J.biUnion (fun i => G_rem.neighborFinset (c ⟨i, 0⟩)) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvnot⟩
        rcases Finset.mem_biUnion.mp hvS with ⟨i, hiJ, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l, _, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨i, hiJ, (mem_neighborFinset _ _ _).mpr ?_⟩
        by_cases hl0 : l = 0
        · subst hl0; exact absurd (hcen_in i hiJ) hvnot
        · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl0
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')
          rcases hadj with hRH | hRK
          · exact hRH_le hRH
          · exact absurd (hVR _ _ hRK).2 hvnot
      have hout_le : (S_all \ V_R).card ≤ b_R := by
        calc (S_all \ V_R).card ≤ (J.biUnion (fun i => G_rem.neighborFinset (c ⟨i, 0⟩))).card := Finset.card_le_card hout_sub
          _ ≤ ∑ i ∈ J, (G_rem.neighborFinset (c ⟨i, 0⟩)).card := Finset.card_biUnion_le
          _ = ∑ i ∈ J, G_rem.degree (c ⟨i, 0⟩) := Finset.sum_congr rfl (fun i _ => G_rem.card_neighborFinset_eq_degree _)
          _ = ∑ v ∈ J.image (fun i => c ⟨i, 0⟩), G_rem.degree v := by
            rw [Finset.sum_image (f := fun v => G_rem.degree v) (g := fun i : Fin a.length => c ⟨i, 0⟩)
              (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
          _ ≤ ∑ v ∈ V_R, G_rem.degree v := Finset.sum_le_sum_of_subset (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨i, hiJ, rfl⟩; exact hcen_in i hiJ)
          _ ≤ b_R := hbR
      omega
    let J_lo := J.filter (fun i => a[i] ≤ t_R)
    let J_hi := J.filter (fun i => t_R < a[i])
    have hJhi_le : J_hi.card ≤ h_R := by
      have hinHR : ∀ i ∈ J_hi, c ⟨i, 0⟩ ∈ H_R := fun i hi => by
        have hiJ := (Finset.mem_filter.mp hi).1
        have hgt : t_R < a[i] := (Finset.mem_filter.mp hi).2
        have hcen : c ⟨i, 0⟩ ∈ V_R := by
          obtain ⟨l, hl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hiJ).1).2
          exact (hVR _ _ hl).1
        by_contra hnotH
        have hdeg_le := hHR_deg (c ⟨i, 0⟩) (Finset.mem_sdiff.mpr ⟨hcen, hnotH⟩)
        let leaves := (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩)
        have hlf_card : leaves.card = a[i] := by
          dsimp only [leaves]
          rw [Finset.card_image_of_injective (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) _ (fun l₁ l₂ h => by
            have hc := c.injective h
            exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp hc).2)),
              Finset.card_univ, Fintype.card_fin]
        have hlf_sub : leaves ⊆ R_K.neighborFinset (c ⟨i, 0⟩) ∪ G_rem.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          rcases hadj with hRH | hRK
          · exact Finset.mem_union_right _ ((mem_neighborFinset _ _ _).mpr (hRH_le hRH))
          · exact Finset.mem_union_left _ ((mem_neighborFinset _ _ _).mpr hRK)
        have hle := le_trans (Finset.card_le_card hlf_sub) (Finset.card_union_le _ _)
        rw [hlf_card, R_K.card_neighborFinset_eq_degree, G_rem.card_neighborFinset_eq_degree] at hle
        omega
      calc J_hi.card = (J_hi.image (fun i => c ⟨i, 0⟩)).card := by
            rw [Finset.card_image_of_injective (f := fun i : Fin a.length => c ⟨i, 0⟩) _
              (fun i₁ i₂ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ H_R.card := Finset.card_le_card (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact hinHR i hi)
        _ ≤ h_R := hHR_card
    let L_lo := (a.filter (fun s => decide (z ≤ s ∧ s ≤ t_R))).reverse
    let L_hi_all := (a.filter (fun s => decide (z ≤ s ∧ t_R < s))).reverse
    have hLlo_sort : L_lo.Pairwise (· ≤ ·) := by
      rw [List.pairwise_reverse]; exact (ha.2.2.filter _).imp (fun h => h)
    have hLhi_sort : L_hi_all.Pairwise (· ≤ ·) := by
      rw [List.pairwise_reverse]; exact (ha.2.2.filter _).imp (fun h => h)
    have hmerge_pw : ∀ l : List ℕ, (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := fun l => by
      have hp := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
        (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total x y) l
      exact hp.imp (fun h => of_decide_eq_true h)
    have hlows_eq : (a.filter (fun s => decide (z ≤ s ∧ s ≤ t_R))).mergeSort (· ≤ ·) = L_lo :=
      list_eq_of_perm_sorted ((List.mergeSort_perm _ _).trans (List.reverse_perm _).symm)
        (hmerge_pw _) hLlo_sort
    have hhighs_eq : (a.filter (fun s => decide (z ≤ s ∧ t_R < s))).mergeSort (· ≤ ·) = L_hi_all :=
      list_eq_of_perm_sorted ((List.mergeSort_perm _ _).trans (List.reverse_perm _).symm)
        (hmerge_pw _) hLhi_sort
    have happ_sort : (L_lo ++ L_hi_all.take h_R).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨hLlo_sort, hLhi_sort.take, fun u hu v hv => ?_⟩
      have hu' := List.mem_filter.mp (List.mem_reverse.mp hu)
      have hv' := List.mem_filter.mp (List.mem_reverse.mp (List.mem_of_mem_take hv))
      simp only [decide_eq_true_eq] at hu' hv'; omega
    have helig_eq : eligList a z t_R h_R = L_lo ++ L_hi_all.take h_R := by
      unfold eligList; dsimp only; rw [hlows_eq, hhighs_eq]
      exact list_eq_of_perm_sorted (List.mergeSort_perm _ _) (hmerge_pw _) happ_sort
    let sub_lo := ((J_lo.sort (· ≤ ·)).map (fun i => a[i])).reverse
    let sub_hi := ((J_hi.sort (· ≤ ·)).map (fun i => a[i])).reverse
    have hsub_lo : sub_lo.Sublist L_lo := by
      have hS := sort_sublist_of_subset (show J_lo ⊆ Finset.univ.filter (fun i : Fin a.length => decide (z ≤ a[i] ∧ a[i] ≤ t_R) = true) from
        fun i hi => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [decide_eq_true_eq]
          exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩)
      have hm := hS.map (fun i : Fin a.length => a[i])
      rw [sort_filter_univ_map_eq_filter (P := fun s => decide (z ≤ s ∧ s ≤ t_R))] at hm
      exact hm.reverse
    have hsub_hi : sub_hi.Sublist L_hi_all := by
      have hS := sort_sublist_of_subset (show J_hi ⊆ Finset.univ.filter (fun i : Fin a.length => decide (z ≤ a[i] ∧ t_R < a[i]) = true) from
        fun i hi => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [decide_eq_true_eq]
          exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩)
      have hm := hS.map (fun i : Fin a.length => a[i])
      rw [sort_filter_univ_map_eq_filter (P := fun s => decide (z ≤ s ∧ t_R < s))] at hm
      exact hm.reverse
    have hlen_lo : sub_lo.length = J_lo.card := by simp [sub_lo, Finset.length_sort]
    have hlen_hi : sub_hi.length = J_hi.card := by simp [sub_hi, Finset.length_sort]
    have hJ_card_eq : J_lo.card + J_hi.card = J.card := by
      have hun : J_lo ∪ J_hi = J := by
        ext i; simp only [J_lo, J_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          by_cases h : a[i] ≤ t_R
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, Nat.lt_of_not_ge h⟩
      have hd : Disjoint J_lo J_hi := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.card_union_of_disjoint hd, hun]
    have hsum_lo : (sub_lo.map (· + 1)).sum = ∑ i ∈ J_lo, (a[i] + 1) := by
      simp only [sub_lo, List.map_reverse, List.sum_reverse, List.map_map]
      have htf : (J_lo.sort (· ≤ ·)).toFinset = J_lo := by ext i; simp
      have hls := List.sum_toFinset (fun i : Fin a.length => a[i] + 1) (J_lo.sort_nodup (· ≤ ·))
      rw [htf] at hls; exact hls.symm
    have hsum_hi : (sub_hi.map (· + 1)).sum = ∑ i ∈ J_hi, (a[i] + 1) := by
      simp only [sub_hi, List.map_reverse, List.sum_reverse, List.map_map]
      have htf : (J_hi.sort (· ≤ ·)).toFinset = J_hi := by ext i; simp
      have hls := List.sum_toFinset (fun i : Fin a.length => a[i] + 1) (J_hi.sort_nodup (· ≤ ·))
      rw [htf] at hls; exact hls.symm
    have hsum_J_eq : ∑ i ∈ J_lo, (a[i] + 1) + ∑ i ∈ J_hi, (a[i] + 1) = ∑ i ∈ J, (a[i] + 1) := by
      have hun : J_lo ∪ J_hi = J := by
        ext i; simp only [J_lo, J_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          by_cases h : a[i] ≤ t_R
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, Nat.lt_of_not_ge h⟩
      have hd : Disjoint J_lo J_hi := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.sum_union hd, hun]
    let sub' := sub_lo ++ (L_hi_all.take h_R).take sub_hi.length
    have htake_eq : (L_hi_all.take h_R).take sub_hi.length = L_hi_all.take sub_hi.length := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hsub'_sub : sub'.Sublist (eligList a z t_R h_R) := by
      rw [helig_eq]
      exact hsub_lo.append (List.take_sublist _ _)
    have hsub'_len : sub'.length = J.card := by
      dsimp only [sub']; rw [List.length_append, htake_eq, List.length_take, Nat.min_eq_left hsub_hi.length_le, hlen_lo, hlen_hi, hJ_card_eq]
    have hsub'_sum : (sub'.map (· + 1)).sum ≤ V_R.card + b_R := by
      dsimp only [sub']; rw [List.map_append, List.sum_append, htake_eq]
      have h1 := sublist_take_sum_le hLhi_sort hsub_hi
      omega
    have hJ_le_c : J.card ≤ c_R := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hIabs_le
    have hgreedy : sub'.length ≤ greedyAbsorbCount (eligList a z t_R h_R) (V_R.card + b_R) c_R :=
      sublist_length_le_greedyAbsorbCount (helig_eq ▸ happ_sort) hsub'_sub
        (hsub'_len.symm ▸ hJ_le_c) hsub'_sum
    rw [hsub'_len] at hgreedy
    omega
  -- Step 3: `a_surv` is valid and `(starForestL a_surv).IsContained R_H`!
  have ha_surv_ne : a_surv ≠ [] := by
    have h1 := hcnt_le 1 le_rfl
    intro h; rw [h] at h1; simp [countGe] at h1; omega
  have ha_surv_valid : IsValidSeq a_surv := by
    refine ⟨ha_surv_ne, ?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact isValidSeq_pos ha i
    · rw [List.pairwise_iff_getElem]
      intro j₁ j₂ hj₁ hj₂ hlt
      have hj₁' : j₁ < L_surv.length := by rwa [List.length_map] at hj₁
      have hj₂' : j₂ < L_surv.length := by rwa [List.length_map] at hj₂
      simp only [a_surv, List.getElem_map]
      have hLsort := I_surv.pairwise_sort (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hLsort
      exact isValidSeq_antitone ha (hLsort j₁ j₂ hj₁' hj₂' hlt)
  have hcopy_surv : (starForestL a_surv).IsContained R_H := by
    have hL_nd : L_surv.Nodup := I_surv.sort_nodup (· ≤ ·)
    have hlen_L : a_surv.length = L_surv.length := List.length_map _
    have hget_asurv : ∀ (j : Fin a_surv.length), a_surv[j] = a[L_surv[j.val]'(by omega)] := fun j =>
      List.getElem_map (f := fun i => a[i]) (i := j.val) (h := j.isLt)
    have hlt_asurv : ∀ (j : Fin a_surv.length) (l : Fin (a_surv[j] + 1)), l.val < a[L_surv[j.val]'(by omega)] + 1 :=
      fun j l => by rw [← hget_asurv j]; exact l.isLt
    let emb : (starForestL a_surv).Copy R_H :=
      { toHom :=
          { toFun := fun ⟨j, l⟩ => c ⟨L_surv[j.val]'(by omega), ⟨l.val, hlt_asurv j l⟩⟩
            map_rel' := by
              intro u v huv
              unfold starForestL at huv; rw [starForest_adj] at huv
              rcases u with ⟨ju, lu⟩; rcases v with ⟨jv, lv⟩
              rcases huv with ⟨hne, hjeq, h0⟩
              dsimp only at hjeq h0; subst hjeq
              dsimp only
              have hmemS : L_surv[ju.val]'(by omega) ∈ I_surv := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
              have hnotAbs : L_surv[ju.val]'(by omega) ∉ I_abs := (Finset.mem_sdiff.mp hmemS).2
              have hnoRK : ∀ l : Fin a[L_surv[ju.val]'(by omega)],
                  ¬ R_K.Adj (c ⟨L_surv[ju.val]'(by omega), 0⟩) (c ⟨L_surv[ju.val]'(by omega), l.succ⟩) := by
                intro l hl; exact hnotAbs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
              rcases h0 with hl0 | hl0
              · have hlv_pos : 0 < lv.val := by
                  by_contra h0'; push Not at h0'; apply hne; congr 1; exact Fin.ext (by omega)
                have hlv_lt : lv.val - 1 < a[L_surv[ju.val]'(by omega)] := by
                  have := hlt_asurv ju lv; omega
                let lf : Fin a[L_surv[ju.val]'(by omega)] := ⟨lv.val - 1, hlv_lt⟩
                have hl0_eq : (⟨lu.val, hlt_asurv ju lu⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = 0 := Fin.ext hl0
                have hlv_eq : (⟨lv.val, hlt_asurv ju lv⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = lf.succ :=
                  Fin.ext (by simp only [Fin.val_succ, lf]; omega)
                rw [hl0_eq, hlv_eq]
                have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) (L_surv[ju.val]'(by omega)) lf)
                rcases hadj with hRH | hRK
                · exact hRH
                · exact absurd hRK (hnoRK lf)
              · have hlu_pos : 0 < lu.val := by
                  by_contra h0'; push Not at h0'; apply hne; congr 1; exact Fin.ext (by omega)
                have hlu_lt : lu.val - 1 < a[L_surv[ju.val]'(by omega)] := by
                  have := hlt_asurv ju lu; omega
                let lf : Fin a[L_surv[ju.val]'(by omega)] := ⟨lu.val - 1, hlu_lt⟩
                have hl0_eq : (⟨lv.val, hlt_asurv ju lv⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = 0 := Fin.ext hl0
                have hlu_eq : (⟨lu.val, hlt_asurv ju lu⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = lf.succ :=
                  Fin.ext (by simp only [Fin.val_succ, lf]; omega)
                rw [hl0_eq, hlu_eq]
                have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) (L_surv[ju.val]'(by omega)) lf)
                rcases hadj with hRH | hRK
                · exact hRH.symm
                · exact absurd hRK (hnoRK lf) }
        injective' := by
          intro ⟨ju, lu⟩ ⟨jv, lv⟩ h
          have hc := c.injective h
          have hL_eq : L_surv[ju.val]'(by omega) = L_surv[jv.val]'(by omega) := congrArg Sigma.fst hc
          have hjeq : ju = jv := Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hL_eq)
          subst hjeq
          have h2 := (Sigma.ext_iff.mp hc).2
          dsimp only at h2
          have hleq := congrArg Fin.val (eq_of_heq h2)
          dsimp only at hleq
          exact congrArg (Sigma.mk ju) (Fin.ext hleq) }
    exact ⟨emb⟩
  -- Step 4: Apply `starForestL_isContained_of_countGe_le`!
  refine starForestL_isContained_of_countGe_le (isValidSeq_exactRemSeq a _ _ _ _ hpos) ha_surv_valid
    (fun x hx1 => by rw [countGe_exactRemSeq a _ _ _ _ hx1]; exact hcnt_le x hx1) hcopy_surv

/-- **Master Internal-Edge Coloring Arrowing Theorem**:
Given ANY 2-coloring `(R_K, B_K := (G \ G_rem) \ R_K)` of the deleted edges `G \ G_rem`,
with Red parameters `(V_R, b_R, c_R, t_R, h_R, H_R)` and Blue parameters `(V_B, b_B, c_B, t_B, h_B, H_B)`:
if both `exactRemSeq` results are nonempty (`1 ≤ remCountAt ... 1`), then
`Arrows G_rem (starForestL (exactRemSeq a ...)) (starForestL (exactRemSeq b ...))`! -/
theorem arrows_of_internal_coloring {N : ℕ} {G G_rem R_K : SimpleGraph (Fin N)}
    (hGrem_le : G_rem ≤ G) (hRK_le : R_K ≤ G \ G_rem)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (V_R : Finset (Fin N)) (b_R c_R t_R h_R : ℕ) (H_R : Finset (Fin N))
    (hVR : ∀ x y, R_K.Adj x y → x ∈ V_R ∧ y ∈ V_R)
    (hbR : ∑ v ∈ V_R, G_rem.degree v ≤ b_R)
    (hcR : ∀ (F : SimpleGraph (Fin N)) (c : (starForestL a).Copy F),
      (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ c_R)
    (hHR_card : H_R.card ≤ h_R)
    (hHR_deg : ∀ v ∈ V_R \ H_R, R_K.degree v + G_rem.degree v ≤ t_R)
    (hposA : 1 ≤ remCountAt a (V_R.card + b_R) c_R t_R h_R 1)
    (V_B : Finset (Fin N)) (b_B c_B t_B h_B : ℕ) (H_B : Finset (Fin N))
    (hVB : ∀ x y, ((G \ G_rem) \ R_K).Adj x y → x ∈ V_B ∧ y ∈ V_B)
    (hbB : ∑ v ∈ V_B, G_rem.degree v ≤ b_B)
    (hcB : ∀ (F : SimpleGraph (Fin N)) (c : (starForestL b).Copy F),
      (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], ((G \ G_rem) \ R_K).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ c_B)
    (hHB_card : H_B.card ≤ h_B)
    (hHB_deg : ∀ v ∈ V_B \ H_B, ((G \ G_rem) \ R_K).degree v + G_rem.degree v ≤ t_B)
    (hposB : 1 ≤ remCountAt b (V_B.card + b_B) c_B t_B h_B 1) :
    Arrows G_rem
      (starForestL (exactRemSeq a (V_R.card + b_R) c_R t_R h_R))
      (starForestL (exactRemSeq b (V_B.card + b_B) c_B t_B h_B)) := by
  intro R_H hRH_le
  set B_K := (G \ G_rem) \ R_K
  have hBK_le : B_K ≤ G \ G_rem := sdiff_le
  have hRle : R_H ⊔ R_K ≤ G := sup_le (le_trans hRH_le hGrem_le) (le_trans hRK_le sdiff_le)
  have hB_eq : G \ (R_H ⊔ R_K) = (G_rem \ R_H) ⊔ B_K := by
    ext x y
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, B_K]
    constructor
    · rintro ⟨hG, hnot⟩
      by_cases hrem : G_rem.Adj x y
      · exact Or.inl ⟨hrem, fun h => hnot (Or.inl h)⟩
      · exact Or.inr ⟨⟨hG, hrem⟩, fun h => hnot (Or.inr h)⟩
    · rintro (⟨hrem, hnotRH⟩ | ⟨⟨hG, hnotrem⟩, hnotRK⟩)
      · refine ⟨hGrem_le hrem, fun h => h.elim hnotRH (fun hRK => (hRK_le hRK).2 hrem)⟩
      · refine ⟨hG, fun h => h.elim (fun hRH => hnotrem (hRH_le hRH)) hnotRK⟩
  rcases hArr (R_H ⊔ R_K) hRle with hred | hblue
  · left
    exact surviving_starForestL_of_internal hRH_le hRK_le ha hred V_R b_R c_R t_R h_R H_R
      hVR hbR (fun c => hcR _ c) hHR_card hHR_deg hposA
  · right
    rw [hB_eq] at hblue
    exact surviving_starForestL_of_internal sdiff_le hBK_le hb hblue V_B b_B c_B t_B h_B H_B
      hVB hbB (fun c => by convert hcB _ c) hHB_card (fun v hv => by convert hHB_deg v hv) hposB

/-! ### Part 3C: Concrete Instantiations of `arrows_of_internal_coloring` -/

/-- Helper: Any `R_K` supported on `V_R` with `R_K.Adj x y → ∃ K ∈ S_K, x ∈ K ∧ y ∈ K`
(with `S_K` pairwise disjoint) absorbs at most `∑ K ∈ S_K, K.card / 2` vertex-disjoint stars! -/
lemma star_absorb_le_half_sum {N : ℕ} {S_K : Finset (Finset (Fin N))}
    {R_K F : SimpleGraph (Fin N)} {seq : List ℕ} (c : (starForestL seq).Copy F)
    (hRK_in : ∀ x y, R_K.Adj x y → ∃ K ∈ S_K, x ∈ K ∧ y ∈ K) :
    (Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤
      ∑ K ∈ S_K, K.card / 2 := by
  let I := Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let IK_in : Finset (Fin N) → Finset (Fin seq.length) := fun K =>
    I.filter (fun i => ∃ l : Fin seq[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  have hcov : I ⊆ S_K.biUnion IK_in := fun i hi => by
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨K, hK, hc0, hcl⟩ := hRK_in _ _ hl
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, l, hc0, hcl⟩⟩
  have hperK : ∀ K ∈ S_K, 2 * (IK_in K).card ≤ K.card := by
    intro K _
    have hex_l : ∀ i : {i // i ∈ IK_in K}, ∃ l : Fin seq[i.1], c ⟨i.1, 0⟩ ∈ K ∧ c ⟨i.1, l.succ⟩ ∈ K :=
      fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex_l
    let S0 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, 0⟩)
    let S1 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, (fl i).succ⟩)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨j, _, hEq⟩
      have hc := c.injective hEq.symm
      have hij : i.1 = j.1 := congrArg Sigma.fst hc
      have h0s : (0 : Fin (seq[i.1] + 1)).val = ((fl j).succ : Fin (seq[j.1] + 1)).val := by
        have h2 := (Sigma.ext_iff.mp hc).2
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        dsimp only at hij h2; subst hij
        exact congrArg Fin.val (eq_of_heq h2)
      simp at h0s
    have hsubK : S0 ∪ S1 ⊆ K := Finset.union_subset
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).1)
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).2)
    have hc0 : S0.card = (IK_in K).card := by
      dsimp only [S0]
      rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, 0⟩) _
            (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
          Finset.card_univ, Fintype.card_coe]
    have hc1 : S1.card = (IK_in K).card := by
      dsimp only [S1]
      rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, (fl i).succ⟩) _
            (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
          Finset.card_univ, Fintype.card_coe]
    have hle := Finset.card_le_card hsubK
    rw [Finset.card_union_of_disjoint hdisj01, hc0, hc1] at hle; omega
  calc I.card ≤ (S_K.biUnion IK_in).card := Finset.card_le_card hcov
    _ ≤ ∑ K ∈ S_K, (IK_in K).card := Finset.card_biUnion_le
    _ ≤ ∑ K ∈ S_K, K.card / 2 := Finset.sum_le_sum (fun K hK => by have := hperK K hK; omega)

/-- Helper: Any `R_K` supported on `V_R` absorbs at most `V_R.card / 2` vertex-disjoint stars! -/
lemma star_absorb_le_half_verts {N : ℕ} {V_R : Finset (Fin N)}
    {R_K F : SimpleGraph (Fin N)} {seq : List ℕ} (c : (starForestL seq).Copy F)
    (hRK_in : ∀ x y, R_K.Adj x y → x ∈ V_R ∧ y ∈ V_R) :
    (Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤
      V_R.card / 2 := by
  have h := star_absorb_le_half_sum (S_K := {V_R}) c (fun x y hxy => ⟨V_R, Finset.mem_singleton_self _, hRK_in x y hxy⟩)
  simpa using h

/-- Helper: Any `R_K` with vertex cover `U` absorbs at most `U.card` vertex-disjoint stars! -/
lemma star_absorb_le_cover {N : ℕ} {U : Finset (Fin N)}
    {R_K F : SimpleGraph (Fin N)} {seq : List ℕ} (c : (starForestL seq).Copy F)
    (hcov : ∀ x y, R_K.Adj x y → x ∈ U ∨ y ∈ U) :
    (Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤
      U.card := by
  let I := Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hex : ∀ i : {i // i ∈ I}, ∃ l : Fin (seq[i.1] + 1), c ⟨i.1, l⟩ ∈ U := fun i => by
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp i.2).2
    rcases hcov _ _ hl with hx | hy
    · exact ⟨0, hx⟩
    · exact ⟨l.succ, hy⟩
  choose fl hfl using hex
  let g : {i // i ∈ I} → Fin N := fun i => c ⟨i.1, fl i⟩
  have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
  calc I.card = Fintype.card {i // i ∈ I} := (Fintype.card_coe _).symm
    _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)

/-- Helper: For `Ks` pairwise disjoint `LovaszComp G D α β`, `G_rem := delIntEdgesList G Ks`,
the degree of `v ∈ K ∈ Ks` in `G_rem` is `D - degIn G K v`, and for any `S_K ⊆ Ks.toFinset`,
`∑ v ∈ S_K.biUnion id, G_rem.degree v = ∑ K ∈ S_K, bdryDef G D K`! -/
lemma sum_Grem_deg_biUnion {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (S_K : Finset (Finset (Fin N))) (hSK : S_K ⊆ Ks.toFinset) :
    (S_K.biUnion id).card = ∑ K ∈ S_K, K.card ∧
    ∑ v ∈ S_K.biUnion id, (delIntEdgesList G Ks).degree v = ∑ K ∈ S_K, bdryDef G D K := by
  set G_rem := delIntEdgesList G Ks
  have hpd_SK : Set.Pairwise (S_K : Set (Finset (Fin N))) (Function.onFun Disjoint id) := by
    intro K₁ hK₁ K₂ hK₂ hne
    have h1 := List.mem_toFinset.mp (hSK hK₁)
    have h2 := List.mem_toFinset.mp (hSK hK₂)
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K₁ ∈ L → K₂ ∈ L → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ h _; simp at h
      | cons A L' ihL =>
        intro hpd ha hb
        rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hbeq | hb'
        · exact absurd hbeq hne.symm
        · exact hA K₂ hb'
        · rw [hbeq]; exact (hA K₁ ha').symm
        · exact ihL hL' ha' hb'
    exact haux Ks hdisj h1 h2
  have hdeg_eq : ∀ K ∈ Ks, ∀ v ∈ K, G_rem.degree v = D - degIn G K v := by
    intro K hK v hv
    have hsp := delIntEdges_degree_inside G K v hv
    rw [(hcomp K hK).hdeg_G v hv] at hsp
    have hnb : G_rem.neighborFinset v = (delIntEdges G K).neighborFinset v := by
      ext w; simp only [mem_neighborFinset, delIntEdges_adj]
      constructor
      · intro hw
        refine ⟨delIntEdgesList_le G Ks hw, fun ⟨_, hwK⟩ => ?_⟩
        have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
          intro L hKL; induction L with
          | nil => simp at hKL
          | cons K' L' ihL =>
            intro H; rcases List.mem_cons.mp hKL with rfl | hmem
            · intro h1; exact ((delIntEdges_adj H K v w).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, hwK⟩
            · exact ihL hmem (delIntEdges H K')
        exact haux Ks hK G hw
      · rintro ⟨hGvw, hnotK⟩
        have hnot_other : ∀ K' ∈ Ks, K' ≠ K → v ∉ K' := by
          intro K' hK' hne hvK'
          have haux_d : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K ∈ L → K' ∈ L → Disjoint K K' := by
            intro L; induction L with
            | nil => intro _ h _; simp at h
            | cons A L' ihL =>
              intro hpd h1 h2
              rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
              rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
              · exact absurd h2eq hne
              · exact hA K' h2'
              · rw [h2eq]; exact (hA K h1').symm
              · exact ihL hL' h1' h2'
          exact Finset.disjoint_left.mp (haux_d Ks hdisj hK hK') hv hvK'
        have haux : ∀ L : List (Finset (Fin N)), (∀ K' ∈ L, K' ≠ K → v ∉ K') →
            ∀ (H : SimpleGraph (Fin N)), H.Adj v w → (delIntEdgesList H L).Adj v w := by
          intro L; induction L with
          | nil => intro _ H hH; exact hH
          | cons K' L' ihL =>
            intro hnot H hH
            refine ihL (fun K'' hK'' => hnot K'' (List.mem_cons_of_mem _ hK'')) (delIntEdges H K') ?_
            rw [delIntEdges_adj]
            by_cases hEq : K' = K
            · subst hEq; exact ⟨hH, hnotK⟩
            · exact ⟨hH, fun h => hnot K' (List.mem_cons_self ..) hEq h.1⟩
        exact haux Ks hnot_other G hGvw
    rw [← G_rem.card_neighborFinset_eq_degree, hnb, (delIntEdges G K).card_neighborFinset_eq_degree]; omega
  refine ⟨Finset.card_biUnion hpd_SK, ?_⟩
  rw [Finset.sum_biUnion hpd_SK]
  refine Finset.sum_congr rfl (fun K hK => ?_)
  unfold bdryDef
  exact Finset.sum_congr rfl (fun v hv => hdeg_eq K (List.mem_toFinset.mp (hSK hK)) v hv)

/-- Helper: Every edge of `G \ delIntEdgesList G Ks` lies inside some `K ∈ Ks`! -/
lemma adj_sdiff_delIntEdgesList {N : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {x y : Fin N}
    (h : (G \ delIntEdgesList G Ks).Adj x y) :
    G.Adj x y ∧ ∃ K ∈ Ks, x ∈ K ∧ y ∈ K := by
  refine ⟨h.1, ?_⟩
  by_contra hnot; push Not at hnot
  apply h.2
  have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (x ∈ K ∧ y ∈ K)) →
      ∀ (H : SimpleGraph (Fin N)), H.Adj x y → (delIntEdgesList H L).Adj x y := by
    intro L; induction L with
    | nil => intro _ H hH; exact hH
    | cons K L' ihL =>
      intro hn H hH
      refine ihL (fun K' hK' => hn K' (List.mem_cons_of_mem _ hK')) (delIntEdges H K) ?_
      rw [delIntEdges_adj]; exact ⟨hH, hn K (List.mem_cons_self ..)⟩
  exact haux Ks (fun K hK ⟨hx, hy⟩ => hnot K hK hx hy) G h.1

/-- **1. Component-Split Exact Arrowing (Subsumes All-Red at `Ks_R = Ks.toFinset` and All-Blue at `Ks_R = ∅`!)**:
For ANY subset `Ks_R ⊆ Ks.toFinset` (`Ks_B := Ks.toFinset \ Ks_R`), letting
`vR := ∑ K ∈ Ks_R, (K.card + bdryDef G D K)`, `wR := ∑ K ∈ Ks_R, K.card / 2`,
`vB := ∑ K ∈ Ks_B, (K.card + bdryDef G D K)`, `wB := ∑ K ∈ Ks_B, K.card / 2`:
if both `exactRemSeq` are nonempty, then
`Arrows (delIntEdgesList G Ks) (starForestL (exactRemSeq a vR wR D 0)) (starForestL (exactRemSeq b vB wB D 0))`! -/
theorem arrows_comp_split_exact {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset)
    (hposA : 1 ≤ remCountAt a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0 1)
    (hposB : 1 ≤ remCountAt b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
      (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0 1) :
    Arrows (delIntEdgesList G Ks)
      (starForestL (exactRemSeq a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0))
      (starForestL (exactRemSeq b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
        (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0)) := by
  set G_rem := delIntEdgesList G Ks
  set Ks_B := Ks.toFinset \ Ks_R
  set V_R := Ks_R.biUnion id
  set V_B := Ks_B.biUnion id
  have hVR_sum := sum_Grem_deg_biUnion hdisj hcomp Ks_R hKsR
  have hVB_sum := sum_Grem_deg_biUnion hdisj hcomp Ks_B Finset.sdiff_subset
  have hvR_eq : V_R.card + ∑ K ∈ Ks_R, bdryDef G D K = ∑ K ∈ Ks_R, (K.card + bdryDef G D K) := by
    rw [hVR_sum.1, Finset.sum_add_distrib]
  have hvB_eq : V_B.card + ∑ K ∈ Ks_B, bdryDef G D K = ∑ K ∈ Ks_B, (K.card + bdryDef G D K) := by
    rw [hVB_sum.1, Finset.sum_add_distrib]
  let R_K : SimpleGraph (Fin N) :=
    { Adj := fun x y => (G \ G_rem).Adj x y ∧ ∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => (G \ G_rem).loopless.irrefl x h1⟩ }
  have hRK_le : R_K ≤ G \ G_rem := fun _ _ h => h.1
  have hBK_in : ∀ x y, ((G \ G_rem) \ R_K).Adj x y → ∃ K ∈ Ks_B, x ∈ K ∧ y ∈ K := by
    intro x y ⟨hsd, hnotR⟩
    obtain ⟨_, K, hK, hx, hy⟩ := adj_sdiff_delIntEdgesList hsd
    have hKnot : K ∉ Ks_R := fun hKR => hnotR ⟨hsd, K, hKR, hx, hy⟩
    exact ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hK, hKnot⟩, hx, hy⟩
  have hdeg_le_D : ∀ (S : SimpleGraph (Fin N)), S ≤ G \ G_rem → ∀ K ∈ Ks, ∀ v ∈ K, S.degree v + G_rem.degree v ≤ D := by
    intro S hS K hK v hv
    have hdisj_nb : Disjoint (S.neighborFinset v) (G_rem.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rw [mem_neighborFinset] at h1 h2; exact (hS h1).2 h2
    have hsub : S.neighborFinset v ∪ G_rem.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [Finset.mem_union] at hw; rw [mem_neighborFinset]
      rcases hw with h1 | h2
      · exact (hS ((mem_neighborFinset _ _ _).mp h1)).1
      · exact delIntEdgesList_le G Ks ((mem_neighborFinset _ _ _).mp h2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_nb, S.card_neighborFinset_eq_degree,
        G_rem.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, (hcomp K hK).hdeg_G v hv] at hle
    exact hle
  have hres := arrows_of_internal_coloring (delIntEdgesList_le G Ks) hRK_le ha hb hArr
    V_R (∑ K ∈ Ks_R, bdryDef G D K) (∑ K ∈ Ks_R, K.card / 2) D 0 ∅
    (fun _ _ ⟨_, K, hK, hx, hy⟩ => ⟨Finset.mem_biUnion.mpr ⟨K, hK, hx⟩, Finset.mem_biUnion.mpr ⟨K, hK, hy⟩⟩)
    (le_of_eq hVR_sum.2) (fun _ c => star_absorb_le_half_sum c (fun _ _ h => h.2))
    (by simp) (fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨K, hK, hvK⟩
      exact hdeg_le_D R_K hRK_le K (List.mem_toFinset.mp (hKsR hK)) v hvK)
    (by rw [hvR_eq]; exact hposA)
    V_B (∑ K ∈ Ks_B, bdryDef G D K) (∑ K ∈ Ks_B, K.card / 2) D 0 ∅
    (fun _ _ h => by obtain ⟨K, hK, hx, hy⟩ := hBK_in _ _ h; exact ⟨Finset.mem_biUnion.mpr ⟨K, hK, hx⟩, Finset.mem_biUnion.mpr ⟨K, hK, hy⟩⟩)
    (le_of_eq hVB_sum.2) (fun _ c => by convert star_absorb_le_half_sum c hBK_in)
    (by simp) (fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨K, hK, hvK⟩
      convert hdeg_le_D ((G \ G_rem) \ R_K) sdiff_le K (List.mem_toFinset.mp (Finset.sdiff_subset hK)) v hvK)
    (by rw [hvB_eq]; exact hposB)
  rw [hvR_eq, hvB_eq] at hres
  exact hres

/-- **2. Dom-Red Exact Arrowing** (Dom-Blue follows by swapping `a, b` via `arrows_symm`!):
Color `R_dom` (internal edges of `Ks` incident to `Q_tot` of size `≤ γ_tot`) Red and `(G \ G_rem) \ R_dom` Blue:
gives `Arrows G_rem (starForestL (exactRemSeq a v_tot γ_tot D 0)) (starForestL (exactRemSeq b v_tot w_tot (D - 1) 0))`! -/
theorem arrows_dom_red_exact {N : ℕ} {G : SimpleGraph (Fin N)} {D : ℕ} (hD : 3 ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (hposA : 1 ≤ remCountAt a ((Ks.map (fun K => K.card + bdryDef G D K)).sum) ((Ks.map (domNumOn G)).sum) D 0 1)
    (hposB : 1 ≤ remCountAt b ((Ks.map (fun K => K.card + bdryDef G D K)).sum) ((Ks.map (fun K => K.card / 2)).sum) (D - 1) 0 1) :
    Arrows (delIntEdgesList G Ks)
      (starForestL (exactRemSeq a ((Ks.map (fun K => K.card + bdryDef G D K)).sum) ((Ks.map (domNumOn G)).sum) D 0))
      (starForestL (exactRemSeq b ((Ks.map (fun K => K.card + bdryDef G D K)).sum) ((Ks.map (fun K => K.card / 2)).sum) (D - 1) 0)) := by
  set G_rem := delIntEdgesList G Ks
  set V_tot := Ks.toFinset.biUnion id
  have hVsum := sum_Grem_deg_biUnion hdisj hcomp Ks.toFinset Subset.rfl
  have hv_eq : V_tot.card + ∑ K ∈ Ks.toFinset, bdryDef G D K = (Ks.map (fun K => K.card + bdryDef G D K)).sum := by
    rw [hVsum.1, ← Finset.sum_add_distrib, List.sum_toFinset _ hnd]
  have hw_eq : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => K.card / 2)).sum := List.sum_toFinset _ hnd
  have hexQ : ∀ K : {K // K ∈ Ks}, ∃ Q : Finset (Fin N), IsDomSet G K.1 Q ∧ Q.card = domNumOn G K.1 := fun K =>
    exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hexQ
  let Q_tot : Finset (Fin N) := Ks.toFinset.attach.biUnion (fun K => fQ ⟨K.1, List.mem_toFinset.mp K.2⟩)
  have hQ_card : Q_tot.card ≤ (Ks.map (domNumOn G)).sum := by
    calc Q_tot.card ≤ ∑ K ∈ Ks.toFinset.attach, (fQ ⟨K.1, List.mem_toFinset.mp K.2⟩).card := Finset.card_biUnion_le
      _ = ∑ K ∈ Ks.toFinset.attach, domNumOn G K.1 := Finset.sum_congr rfl (fun K _ => hfQ_card _)
      _ = ∑ K ∈ Ks.toFinset, domNumOn G K := Finset.sum_attach _ _
      _ = (Ks.map (domNumOn G)).sum := List.sum_toFinset _ hnd
  let R_dom : SimpleGraph (Fin N) :=
    { Adj := fun x y => (G \ G_rem).Adj x y ∧ (x ∈ Q_tot ∨ y ∈ Q_tot)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => (G \ G_rem).loopless.irrefl x h1⟩ }
  have hRdom_le : R_dom ≤ G \ G_rem := fun _ _ h => h.1
  have hRdom_pos : ∀ K ∈ Ks, ∀ v ∈ K, 1 ≤ R_dom.degree v := by
    intro K hK v hv
    have hQsub : fQ ⟨K, hK⟩ ⊆ Q_tot := fun x hx =>
      Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, hx⟩
    have hex_u : ∃ u ∈ K, G.Adj v u ∧ (v ∈ Q_tot ∨ u ∈ Q_tot) := by
      by_cases hvQ : v ∈ fQ ⟨K, hK⟩
      · have hdef : D - degIn G K v ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
        have hpos : 0 < degIn G K v := by have := (hcomp K hK).hb_le; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, Or.inl (hQsub hvQ)⟩
      · rcases (hfQ_dom ⟨K, hK⟩).2 v hv with h1 | ⟨u, huQ, hadj⟩
        · exact absurd h1 hvQ
        · exact ⟨u, (hfQ_dom ⟨K, hK⟩).1 huQ, hadj.symm, Or.inr (hQsub huQ)⟩
    obtain ⟨u, huK, hadj, hQ⟩ := hex_u
    have hnot_rem : ¬ G_rem.Adj v u := by
      have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v u := by
        intro L hKL; induction L with
        | nil => simp at hKL
        | cons K' L' ihL =>
          intro H; rcases List.mem_cons.mp hKL with rfl | hmem
          · intro h1; exact ((delIntEdges_adj H K v u).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, huK⟩
          · exact ihL hmem (delIntEdges H K')
      exact haux Ks hK G
    rw [← R_dom.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr ⟨⟨hadj, hnot_rem⟩, hQ⟩⟩
  have hres := arrows_of_internal_coloring (delIntEdgesList_le G Ks) hRdom_le ha hb hArr
    V_tot (∑ K ∈ Ks.toFinset, bdryDef G D K) (Ks.map (domNumOn G)).sum D 0 ∅
    (fun _ _ ⟨hsd, _⟩ => by
      obtain ⟨_, K, hK, hx, hy⟩ := adj_sdiff_delIntEdgesList hsd
      exact ⟨Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, hx⟩, Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, hy⟩⟩)
    (le_of_eq hVsum.2) (fun _ c => le_trans (star_absorb_le_cover c (fun _ _ h => h.2)) hQ_card)
    (by simp) (fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨K, hK, hvK⟩
      have hdisj_nb : Disjoint (R_dom.neighborFinset v) (G_rem.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2; rw [mem_neighborFinset] at h1 h2; exact h1.1.2 h2
      have hsub : R_dom.neighborFinset v ∪ G_rem.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
        rw [Finset.mem_union] at hw; rw [mem_neighborFinset]
        rcases hw with h1 | h2
        · exact ((mem_neighborFinset _ _ _).mp h1).1.1
        · exact delIntEdgesList_le G Ks ((mem_neighborFinset _ _ _).mp h2)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_nb, R_dom.card_neighborFinset_eq_degree,
          G_rem.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
          (hcomp K (List.mem_toFinset.mp hK)).hdeg_G v hvK] at hle
      convert hle)
    (by rw [hv_eq]; exact hposA)
    V_tot (∑ K ∈ Ks.toFinset, bdryDef G D K) (Ks.map (fun K => K.card / 2)).sum (D - 1) 0 ∅
    (fun _ _ ⟨hsd, _⟩ => by
      obtain ⟨_, K, hK, hx, hy⟩ := adj_sdiff_delIntEdgesList hsd
      exact ⟨Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, hx⟩, Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, hy⟩⟩)
    (le_of_eq hVsum.2) (fun _ c => by
      rw [← hw_eq]
      convert star_absorb_le_half_sum (R_K := (G \ G_rem) \ R_dom) c (fun _ _ ⟨hsd, _⟩ => by
        obtain ⟨_, K, hK, hx, hy⟩ := adj_sdiff_delIntEdgesList hsd; exact ⟨K, List.mem_toFinset.mpr hK, hx, hy⟩))
    (by simp) (fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨K, hK, hvK⟩
      set B_K := (G \ G_rem) \ R_dom
      have hdisj1 : Disjoint (B_K.neighborFinset v) (G_rem.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2; rw [mem_neighborFinset] at h1 h2; exact h1.1.2 h2
      have hdisj2 : Disjoint (B_K.neighborFinset v ∪ G_rem.neighborFinset v) (R_dom.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rw [Finset.mem_union] at h1; rw [mem_neighborFinset] at h2
        rcases h1 with hB | hG
        · rw [mem_neighborFinset] at hB; exact hB.2 h2
        · rw [mem_neighborFinset] at hG; exact h2.1.2 hG
      have hsub : (B_K.neighborFinset v ∪ G_rem.neighborFinset v) ∪ R_dom.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
        rw [Finset.mem_union, Finset.mem_union] at hw; rw [mem_neighborFinset]
        rcases hw with (hB | hG) | hR
        · exact ((mem_neighborFinset _ _ _).mp hB).1.1
        · exact delIntEdgesList_le G Ks ((mem_neighborFinset _ _ _).mp hG)
        · exact ((mem_neighborFinset _ _ _).mp hR).1.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          B_K.card_neighborFinset_eq_degree, G_rem.card_neighborFinset_eq_degree,
          R_dom.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
          (hcomp K (List.mem_toFinset.mp hK)).hdeg_G v hvK] at hle
      have hpos1 := hRdom_pos K (List.mem_toFinset.mp hK) v hvK
      convert (show B_K.degree v + G_rem.degree v ≤ D - 1 by omega))
    (by rw [hv_eq]; exact hposB)
  rw [hv_eq] at hres
  exact hres

/-- Helper: Picking `U ⊆ V` of size `j ≤ V.card` putting vertices with `f v ≥ 1` first
guarantees `∑ v ∈ V \ U, f v ≤ (∑ v ∈ V, f v) - j`! -/
lemma exists_subset_bdry_first {N : ℕ} (V : Finset (Fin N)) (f : Fin N → ℕ)
    {j : ℕ} (hj : j ≤ V.card) :
    ∃ U ⊆ V, U.card = j ∧ ∑ v ∈ V \ U, f v ≤ (∑ v ∈ V, f v) - j := by
  let B := V.filter (fun v => 1 ≤ f v)
  have hBle : B.card ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
  by_cases hjB : j ≤ B.card
  · obtain ⟨U, hUB, hUcard⟩ := Finset.exists_subset_card_eq hjB
    have hUV : U ⊆ V := Subset.trans hUB (Finset.filter_subset _ _)
    have hUsum : j ≤ ∑ v ∈ U, f v := by
      calc j = U.card := hUcard.symm
        _ = ∑ _v ∈ U, 1 := by simp
        _ ≤ ∑ v ∈ U, f v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp (hUB hv)).2)
    have hsp := Finset.sum_sdiff hUV (f := f)
    exact ⟨U, hUV, hUcard, by omega⟩
  · have hle : j - B.card ≤ (V \ B).card := by
      have hcard_sd : (V \ B).card = V.card - B.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      omega
    obtain ⟨U₂, hU₂, hU₂_card⟩ := Finset.exists_subset_card_eq hle
    let U := B ∪ U₂
    have hdisj : Disjoint B U₂ := Disjoint.mono_right hU₂ Finset.disjoint_sdiff
    have hUV : U ⊆ V := Finset.union_subset (Finset.filter_subset _ _) (Subset.trans hU₂ Finset.sdiff_subset)
    have hUcard : U.card = j := by rw [Finset.card_union_of_disjoint hdisj, hU₂_card]; omega
    have hzero : ∑ v ∈ V \ U, f v = 0 := by
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hvV := (Finset.mem_sdiff.mp hv).1
      have hvnotB : v ∉ B := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
      simp only [B, Finset.mem_filter, hvV, true_and, not_le] at hvnotB
      omega
    exact ⟨U, hUV, hUcard, by omega⟩

/-- **3. Vertex-Budget Subset-Peel on a Subfamily `Ks_S ⊆ Ks.toFinset` (with remaining `Ks \ Ks_S` all Red or all Blue!)**:
Subsumes BOTH Global Subset-Peel (`Ks_S = Ks.toFinset`) AND `K₁` Subset-Peel (`Ks_S = {K₁}`)!
Coloring edges incident to `U ⊆ V_S` (`|U| = j`) plus all internal edges of `Ks_R_extra` Red,
and remaining edges inside `V_S \ U` plus `Ks_B_extra` Blue! -/
theorem arrows_subset_peel_exact {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (Ks_S Ks_R_ex : Finset (Finset (Fin N)))
    (hKsS : Ks_S ⊆ Ks.toFinset) (hKsR : Ks_R_ex ⊆ Ks.toFinset \ Ks_S)
    {j : ℕ} (hj : j ≤ ∑ K ∈ Ks_S, K.card)
    (hposA : 1 ≤ remCountAt a
      (∑ K ∈ Ks_S ∪ Ks_R_ex, (K.card + bdryDef G D K))
      (min j (∑ K ∈ Ks_S, K.card / 2) + ∑ K ∈ Ks_R_ex, K.card / 2) D 0 1)
    (hposB : 1 ≤ remCountAt b
      (((∑ K ∈ Ks_S, K.card) - j) + ((∑ K ∈ Ks_S, bdryDef G D K) - j) +
        ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, (K.card + bdryDef G D K))
      (((∑ K ∈ Ks_S, K.card) - j) / 2 + ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, K.card / 2) D 0 1) :
    Arrows (delIntEdgesList G Ks)
      (starForestL (exactRemSeq a
        (∑ K ∈ Ks_S ∪ Ks_R_ex, (K.card + bdryDef G D K))
        (min j (∑ K ∈ Ks_S, K.card / 2) + ∑ K ∈ Ks_R_ex, K.card / 2) D 0))
      (starForestL (exactRemSeq b
        (((∑ K ∈ Ks_S, K.card) - j) + ((∑ K ∈ Ks_S, bdryDef G D K) - j) +
          ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, (K.card + bdryDef G D K))
        (((∑ K ∈ Ks_S, K.card) - j) / 2 + ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, K.card / 2) D 0)) := by
  set G_rem := delIntEdgesList G Ks
  set Ks_B_ex := (Ks.toFinset \ Ks_S) \ Ks_R_ex
  set V_S := Ks_S.biUnion id
  set V_Rex := Ks_R_ex.biUnion id
  set V_Bex := Ks_B_ex.biUnion id
  set let_vR := ∑ K ∈ Ks_S ∪ Ks_R_ex, (K.card + bdryDef G D K)
  set let_cR := min j (∑ K ∈ Ks_S, K.card / 2) + ∑ K ∈ Ks_R_ex, K.card / 2
  set let_vB := ((∑ K ∈ Ks_S, K.card) - j) + ((∑ K ∈ Ks_S, bdryDef G D K) - j) +
    ∑ K ∈ Ks_B_ex, (K.card + bdryDef G D K)
  set let_cB := ((∑ K ∈ Ks_S, K.card) - j) / 2 + ∑ K ∈ Ks_B_ex, K.card / 2
  have hVS := sum_Grem_deg_biUnion hdisj hcomp Ks_S hKsS
  have hVRex := sum_Grem_deg_biUnion hdisj hcomp Ks_R_ex (Subset.trans hKsR Finset.sdiff_subset)
  have hVBex := sum_Grem_deg_biUnion hdisj hcomp Ks_B_ex (Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
  have hdisj_SR : Disjoint Ks_S Ks_R_ex := Disjoint.mono_right hKsR Finset.disjoint_sdiff
  have hdisj_SB : Disjoint Ks_S Ks_B_ex := Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff
  have hdisj_VS_VR : Disjoint V_S V_Rex := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨K₁, hK₁, hv₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨K₂, hK₂, hv₂⟩
    have hne : K₁ ≠ K₂ := fun h => Finset.disjoint_left.mp hdisj_SR hK₁ (h ▸ hK₂)
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K₁ ∈ L → K₂ ∈ L → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ h _; simp at h
      | cons A L' ihL =>
        intro hpd ha hb
        rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hbeq | hb'
        · exact absurd hbeq hne.symm
        · exact hA K₂ hb'
        · rw [hbeq]; exact (hA K₁ ha').symm
        · exact ihL hL' ha' hb'
    exact Finset.disjoint_left.mp (haux Ks hdisj (List.mem_toFinset.mp (hKsS hK₁)) (List.mem_toFinset.mp (Finset.sdiff_subset (hKsR hK₂)))) hv₁ hv₂
  have hdisj_VS_VB : Disjoint V_S V_Bex := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨K₁, hK₁, hv₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨K₂, hK₂, hv₂⟩
    have hne : K₁ ≠ K₂ := fun h => Finset.disjoint_left.mp hdisj_SB hK₁ (h ▸ hK₂)
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K₁ ∈ L → K₂ ∈ L → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ h _; simp at h
      | cons A L' ihL =>
        intro hpd ha hb
        rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hbeq | hb'
        · exact absurd hbeq hne.symm
        · exact hA K₂ hb'
        · rw [hbeq]; exact (hA K₁ ha').symm
        · exact ihL hL' ha' hb'
    exact Finset.disjoint_left.mp (haux Ks hdisj (List.mem_toFinset.mp (hKsS hK₁))
      (List.mem_toFinset.mp (Finset.sdiff_subset (Finset.sdiff_subset hK₂)))) hv₁ hv₂
  obtain ⟨U, hUVS, hUcard, hUbdry⟩ := exists_subset_bdry_first V_S (fun v => G_rem.degree v) (j := j) (by rw [hVS.1]; exact hj)
  rw [hVS.2] at hUbdry
  let R_K : SimpleGraph (Fin N) :=
    { Adj := fun x y => (G \ G_rem).Adj x y ∧
        (((∃ K ∈ Ks_S, x ∈ K ∧ y ∈ K) ∧ (x ∈ U ∨ y ∈ U)) ∨ (∃ K ∈ Ks_R_ex, x ∈ K ∧ y ∈ K))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨⟨K, hK, hx, hy⟩, hu⟩ => Or.inl ⟨⟨K, hK, hy, hx⟩, hu.symm⟩)
        (fun ⟨K, hK, hx, hy⟩ => Or.inr ⟨K, hK, hy, hx⟩)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => (G \ G_rem).loopless.irrefl x h1⟩ }
  have hRK_le : R_K ≤ G \ G_rem := fun _ _ h => h.1
  set V_R := V_S ∪ V_Rex
  set V_B := (V_S \ U) ∪ V_Bex
  have hVR_card : V_R.card = ∑ K ∈ Ks_S ∪ Ks_R_ex, K.card := by
    rw [Finset.card_union_of_disjoint hdisj_VS_VR, hVS.1, hVRex.1, Finset.sum_union hdisj_SR]
  have hVR_deg : ∑ v ∈ V_R, G_rem.degree v = ∑ K ∈ Ks_S ∪ Ks_R_ex, bdryDef G D K := by
    rw [Finset.sum_union hdisj_VS_VR, hVS.2, hVRex.2, Finset.sum_union hdisj_SR]
  have hvR_eq : V_R.card + ∑ K ∈ Ks_S ∪ Ks_R_ex, bdryDef G D K = let_vR := by
    dsimp only [let_vR]; rw [hVR_card, Finset.sum_add_distrib]
  have hdisj_VSU_VB : Disjoint (V_S \ U) V_Bex := Disjoint.mono_left Finset.sdiff_subset hdisj_VS_VB
  have hVB_card : V_B.card = ((∑ K ∈ Ks_S, K.card) - j) + ∑ K ∈ Ks_B_ex, K.card := by
    rw [Finset.card_union_of_disjoint hdisj_VSU_VB, Finset.card_sdiff_of_subset hUVS, hVS.1, hUcard, hVBex.1]
  have hVB_deg : ∑ v ∈ V_B, G_rem.degree v ≤ ((∑ K ∈ Ks_S, bdryDef G D K) - j) + ∑ K ∈ Ks_B_ex, bdryDef G D K := by
    rw [Finset.sum_union hdisj_VSU_VB, hVBex.2]; omega
  have hvB_eq : V_B.card + (((∑ K ∈ Ks_S, bdryDef G D K) - j) + ∑ K ∈ Ks_B_ex, bdryDef G D K) = let_vB := by
    dsimp only [let_vB]; rw [hVB_card, Finset.sum_add_distrib]; omega
  have hBK_struct : ∀ x y, ((G \ G_rem) \ R_K).Adj x y →
      (x ∈ V_S \ U ∧ y ∈ V_S \ U) ∨ (∃ K ∈ Ks_B_ex, x ∈ K ∧ y ∈ K) := by
    intro x y ⟨hsd, hnotR⟩
    obtain ⟨_, K, hK, hx, hy⟩ := adj_sdiff_delIntEdgesList hsd
    by_cases hKS : K ∈ Ks_S
    · left
      have hxnot : x ∉ U := fun h => hnotR ⟨hsd, Or.inl ⟨⟨K, hKS, hx, hy⟩, Or.inl h⟩⟩
      have hynot : y ∉ U := fun h => hnotR ⟨hsd, Or.inl ⟨⟨K, hKS, hx, hy⟩, Or.inr h⟩⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨K, hKS, hx⟩, hxnot⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨K, hKS, hy⟩, hynot⟩⟩
    · right
      have hnotRex : K ∉ Ks_R_ex := fun h => hnotR ⟨hsd, Or.inr ⟨K, h, hx, hy⟩⟩
      exact ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hK, hKS⟩, hnotRex⟩, hx, hy⟩
  have hdeg_le_D : ∀ (S : SimpleGraph (Fin N)), S ≤ G \ G_rem → ∀ K ∈ Ks, ∀ v ∈ K, S.degree v + G_rem.degree v ≤ D := by
    intro S hS K hK v hv
    have hdisj_nb : Disjoint (S.neighborFinset v) (G_rem.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro w h1 h2; rw [mem_neighborFinset] at h1 h2; exact (hS h1).2 h2
    have hsub : S.neighborFinset v ∪ G_rem.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [Finset.mem_union] at hw; rw [mem_neighborFinset]
      rcases hw with h1 | h2
      · exact (hS ((mem_neighborFinset _ _ _).mp h1)).1
      · exact delIntEdgesList_le G Ks ((mem_neighborFinset _ _ _).mp h2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_nb, S.card_neighborFinset_eq_degree,
        G_rem.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, (hcomp K hK).hdeg_G v hv] at hle
    exact hle
  have hcR_bd : ∀ (F : SimpleGraph (Fin N)) (c : (starForestL a).Copy F),
      (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ let_cR := by
    intro F c
    let R_1 : SimpleGraph (Fin N) :=
      { Adj := fun x y => (G \ G_rem).Adj x y ∧ (∃ K ∈ Ks_S, x ∈ K ∧ y ∈ K) ∧ (x ∈ U ∨ y ∈ U)
        symm := ⟨fun _ _ ⟨h1, ⟨K, hK, hx, hy⟩, hu⟩ => ⟨h1.symm, ⟨K, hK, hy, hx⟩, hu.symm⟩⟩
        loopless := ⟨fun x ⟨h1, _⟩ => (G \ G_rem).loopless.irrefl x h1⟩ }
    let R_2 : SimpleGraph (Fin N) :=
      { Adj := fun x y => (G \ G_rem).Adj x y ∧ ∃ K ∈ Ks_R_ex, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x ⟨h1, _⟩ => (G \ G_rem).loopless.irrefl x h1⟩ }
    have hsub : Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) ⊆
        Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) ∪
        Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := fun i hi => by
      obtain ⟨l, hsd, h1 | h2⟩ := (Finset.mem_filter.mp hi).2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hsd, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hsd, h2⟩)
    have h1a := star_absorb_le_cover (R_K := R_1) c (fun _ _ h => h.2.2)
    have h1b := star_absorb_le_half_sum (R_K := R_1) (S_K := Ks_S) c (fun _ _ h => h.2.1)
    have h2 := star_absorb_le_half_sum (R_K := R_2) (S_K := Ks_R_ex) c (fun _ _ h => h.2)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [hUcard] at h1a
    have h1a' : (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ j := by convert h1a
    have h1b' : (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks_S, K.card / 2 := by convert h1b
    have h2' : (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks_R_ex, K.card / 2 := by convert h2
    dsimp only [let_cR]; omega
  have hcB_bd : ∀ (F : SimpleGraph (Fin N)) (c : (starForestL b).Copy F),
      (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], ((G \ G_rem) \ R_K).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ let_cB := by
    intro F c
    let B_1 : SimpleGraph (Fin N) :=
      { Adj := fun x y => ((G \ G_rem) \ R_K).Adj x y ∧ x ∈ V_S \ U ∧ y ∈ V_S \ U
        symm := ⟨fun _ _ ⟨h1, hx, hy⟩ => ⟨h1.symm, hy, hx⟩⟩
        loopless := ⟨fun x ⟨h1, _⟩ => ((G \ G_rem) \ R_K).loopless.irrefl x h1⟩ }
    let B_2 : SimpleGraph (Fin N) :=
      { Adj := fun x y => ((G \ G_rem) \ R_K).Adj x y ∧ ∃ K ∈ Ks_B_ex, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x ⟨h1, _⟩ => ((G \ G_rem) \ R_K).loopless.irrefl x h1⟩ }
    have hsub : Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], ((G \ G_rem) \ R_K).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) ⊆
        Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) ∪
        Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := fun i hi => by
      obtain ⟨l, hB⟩ := (Finset.mem_filter.mp hi).2
      rcases hBK_struct _ _ hB with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hB, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hB, h2⟩)
    have h1 := star_absorb_le_half_verts (R_K := B_1) (V_R := V_S \ U) c (fun _ _ h => h.2)
    have h2 := star_absorb_le_half_sum (R_K := B_2) (S_K := Ks_B_ex) c (fun _ _ h => h.2)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hUVS, hVS.1, hUcard] at h1
    have h1' : (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ((∑ K ∈ Ks_S, K.card) - j) / 2 := by convert h1
    have h2' : (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], B_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks_B_ex, K.card / 2 := by convert h2
    dsimp only [let_cB]; omega
  have hres := arrows_of_internal_coloring (delIntEdgesList_le G Ks) hRK_le ha hb hArr
    V_R (∑ K ∈ Ks_S ∪ Ks_R_ex, bdryDef G D K) let_cR D 0 ∅
    (fun _ _ ⟨_, h⟩ => by
      rcases h with ⟨⟨K, hK, hx, hy⟩, _⟩ | ⟨K, hK, hx, hy⟩
      · exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hx⟩),
               Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hy⟩)⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, hx⟩),
               Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, hy⟩)⟩)
    (le_of_eq hVR_deg) (fun F c => by convert hcR_bd F c) (by simp)
    (fun v hv => by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK, hvK⟩
        convert hdeg_le_D R_K hRK_le K (List.mem_toFinset.mp (hKsS hK)) v hvK
      · rcases Finset.mem_biUnion.mp h2 with ⟨K, hK, hvK⟩
        convert hdeg_le_D R_K hRK_le K (List.mem_toFinset.mp (Finset.sdiff_subset (hKsR hK))) v hvK)
    (by rw [hvR_eq]; exact hposA)
    V_B (((∑ K ∈ Ks_S, bdryDef G D K) - j) + ∑ K ∈ Ks_B_ex, bdryDef G D K) let_cB D 0 ∅
    (fun _ _ h => by
      rcases hBK_struct _ _ h with ⟨hx, hy⟩ | ⟨K, hK, hx, hy⟩
      · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, hx⟩),
               Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, hy⟩)⟩)
    hVB_deg (fun F c => by convert hcB_bd F c) (by simp)
    (fun v hv => by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with h1 | h2
      · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h1).1 with ⟨K, hK, hvK⟩
        convert hdeg_le_D ((G \ G_rem) \ R_K) sdiff_le K (List.mem_toFinset.mp (hKsS hK)) v hvK
      · rcases Finset.mem_biUnion.mp h2 with ⟨K, hK, hvK⟩
        convert hdeg_le_D ((G \ G_rem) \ R_K) sdiff_le K (List.mem_toFinset.mp (Finset.sdiff_subset (Finset.sdiff_subset hK))) v hvK)
    (by rw [hvB_eq]; exact hposB)
  rw [hvR_eq, hvB_eq] at hres
  exact hres

end IteratedLovasz

end Erdos561
