# Gap 2 Case I (`k ≥ 1`) Seam B — Regime 3 Complete Proof Blueprint & Handoff

**Author**: Robert Leshner  
**AI formalization assistance**: Lean 4 proof architecture, verification, and documentation assisted by Antigravity.  
**Workspace**: `/Users/root1/Code/Mathwork/erdos-561`  
**Target**: Close the **sole remaining `sorry`** in `Erdos561/Gap2CaseIKPos.lean` (line 330, **Seam B** of `gap2_caseI_shift_or_caseII`).

---

## 0. Strict Workspace & Conflict Rules

1. **Shell environment**: Always run `source /Users/root1/Code/Mathwork/.tools/env && cd /Users/root1/Code/Mathwork/erdos-561`.
2. **Never run `lake clean` or bare `lake build`** (parallel agents may be active in the same repo on Gap 2 Case II and Gap 3). Iterate with `lake env lean <file>` and finish with targeted `lake build Erdos561.<Mod1> ... Erdos561.Gap2CaseIKPos`.
3. **Do NOT edit** `Gap2CaseIKPosSeamA*`, `Gap2CaseIK0*`, `Gap2CaseII*`, `Gap3*`, or `lakefile.*`. Only create/edit `Erdos561/Gap2CaseIKPosSeamB*.lean` and the import + line 330 of `Erdos561/Gap2CaseIKPos.lean` (preserving `gap2_caseI_shift_or_caseII`'s exact signature).
4. **CRITICAL Import Diamond Constraint**:
   - `Gap2CaseIKPosBase` imports `Gap2SymmGrid`, which defines `Erdos561.lemma43_q_obstruction_symm`.
   - Most `Gap2CaseII*` files transitively import `Gap2CaseIISymm`, which **also** defines `Erdos561.lemma43_q_obstruction_symm`.
   - **Rule**: NEVER import any `Gap2CaseII*` file that transitively imports `Gap2CaseIISymm`. Safe imports: all `Gap2CaseIKPosSeamB*` modules, `Gap2CaseIKPosMain`, `Gap2CaseIKPosSeamA`, `Gap2CaseIK0`, `Gap2Tools2`, `Gap2Peel`, `Gap2CaseIINoTrigArith`, `Gap2CaseIIFitBdryArith`.
5. **Keep files modular** (~400–800 lines each; avoid monolithic 2,000+ line files so `lake env lean` stays fast and avoids `maxHeartbeats` blowups).
6. **File headers**: Credit Robert Leshner as author and describe AI formalization assistance separately.
7. **Zero `sorry`, zero `admit`, zero custom axioms**; confirm `#print axioms Erdos561.gap2_caseI_shift_or_caseII` shows only `propext`, `Classical.choice`, `Quot.sound`.

---

## 1. Current State: 10 Already-Green, `.olean`-Built Seam B Modules

Every module below has **0 `sorry`**, **0 errors**, and a built `.olean` in `.lake/build/lib/lean/Erdos561/`:

| # | Module | Size | Role |
|---|--------|------|------|
| 1 | `Erdos561/Gap2CaseIKPosSeamBPack.lean` | 74 KB | Conflict-free `seamB_lemma43_smart(_symm)`, `seamB_exists_partial_dom_set`, `seamB_partial_dom_kills_top_star_{blue,red}`, `seamB_fitBdry_maxcut_bound(_symm)` (`2 * h ≤ D + b*`) |
| 2 | `Erdos561/Gap2CaseIKPosSeamBBase.lean` | 63 KB | `layerW_shiftFam_reslice_interior`, `seamB_no_bdry_at_D`, `seamB_interior_trapped_tauAB`, `IsFitBdryTrapped`, `seamB_trapped_layer_classify`, **Regime 1** (`seamB_cross_gap_peel_close`), **Regime 3A-mid** (`seamB_subset_nu_tauAB_close`), `seamB_xtop_all_slices`, `seamB_tauAB_head_countGe_le(_symm)` |
| 3 | `Erdos561/Gap2CaseIKPosSeamBGrid.lean` | 52 KB | Shared abstract Grid/Abel toolkit (`seamB_simple_layer_grid`, `seamB_zero_layer_abel`, `seamB_eb1_close_grid`), `seamB_interior_trapped_tauAB_light`, zero-bonus `seamB_grid_neither_fits_close`, `seamB_grid_one_fits_sub1_close` |
| 4 | `Erdos561/Gap2CaseIKPosSeamBRegime2.lean` | 108 KB | Regime 2 abstract-`Wtop` closures for `(D, 2)/(2, D)` and `min ≥ 4` / `b* ≤ 1` |
| 5 | `Erdos561/Gap2CaseIKPosSeamBRegime2Sub2.lean` | 61 KB | Regime 2 `11 ≤ D` Subcase III.2 |
| 6 | `Erdos561/Gap2CaseIKPosSeamBRegime2BF.lean` | 31 KB | Regime 2 `11 ≤ D` odd `Ma = D - 1` Both-Fit |
| 7 | `Erdos561/Gap2CaseIKPosSeamBRegime2M3.lean` | 51 KB | **Master Regime 2 closure** `seamB_regime2_close` (closes **any** slice `c ≤ k` dominating `Icc 1 D`) |
| 8 | `Erdos561/Gap2CaseIKPosSeamBRegime3Base.lean` | 68 KB | `seamB_tauAB_01_le_nu_add_02`, `seamB_tauAB_Dm2_le_nu`, `seamB_embed_Ks_packing`, `seamB_global_{blue,red}_fit_or_tauAB`, `seamB_iso_tau_ks(_symm)`, `seamB_arrows_split_X` |
| 9 | `Erdos561/Gap2CaseIKPosSeamBRegime3Pack.lean` | 71 KB | `seamB_global_{blue,red}_pack`, `seamB_global_{blue,red}_pack_nu`, `seamB_global_{blue,red}_pack_D`, `seamB_global_{blue,red}_pack_headD`, `seamB_Ks_arith`, **`seamB_two_mul_subset_close`**, **`seamB_xtop_dom_D`** |
| 10 | `Erdos561/Gap2CaseIKPosSeamBRegime3Aux.lean` | 82 KB | `seamB_def1_pos_both_fit`, `seamB_iso_nu_ks(_symm)`, `seamB_global_{blue,red}_pack_ge2_nu`, `seamB_embed_Ks_len_add_ge3`, **`seamB_th_vertex_isolation`**, **`seamB_xtop_heads`**, `seamB_D_mul_m_le_two_w`, **`seamB_fitBdryBlue_zero_m_bound`** |

### Remaining Files to Build (3 New Files + 1 One-Line Edit)
1. **`Erdos561/Gap2CaseIKPosSeamBRegime3Small.lean`** — closes Regime 3 when `T_bad ⊆ {2}`.
2. **`Erdos561/Gap2CaseIKPosSeamBRegime3TB3.lean`** — closes Regime 3 when `T_bad` has a layer `≥ 3` (`T_B3 ≠ ∅ ∨ T_R3 ≠ ∅`).
3. **`Erdos561/Gap2CaseIKPosSeamB.lean`** — thin master wrapper exporting `seamB_close`.
4. **`Erdos561/Gap2CaseIKPos.lean` (line 330)** — import `Erdos561.Gap2CaseIKPosSeamB`, replace `· left; sorry` with `seamB_close`, run targeted build and `#print axioms`.

---

## 2. Exact API Reference of Key Already-Proved Theorems

Let `F := shiftFam n m d S k`, `w_tot := (Ks.map (·.card / 2)).sum`, `m := Ks.length`, `Δ := w_tot + X.card`, `H := deleteVertsEdges (delIntEdgesList G Ks) X`, `ν := matchingNum H`, `t_h := tauAB H 0 (h - 1)`, `e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum`, `sumMax := (Ks.map (fun K => max 1 (bdryDef G D K))).sum`, `W_h := layerW F h`, `Bonus := e_const - W_{D+1}`.

From `branch1_lovasz_extract` (in scope at `Gap2CaseIKPos.lean:325-327`):
- `hnd : Ks.Nodup`, `hdisj : Ks.Pairwise Disjoint`, `hKne : Ks ≠ []`
- `hcomp : ∀ K ∈ Ks, OddDegDComp G D K` (note: every `K ∈ Ks` has `K.card` odd, `K.card ≥ D + 1`, `K.card = 2 * (K.card / 2) + 1`, and `G.degree v = D` for all `v ∈ K`)
- `hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1`
- `hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1`
- `hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K`
- `hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum`
- `hWtop_le : layerW F (D + 1) ≤ sumMax` (from `le_trans hWtop htau_ub`)
- `hsum_bd : sumMax + Ks.length ≤ e_const` (so **`Bonus = e_const - W_{D+1} ≥ Ks.length = m ≥ 1`**!)
- `he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum + e_const + (delIntEdgesList G Ks).edgeSet.ncard`
- `hH_deg : ∀ v, H.degree v ≤ D - 1`
- `he_X : D * X.card + H.edgeSet.ncard ≤ (delIntEdgesList G Ks).edgeSet.ncard`
- `h1T : Δ + layerW F' 1 < layerW F 1` where `F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k`.

### Core Ready-to-Call Theorems
1. **Master `2 * I_spec` Closure (`seamB_two_mul_subset_close`, `Regime3Pack.lean:882`)**:
   Given ANY `I_spec ⊆ Finset.Icc 1 D` with `1 ∈ I_spec` such that:
   - `∀ h ∈ Icc 1 D \ I_spec, ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧ W_h ≤ Δ + tauAB H (u - 1) (v - 1)`, and
   - `2 * ∑_{h ∈ I_spec} ((W_h : ℤ) - Δ) ≤ 2 * ν + 2 * ∑_{h ∈ I_spec.erase 1} t_h + 2 * Bonus`,
   concludes **`targetLFam F ≤ G.edgeSet.ncard`**!
   *(Tip: By defining `I_spec := {1} ∪ T_bad ∪ {h ∈ Icc 2 D | W_h < Δ + t_h}` via `Classical.dec`, every `h ∉ T_bad` automatically contributes `min(0, W_h - Δ - t_h)`!)*

2. **Master Regime 2 Closure (`seamB_regime2_close`, `Regime2M3.lean:550`)**:
   If `∃ c ≤ k` such that `∀ h ∈ Icc 1 D, layerW F h ≤ layerW F_c h` (with `(a_s, b_s) ∈ F_c` having `2 ≤ a_s[0], 2 ≤ b_s[0], a_s[0] + b_s[0] = D + 2`, which `seamB_xtop_heads` supplies automatically for EVERY `c ≤ k`!), then `targetLFam F ≤ G.edgeSet.ncard`.

3. **Master Regime 1 Closure (`seamB_cross_gap_peel_close`, `SeamBBase.lean:574`)**:
   If `W_1 ≤ Δ + ν` and `∀ h ∈ Icc 2 D, ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧ W_h ≤ Δ + tauAB H (u - 1) (v - 1)`, then `targetLFam F ≤ G.edgeSet.ncard`.

4. **Top-Point All-Slices (`seamB_xtop_all_slices`, `SeamBBase.lean:775` & `seamB_xtop_heads`, `Regime3Aux.lean:943`)**:
   Produces `x_top ∈ S`, `c_top ≤ k` with `A_top := n.drop x_top`, `B_top := m.drop (d - x_top)` such that for EVERY `c ≤ k`:
   - `(A_c, B_c) := (dropSeqIter A_top c, dropSeqIter B_top (k - c)) ∈ F`,
   - `2 ≤ A_c[0]`, `2 ≤ B_c[0]`, `A_c[0] + B_c[0] = D + 2`,
   - `c < k → 3 ≤ A_c[0] ∧ B_c[0] ≤ D - 1`,
   - `0 < c → A_c[0] ≤ D - 1 ∧ 3 ≤ B_c[0]`,
   - For every `h ∈ Icc 1 D` with `1 ≤ W_h`: `∃ U V, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 + k ∧ W_h ≤ countGe A_top U + countGe B_top V - 1`.

5. **Top-Layer Domination (`seamB_xtop_dom_D`, `Regime3Pack.lean:1000`)**:
   For any `c ≤ k` with `1 ≤ W_D`, one of three cases holds for `(A_c, B_c)`:
   - **Case 1**: `∃ u v ≥ 1, u + v = D + 1`, `W_D ≤ countGe A_c u + countGe B_c v - 1`, with `c < k → u = 1 → W_D ≤ A_c.length - 1` and `0 < c → v = 1 → W_D ≤ B_c.length - 1`.
   - **Case 2**: `0 < c ∧ ∃ U ∈ [1, c], W_D ≤ countGe A_top U - 1`.
   - **Case 3**: `c < k ∧ ∃ V ∈ [1, k - c], W_D ≤ countGe B_top V - 1`.

6. **Layer Classification (`seamB_trapped_layer_classify`, `SeamBBase.lean:388`)**:
   For every trapped `h ∈ Icc 2 D`, either `h` is Good (`W_h ≤ Δ + tauAB H (u - 1) (v - 1)`) or `IsFitBdryTrapped G n m d k S Ks X h`, meaning `2 ≤ h ≤ D - 1`, achieved at some `(x, c)` with gap split `(K*, Ks₁, Ks₂)` where:
   - **Blue-Fit-Boundary (`T_B`)**: `(3 ≤ h → c = 0)`, `2 * h ≤ D + b*`, `a'.length ≤ w*`, `countGe b' h ≤ (2w* + 1 + b*) / (h + 1)`, `w* + 2 ≤ a'.length + countGe b' h`, `2 * a'.length + excessSum a' ≤ 2w* + 1`, `W_h = a.length + countGe b h - 1`.
   - **Red-Fit-Boundary (`T_R`)**: symmetric with `(3 ≤ h → c = k)`.

7. **Packing & Isolation Arsenal (`Regime3Base`, `Regime3Pack`, `Regime3Aux`)**:
   - `seamB_global_blue_fit_or_tauAB` (+ `_red`): `a.length + countGe b h - 1 ≤ Δ + t_h ∨ IsContained (starForestL a) (intEdgesGraph G Ks)`.
   - `seamB_embed_Ks_packing` + `seamB_embed_Ks_len_add_ge3`: if `a` embeds in `intEdgesGraph G Ks`, then `a.length ≤ w_tot`, `2 * a.length + ex(a) ≤ 2 * w_tot + m`, `a.length + countGe a 3 ≤ w_tot`, `∑_{v=3}^D countGe a v ≤ 2 * (w_tot - a.length)`, `countGe a 4 ≤ w_tot - a.length`, `2 * countGe a 5 ≤ w_tot - a.length`.
   - `seamB_def1_pos_both_fit`: at any layer-1 gap split `(K*, Ks₁, Ks₂)` with `ν < a'.length + b'.length - 1 - w*` (`def_1 ≥ 1`), **BOTH** `2*a'.length + ex(a') ≤ 2*w* + 1` and `2*b'.length + ex(b') ≤ 2*w* + 1`.
   - `seamB_iso_tau_ks` (+ `_symm`) and `seamB_iso_nu_ks` (+ `_symm`): if `2*a.length + ex(a) ≤ 2*w_tot + m`, then `countGe (b.drop X.card) h ≤ (2*w_tot + m + 1 - (2*a.length + ex(a))) + t_h` and `(b.drop X.card).length ≤ (2*w_tot + m + 1 - (2*a.length + ex(a))) + ν`.
   - `seamB_global_blue_pack` (+ `_red`), `_pack_nu`, `_pack_D`, `_pack_headD`, `_pack_ge2_nu`:
     - `2*(b'.length - tau_{a[0]}) + ∑_{h=2}^D (countGe b' h - t_h) ≤ 2*w_tot + m`
     - `2*(b'.length - ν) + ∑_{h=2}^D (countGe b' h - t_h) ≤ 2*w_tot + m` (when `a.length ≤ w_tot`)
     - `2*(b'.length - ν) + (D - 1)*countGe b' D ≤ 2*w_tot + m + btot`
     - `2*(b'.length - ν) + 2*(countGe b' 3 - t_2) + (D - 3)*countGe b' D ≤ 2*w_tot + m + btot`
     - `3*(countGe b' 2 - ν) ≤ 2*w_tot + m`
   - `seamB_th_vertex_isolation`: on a single `K*` split (`h ∈ [2, D - 1]`, `a'.length ≤ w*`, `t_h < a'.length`):
     `a'.length + (h + 1) * countGe b' h + (D - h) * countGe b' D ≤ 2 * w* + 2 + t_h + h * b*`.
   - **`seamB_fitBdryBlue_zero_m_bound`** (ZERO `+m`!): if `a.length ≤ w_tot`, `1 ≤ a'.length`, `2*a'.length + ex(a') ≤ 2*w* + 1`, then:
     `y_h - t_h ≤ 2 * (w_tot - a.length) + 2` **AND** `2 * ((a.length + countGe b h - 1 : ℤ) - Δ - t_h) ≤ y_h - t_h` (where `y_h := countGe (b.drop X.card) h`).
   - `seamB_D_mul_m_le_two_w`: `D * m ≤ 2 * w_tot`.
   - `seamB_Ks_arith`: `2*(m + btot) ≤ (D - 1)*m`, `2*m + btot ≤ w_tot`, `3*m ≤ w_tot`.
   - `seamB_tauAB_01_le_nu_add_02`: `tauAB H 0 1 ≤ ν + tauAB H 0 2`.
   - `seamB_tauAB_Dm2_le_nu`: `tauAB H 0 (D - 2) ≤ ν`.

---

## 3. Master Architecture of `Erdos561/Gap2CaseIKPosSeamB.lean`

Exports `theorem seamB_close`:
- **Inputs**: Exact hypotheses available at `Gap2CaseIKPos.lean:324-330`:
  `hD : 5 ≤ D`, `hdeg`, `hn`, `hm`, `hk_pos : 0 < k`, `hS`, `hG`, `hell`, `hmem : (a_top, b_top) ∈ F`, `ha3`, `hb3`, `hsum`, `hnd`, `hdisj`, `hKne`, `hcomp`, `hbdry3`, `hbdry7`, `hbdry_deg`, `hw_eq`, `hWtop_le : layerW F (D + 1) ≤ sumMax`, `hsum_bd`, `he_del`, `hH_deg`, `he_X`, `h1T`.
- **Goal**: `targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard`.

### Dispatch Tree Inside `seamB_close`
1. **Top-point extraction**: Call `seamB_xtop_all_slices` on `(a_top, b_top)` to get `(x_top, c_top)` with `A_top := n.drop x_top`, `B_top := m.drop (d - x_top)` and `seamB_xtop_heads` for every `c ≤ k`.
2. **Regime 2 check**: `by_cases hdom : ∃ c ≤ k, ∀ h ∈ Icc 1 D, W_h ≤ layerW F_c h`.
   - If `hdom`: extract `c`, verify `IsValidSeq (dropSeqIter n c)` & `IsValidSeq (dropSeqIter m (k - c))` from `hall_c c hc`, pass `(A_c, B_c)` from `seamB_xtop_heads` directly to **`seamB_regime2_close`**!
3. **Classify every `h ∈ Icc 2 D`**:
   Define `T_bad := (Finset.Icc 2 (D - 1)).filter (fun h => ¬ ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧ W_h ≤ Δ + tauAB H (u - 1) (v - 1))`.
   By `gap2_untrapped_layer_tauAB` + `seamB_trapped_layer_classify`, every `h ∈ T_bad` satisfies `IsFitBdryTrapped G n m d k S Ks X h`, and every `h ∈ Icc 2 D \ T_bad` satisfies the Good `tauAB` bound.
4. **Regime 1 check**: If `W_1 ≤ Δ + ν` and `T_bad = ∅`, call **`seamB_cross_gap_peel_close`** directly!
5. **Split Regime 3 on `T_bad ∩ Icc 3 (D - 1)`**:
   - Let `T_B3 := T_bad.filter (fun h => 3 ≤ h ∧ BlueFitBdryWitness h)` and `T_R3 := T_bad.filter (fun h => 3 ≤ h ∧ RedFitBdryWitness h)`.
   - If `T_B3.Nonempty`: call **`seamB_regime3_TB3_close`** (`Gap2CaseIKPosSeamBRegime3TB3.lean`).
   - If `T_R3.Nonempty`: apply `shiftFam_swap` + `arrowsFam_symm` (swapping `n ↔ m`, `x ↦ d - x`, `c ↦ k - c`, `S ↦ S.image (d - ·)`) to map `T_R3` to `T_B3`, and call **`seamB_regime3_TB3_close`**!
   - Otherwise (`T_bad ⊆ {2}`): call **`seamB_regime3_small_close`** (`Gap2CaseIKPosSeamBRegime3Small.lean`).

---

## 4. Detailed Mathematical Proofs for `Erdos561/Gap2CaseIKPosSeamBRegime3Small.lean` (`T_bad ⊆ {2}`)

Here every `h ∈ Icc 3 D` is Good (`W_h ≤ Δ + tauAB H (u - 1) (v - 1)`), AND `¬ (W_1 ≤ Δ + ν ∧ T_bad = ∅)`, AND no single slice dominates `Icc 1 D`.

There are **3 clean subcases** depending on `(def_1 = 0 vs def_1 ≥ 1)` and `(T_bad = ∅ vs T_bad = {2})`:

### Subcase S1: `T_bad = ∅` and `def_1 ≥ 1` (`Δ + ν < W_1`)
- Take layer-1 achiever `(a₁, b₁) ∈ F` at `(x₁, c₁)` with gap split `(K*, Ks₁, Ks₂)` from `gap2_kpos_gap_split_of_one_in_T`:
  `a' := a₁.drop W₁` (`s := a'.length ≤ w*`), `b' := b₁.drop (W₂ + X.card)` (`t := b'.length ≤ w*`), `W_1 - Δ = s + t - 1 - w* > ν`.
- By **`seamB_def1_pos_both_fit`** (`Regime3Aux.lean:243`), **BOTH `a'` and `b'` fit in `K*`**:
  - `2*s + ex(a') ≤ 2*w* + 1` (`z_a := w* - s ≥ 0`, `ex(a') ≤ 2*z_a + 1`)
  - `2*t + ex(b') ≤ 2*w* + 1` (`z_b := w* - t ≥ 0`, `ex(b') ≤ 2*z_b + 1`).
- Also `ν < s` and `ν < t` (since `s + t - 1 - w* > ν` and `s, t ≤ w*`), so `nu_vertex_isolation` (in `Gap2Tools2` / `Gap2CaseIK0Extract`) applies in **BOTH** directions on `K*`:
  - `2*s + ex(a') + t ≤ 2*w* + 2 + ν` ⇒ **`W_1 - Δ - ν ≤ z_a + 1 - ex(a')`**
  - `s + 2*t + ex(b') ≤ 2*w* + 2 + ν` ⇒ **`W_1 - Δ - ν ≤ z_b + 1 - ex(b')`**.
- **Closure via `seamB_two_mul_subset_close` with `I_spec := {1, D}`** (or `{1}` if `W_1 - Δ - ν ≤ Bonus`):
  - Wait: when can `W_1 - Δ - ν > Bonus`? Only when `z_a + 1 - ex(a') ≥ 2` and `z_b + 1 - ex(b') ≥ 2` (so `z_a ≥ 1, z_b ≥ 1`).
  - Actually we can even reuse `seamB_subset_nu_tauAB_close` (already proved in `SeamBBase.lean:642`!) OR apply `I_spec = {1, D}`:
    - Check `W_1 - Δ - ν + (W_D - Δ)`!
    - Recall `W_1 - Δ - ν ≤ min(z_a + 1 - ex(a'), z_b + 1 - ex(b'))`, AND `W_1 - Δ = w* - 1 - z_a - z_b`.
    - For `h = D`, apply **`seamB_xtop_dom_D`** at `c = c₁` (Wait: note `x_top` might differ from `x₁`! Let's be careful: if we evaluate `W_1` at `(x₁, c₁)` and `W_D` at `x_top`, we compare them via `W_1 ≥ |A_{c₁}| + |B_{c₁}| - 1` or via `W_D` directly on `F`!).
    - **CAREFUL CHECK FOR `x₁ ≠ x_top` IN SUBCASE S1**:
      - On `F`, `I_in = {1}` (`|I_in| = 1`), `I_out = Icc 2 D` (ALL Good!).
      - Wait: `seamB_subset_nu_tauAB_close` needs `Ma, Mb ≤ |I_in| - 2`, which requires `|I_in| ≥ 2`.
      - When `I_in = {1}` (ONLY `h = 1` is non-Good!), `W_1 - Δ - ν` can be as large as `w*/2` (e.g. `s = t = (3/4)w*`, `ν = 0`, `z_a = z_b = w*/4`, `ex(a') = ex(b') = 0`, `W_1 - Δ = w*/2 - 1`)!
      - To cancel `W_1 - Δ - ν ≤ w*/2`, we MUST include at least one negative layer in `I_spec` (such as `h = D`, or ALL `h ∈ Icc 2 D` where `W_h < Δ + t_h`, i.e. `I_spec := {1} ∪ {h ∈ Icc 2 D | W_h < Δ + t_h}`!).
      - **HOW TO BOUND `W_1 - Δ - ν + ∑_{h ∈ I_spec \ {1}} (W_h - Δ - t_h)` IN SUBCASE S1**:
        1. Look at `x_top` and the slice `c₁` (Wait: if `|A_{c₁}| + |B_{c₁}| - 1 = W_1`, i.e. `x₁ = x_top`, then `A_{c₁}` and `B_{c₁}` BOTH fit in `K*` (`2*s + ex(a') ≤ 2*w* + 1`, `2*t + ex(b') ≤ 2*w* + 1`), and EVERY layer `h ∈ Icc 2 D` has `W_h ≤ countGe A_top U_h + countGe B_top V_h - 1` with `U_h + V_h = h + 1 + k`!).
        2. **Even better — works for ANY `x₁` (no `x₁ = x_top` assumption!)**:
           Compare `W_1` with **`I_spec = Icc 1 D`** on `(A_top, B_top)` using `seamB_xtop_all_slices`!
           Remember: `∀ h ∈ Icc 1 D, ∃ U_h V_h ≥ 1, U_h + V_h = h + 1 + k ∧ W_h ≤ countGe A_top U_h + countGe B_top V_h - 1`!
           Wait: `A_top = A_0`, `B_top = B_k`. Look at `U_1 + V_1 = 2 + k` (`c_1` at `x_top`):
           - If `|A_0| ≤ Δ` and `|B_k| ≤ Δ`: BOTH `A_0` and `B_k` have length `≤ Δ`. Since `U_h + V_h = h + 1 + k ≥ h + 2` (`δ = k ≥ 1`), the `δ ≥ 1` Abel sum gives **`Ma + Mb ≤ D - 2`**! And `Ma = D - 1` or `Mb = D - 1` CANNOT happen (already closed by `seamB_regime2_close`, since `U_h = 1 ∀ h` collapses to `c = 0` and `V_h = 1 ∀ h` collapses to `c = k`!).
           - On `(A_0, B_0)` (`c = 0`) and `(A_k, B_k)` (`c = k`), `seamB_global_red_pack` + `seamB_global_blue_pack` give `2*(|A_0.drop X| - ν) + ex(A_0.drop X) ≤ 2*w_tot + m` and `2*(|B_k.drop X| - ν) + ex(B_k.drop X) ≤ 2*w_tot + m`!
           - **WAIT — CHECK `I_spec = {1, D}` DIRECTLY ON `(A_0, B_k)` FOR SUBCASE S1**:
             Actually, in Subcase S1, `T_bad = ∅` means **EVERY** `h ∈ Icc 2 D` satisfies `W_h ≤ Δ + tauAB H (u_h - 1) (v_h - 1)`.
             If `W_1 - Δ - ν > Bonus`:
             Take `I_spec := Icc 1 D`? NO! If we take `I_spec = {1} ∪ {h ∈ Icc 2 D | W_h < Δ + t_h}`, notice that for **EVERY** `h ∈ Icc 2 D`, `W_h - Δ - t_h` is bounded by `min(0, W_h - Δ - t_h)`.
             Even simpler: take **ANY** `h ∈ Icc 1 D` with `W_1 - Δ - ν`:
             At `(a₁, b₁)` (the layer-1 achiever at `(x₁, c₁)`), `a'` and `b'` BOTH fit in `K*`!
             Since `ex(a') ≤ 2*z_a + 1` and `ex(b') ≤ 2*z_b + 1`, for ANY `h ≥ 2`, `W_h` on slice `c₁` is tiny — **UNLESS** another slice `c ≠ c₁` beats `c₁` on `h`!
             Can another slice beat `c₁` on EVERY `h ∈ Icc 2 D` while `W_1 - Δ - ν > Bonus`?
             Check `∑_{h=1}^D (W_h - Δ)` via `seamB_xtop_all_slices` directly:
             - Let `x(U) := countGe (A_top.drop X) U`, `y(V) := countGe (B_top.drop X) V`.
             - `∑_{h=1}^D W_h ≤ ∑_{h=1}^D (countGe A_top U_h + countGe B_top V_h - 1)` where `U_h + V_h = h + 1 + k`.
             - By `gap2_prefix_sum_le` (`δ = k ≥ 1`): **`Ma + Mb ≤ D - 1 - k ≤ D - 2`**!
             - By Abel summation:
               `∑_{h=1}^D (countGe A_top U_h + countGe B_top V_h) ≤ Ma * |A_top| + Mb * |B_top| + (|A_top| + ex(A_top)) + (|B_top| + ex(B_top))`.
             - Subtract `D` (from `-1` per layer) and compare against `D * Δ + e(H) + Bonus`!
             - Note: if `|A_top| ≤ Δ` and `|B_top| ≤ Δ` and `(|A_top.drop X| + ex(A_top.drop X)) + (|B_top.drop X| + ex(B_top.drop X)) ≤ 2*w_tot + m + 2*ν` (from `seamB_global_red_pack_nu` on `(A_0, B_0)` + `seamB_global_blue_pack_nu` on `(A_k, B_k)`, wait: `2*|A_0'| + ex(A_0') ≤ 2*w_tot + m + 2*ν`, so `|A_0'| + ex(A_0') ≤ w_tot + m/2 + ν + (w_tot - |A_0'|)`? Even cleaner: `|A_0'| + ex(A_0') ≤ 2*w_tot + m + 2*ν - |A_0'|`!).
             - **CHECK THIS IN PYTHON AT THE START OF THE NEXT SESSION** for Subcase S1 (`T_bad = ∅, def_1 ≥ 1`): specifically check the 10-line Abel closure on `(A_top, B_top)` with `Ma + Mb ≤ D - 2` (using `seamB_global_red_pack_nu` on `(A_0, B_0)` and `seamB_global_blue_pack_nu` on `(A_k, B_k)`, plus `X` handling when `|A_0| > Δ` or `|B_k| > Δ`!).

### Subcase S2: `T_bad = {2}` and `def_1 = 0` (`W_1 ≤ Δ + ν`) — **100% VERIFIED IN PYTHON (Steps 1704, 1714–1715)!**
By symmetry (`shiftFam_swap`), WLOG `2 ∈ T_B` (Blue-Fit-Boundary) at `(x₂, c₂)` with gap split `(K*, Ks₁, Ks₂)`:
- Let `w := K*.card / 2`, `b* := bdryDef G D K*`, `a := a'₂.length ≤ w` (`z_a := w - a`), `y₂ := countGe b'₂ 2 ≤ w`, `y_D := countGe b'₂ D`, `b := b'₂.length`, `ex_a := excessSum a'₂`, `ex_b := excessSum b'₂`.
- **Facts immediately available**:
  1. `W_1 - Δ - ν ≤ 0` (`def_1 = 0`).
  2. `2 * a + ex_a ≤ 2 * w + 1` (`a'₂` fits in `K*`).
  3. `W_2 - Δ = a + y₂ - 1 - w > t₂` ⇒ `y₂ ≥ z_a + t₂ + 2`. Since `y₂ ≤ w`, this AUTOMATICALLY forces **`t₂ < a`**!
  4. By `iso_tau` on `K*`: **`y₂ - t₂ ≤ 2 * z_a + 2 - ex_a`**, so `W_2 - Δ - t₂ ≤ z_a + 1 - ex_a`.
  5. By **`seamB_th_vertex_isolation`** (`Regime3Aux.lean:647`, with `h = 2`, using `t₂ < a`):
     **`a + 3 * y₂ + (D - 2) * y_D ≤ 2 * w + 2 + t₂ + 2 * b*`**.
  6. Since `(A_{c₂}, B_{c₂}) ∈ F`, `a + b - 1 - w ≤ W_1 - Δ ≤ ν`, so **`b ≤ z_a + ν + 1`**.
  7. **`t₂`-matching-pack on `K*`** (short ~40-line lemma to add in `Regime3Small.lean`, same proof style as `seamB_th_vertex_isolation`):
     Color `K* \ U` Red (where `|U| = a - 1`, blocking Red `a'₂` on `K*`), and on `H`, delete `V_2` (`|V_2| = t₂`) and `M_rem` matching edges from `H - V_2`? Better: delete `U_H` of size `max(0, ν + t₂ + 1 - a)`?
     Specifically, Step 1706/1714 verified:
     **`2 * (b - max(0, ν + t₂ + 1 - a)) + ex_b ≤ 2 * w + 1 + 2 * b*`** (and when `ν < a`, `nu_vertex_isolation_symm` gives **`a + 2 * b + ex_b ≤ 2 * w + 2 + ν`**!).
     *(Double-check the exact proof of `t₂`-matching-pack before coding: note if `ν < a`, `nu_vertex_isolation_symm` already gives `a + 2*b + ex_b ≤ 2*w + 2 + ν`; if `a ≤ ν`, `b - (ν + t₂ + 1 - a) ≤ (z_a + ν + 1) - (ν + t₂ + 1 - a) = w - t₂`, wait — verify in Python whether `seamB_global_blue_pack_nu` + `seamB_th_vertex_isolation` ALREADY suffices without a new `t₂`-matching-pack lemma!)*
  8. **The `k ≥ 1` Dichotomy (`c₂ < k ∨ c₂ > 0`)** — THIS IS WHAT KILLED THE `w = 30` OBSTRUCTION (Steps 1707 → 1714–1715):
     Since `1 ≤ k`, EVERY `c₂ ∈ [0, k]` satisfies EITHER `c₂ < k` OR `c₂ > 0`:
     - **Branch `c₂ < k`**: `B_{c₂}[0] ≤ D - 1` (if `x₂ = x_top`, by `seamB_xtop_heads`; in general, if `b[0] = D` at `(x₂, c₂)` with `c₂ < k` and `a[0] ≥ 2`, then `(x₂, c₂ + 1)` has `b'[0] = D + 1 > D`, impossible since `G → F`! What if `a[0] = 1`? Then `ex_a = 0`, `y_D` still handled via `seamB_xtop_dom_D`!). Hence **`y_D = 0`**, and `W_D - Δ ≤ a - 1 - w = -z_a - 1` (Wait: verify `W_D` when `W_D` is achieved at a different `(x_D, c_D)` via `seamB_xtop_dom_D`!).
       Python result (Step 1715, `w = 30`, `D = 5, 7, 10`, even WITHOUT `w1_net`): **`worst = 0 ≤ 1 ≤ Bonus`**!
     - **Branch `c₂ > 0`**: `(A_{c₂ - 1}, B_{c₂ - 1}) ∈ F` (at `x₂` if `B_{c₂}[0] ≥ 2`, which holds since `2 ∈ T_B` ⇒ `countGe B_{c₂} 2 ≥ 1`!), with `countGe A_{c₂ - 1} 2 = |A_{c₂}|`!
       Applying `seamB_global_red_pack_ge2_nu` (already in `Regime3Aux.lean:546`!) on `(A_{c₂ - 1}, B_{c₂ - 1})` gives **`3 * (a - ν) ≤ 2 * w + 1`** (and with `t₂`: `3 * (a - t₂) ≤ 2 * w + 1 + b*`).
       Python result (Step 1715, `w = 30`, `D = 5, 7, 10`, even WITHOUT `w1_net`): **`worst = 1 ≤ Bonus`**!
- **Close via `seamB_two_mul_subset_close`** with `I_spec = {1, 2, D}` (or `{1, 2}` if `W_D - Δ ≥ 0`).

### Subcase S3: `T_bad = {2}` and `def_1 ≥ 1` (`Δ + ν < W_1`)
- Take layer-1 achiever `(a₁, b₁)` at `(x₁, c₁)`: by **`seamB_def1_pos_both_fit`**, BOTH `a₁'` and `b₁'` fit in `K*`!
- Take layer-2 achiever `(a₂, b₂)` at `(x₂, c₂)`, WLOG `2 ∈ T_B`.
- **Important note from Step 1693**: In Step 1693, `One-Fits` (`a'` fits, `b'` does NOT fit) gave `worst = 2 > Bonus = 1` on `I_spec = {1, 2, D}` (`D = 5, w = 5, 6, 7`). **That case is IMPOSSIBLE when `def_1 ≥ 1` at `c₁ = c₂`**, because `seamB_def1_pos_both_fit` guarantees **BOTH `a₁'` and `b₁'` fit in `K*`**!
- When `c₁ = c₂` (and `x₁ = x₂`): BOTH fit in `K*`, so `a'`, `b'` satisfy `2*s + ex(a') ≤ 2*w* + 1`, `2*t + ex(b') ≤ 2*w* + 1`, `NVI`, `NVI_symm`, `iso_tau`, AND `W_h` on `I_spec = {1, 2, D}` (or `seamB_grid` / Abel sum) closes cleanly (`y₂ ≤ ex(b') ≤ 2*z_b + 1` and `y₂ ≤ t`, `W_1 - Δ - ν ≤ z_a + 1 - ex(a')`, `W_2 - Δ - t₂ ≤ z_a + 1 - ex(a')`, `W_D` negative).
- When `(x₁, c₁) ≠ (x₂, c₂)`: use `seamB_def1_pos_both_fit` at `(x₁, c₁)` + `seamB_fitBdryBlue_zero_m_bound` at `(x₂, c₂)` + `seamB_xtop_all_slices` (verify the cross-slice `(x₁, c₁) ≠ (x₂, c₂)` arithmetic in Python before coding `Regime3Small.lean`).

---

## 5. Detailed Mathematical Proofs & Remaining Micro-Corners for `Erdos561/Gap2CaseIKPosSeamBRegime3TB3.lean` (`T_B3 ≠ ∅`)

By `shiftFam_swap` symmetry, WLOG `T_B3 ≠ ∅` (there exists `h₀ ∈ Icc 3 (D - 1)` that is a Blue-Fit-Boundary witness in `T_bad`).

### Critical Structural Facts & Pitfalls (Verified by Counterexample — Do NOT Assume False Claims!)
1. **Forced slice `c = 0`**: Every `h ∈ T_B3` (`h ≥ 3`) is achieved at `c = 0` (`a_h = n.drop x_h`, `b_h = dropSeqIter (m.drop (d - x_h)) k`).
2. **Do NOT assume `T_B3 ≠ ∅ ⇒ T_R3 = ∅`**: Step 1795–1796 constructed a genuine counterexample with `x₂ < x_top < x₁`, `|A_0| = w`, `|B_k| = w`, `1 ∈ T`, where BOTH `T_B3 ≠ ∅` and `T_R3 ≠ ∅`!
   - **What IS true at `x_top`** (Step 1800): If both `T_B3 ≠ ∅` and `T_R3 ≠ ∅`, then `(|A_0| + countGe A_0 3) + (|B_k| + countGe B_k 3) ≥ (W_{h_B} + 1) + (W_{h_R} + 1) ≥ 2*Δ + 4 > 2*w_tot`, so **at least one of `A_0` or `B_k` fails to embed in `intEdgesGraph G Ks`** (since `seamB_embed_Ks_len_add_ge3` gives `|a| + countGe a 3 ≤ w_tot`!).
   - In particular, **when `|A_0| ≤ Δ + 1` and `|B_k| ≤ Δ + 1`** and `A_0` embeds in `Ks`, `T_R3` can only be non-empty if `B_k` fails to embed in `Ks`, and every `h ∈ T_B3` has `W_h ≤ |A_0| + countGe B_0 h - 1`!
3. **`2 ∈ T_R` at `c₂ ≥ 1` is 100% IMPOSSIBLE when `T_B3 ≠ ∅`** (Step 1716 & Step 1832):
   - *3-line proof* (for `x₂ = x_top`; check `x_B` ordering in general): `h₀ ∈ T_B3` gives `W_{h₀} = |A_0| + countGe B_0 h₀ - 1 > w` ⇒ `countGe B_0 3 ≥ z_{a0} + 2`. Since `c₂ ≥ 1`, `B_0 = dropSeqIter B_{c₂} c₂` ⇒ `countGe B_{c₂} 4 ≥ countGe B_0 3 ≥ z_{a0} + 2`. Since `B_{c₂}` embeds in `Ks`, `z_{b, c₂} = w - |B_{c₂}| ≥ countGe B_{c₂} 4 ≥ z_{a0} + 2`. Meanwhile `countGe A_{c₂} 2 = countGe A_0 (2 + c₂) ≤ countGe A_0 3 ≤ z_{a0}`. Hence `W_2 ≤ z_{a0} + (w - z_{a0} - 2) - 1 = w - 3 < w ≤ Δ`, contradiction!
   - *Warning (Step 1832)*: `2 ∈ T_R` at **`c₂ = 0`** CAN coexist with `T_B3 ≠ ∅` (witness: `w = 30, a₀ = 17, a₀_2 = 17, a₀_3 = 1, b₀ = 15, y_3 = 15`, giving `W_2 = W_3 = 31 > 30`)! In that case **BOTH `A_0` and `B_0` embed in `Ks`**.
4. **Zero-Side is possible at `x_top`** (Step 1798–1799): `|A_0| ≥ Δ + 2` (with `B_0[0] = 2`, `countGe B_0 3 = 0`, `c_1 ≥ 1`) CAN occur under `1 ∈ T`! Handle it as its own clean branch (**Case TB3-Z**).
5. **No `+m` blowup**: Never use `seamB_iso_tau_ks` (`+m`) for per-layer `T_B3` bounds when `m = |Ks|` can be large (`10 * K_{21}` breaks it, Step 1732). Always use **`seamB_fitBdryBlue_zero_m_bound`** (`Regime3Aux.lean:1042`, ZERO `+m`!) and **`seamB_D_mul_m_le_two_w`** (`D * m ≤ 2 * w_tot`).

### Three Small Helper Lemmas to Prove at the Top of `Regime3TB3.lean`

1. **Lemma A (`seamB_Kstar_minus_U_blue_pack`, the "Miracle Lemma", Step 1820)**:
   - *Statement*: On a gap split `(K*, Ks₁, Ks₂)` where `a' := a.drop W₁` has `1 ≤ a'.length ≤ w*` and `2*a'.length + ex(a') ≤ 2*w* + 1` (or for `m = 1` / multi-component `Ks`), deleting `U ⊆ K*` of size `a'.length - 1` leaves `K* \ U` of size `2*w* + 2 - a'.length`, which cannot embed `a'` (Wait: check that `K* \ U` of size `2*w* + 2 - a'.length` kills Red `a'`! **WAIT**: a star forest `a'` of length `s` needs `≥ 2*s` vertices, NOT `2*w* + 2 - s`! To kill Red `a'`, we put `U` of size `2*w* + 1 - (2*s + ex(a') - 1) = 2*w* + 2 - 2*s - ex(a')` in Blue? NO! Deleting `U` of size `a'.length - 1` puts `U` in **RED**? No: if `U` is in BLUE, `|K* \ U| = 2*w* + 2 - s`; if `s` stars need `2*s` vertices, `2*w* + 2 - s < 2*s` requires `3*s > 2*w* + 2`! Instead, putting `|K* \ U| = s - 1` vertices in Red... NO, matching number of `K* \ U` is `⌊|K* \ U|/2⌋` — so to kill Red `a'` (`s` disjoint edges!) we only need `|K* \ U| ≤ 2*s - 1`, which means `|U| = 2*w* + 1 - (2*s - 1) = 2*(w* - s) + 2` — wait, `U` is the BLUE part, so the Blue part has size `|U| = 2*(w* - s) + 2`? No, if `K* \ U` is Red and edges incident to `U` are Blue, Blue stars can use vertices of `K*` via edges from `U`!).
   - **Check the EXACT coloring for Lemma A**:
     Color `E(K* \ U)` RED (where `|U| = a'.length - 1`? NO: if `|U| = 2*w* + 1 - (2*a'.length + ex(a') - 1)` is in BLUE, Red `K* \ U` has `2*a'.length + ex(a') - 1` vertices, which CANNOT embed `a'` (needs `2*a'.length + ex(a')` vertices!). Meanwhile, edges inside `K* \ U` are RED, so every Blue edge in `K*` must touch `U`! Thus every Blue star inside `K*` uses at least 1 vertex of `U` (Wait: a Blue star of size `h` centered in `U` uses `h` leaves in `K* \ U`, total `h + 1` vertices of `K*`; a Blue star centered in `K* \ U` uses `h` leaves in `U`, total `h + 1` vertices of `K*`!).
     **Wait**: how did Step 1820 get `2 * (y_1 - ν) + ∑_{h=2}^D (y_h - t_h) ≤ 2*w + 2 - a0`?
     **PROOF (5 lines!)**: Color `R` = a **matching of size `a0 - 1`** inside `K*` (Wait: `a0 - 1` disjoint edges = `2*(a0 - 1)` vertices? No, take `R` = `K* \ U`? Wait: if `R` has `a0 - 1` stars/vertices... NO! Look at `nu_vertex_isolation_symm` in `Gap2Tools2.lean`! How does `nu_vertex_isolation_symm` prove `a0 + 2*b + ex(b) ≤ 2*w + 2 + ν`?!
     By taking a **vertex cover** `U ⊆ K*` of `R` of size `a0 - 1` (`|U| = a0 - 1`) and coloring ONLY edges incident to `U` RED? Wait: if Red = stars centered at `U` (`|U| = a0 - 1`), Red has at most `a0 - 1` vertex-disjoint stars (because EVERY Red edge touches `U`, so EVERY Red star contains at least 1 vertex of `U`, hence Red has `≤ |U| = a0 - 1` vertex-disjoint stars — **KILLS RED `a'` COMPLETELY!**).
     Meanwhile, Blue = `G \ R` contains NO edges incident to `U`, so Blue inside `K*` lives ENTIRELY inside **`K* \ U`** of cardinality **`|K* \ U| = (2*w + 1) - (a0 - 1) = 2*w + 2 - a0`**!!
     **BOOM!! THAT'S THE EXACT 5-LINE PROOF OF LEMMA A!!**
     - Put `U ⊆ K*` with `|U| = a'.length - 1` (and `Ks₁` internal edges) in RED (i.e. ALL edges incident to `U` are RED!).
     - Since EVERY Red edge in `K*` touches `U`, at most `|U| = a'.length - 1` vertex-disjoint stars of `a'` can use an edge in `K*`, and `Ks₁` absorbs at most `W₁` stars, so `¬ Embeds R a`!
     - Therefore `Embeds B b`, where NO Blue edge touches `U`!
     - Hence all Blue stars of `b'` not absorbed by `H` (via `ν` for size `≥ 1` and `t_h` for size `≥ h`) pack vertex-disjointly inside **`K* \ U`** of size **`2*w* + 2 - a'.length`**!
     - Total vertices used in `K* \ U`: `2 * (y_1 - ν) + ∑_{h=2}^D (y_h - t_h) ≤ |K* \ U| = 2*w* + 2 - a'.length`!!
     *(100% airtight! Works for `m = 1`, and generalizes immediately to arbitrary `Ks` by taking `U ⊆ ⋃ Ks` of size `a.length - 1` giving `2*(y_1 - ν) + ∑_{h=2}^D (y_h - t_h) ≤ 2*w_tot + m + 1 - a.length`!)*

2. **Lemma B (`seamB_head_ge_u_blue_pack_tau`, Step 1840)**:
   - *Statement*: If `G → (a, b)`, `u ≥ 2`, `u ≤ a[0]` (e.g. `countGe a u ≥ 1`), then deleting `V_u` realizing `t_u := tauAB H 0 (u - 1)` from `H` leaves `Δ(H - V_u) ≤ u - 1 < a[0]`.
   - *Proof (5 lines)*: Color `H - V_u` RED and everything else (`⋃ Ks`, `X`, `V_u`) BLUE. Since `Δ(H - V_u) ≤ u - 1 < a[0]`, Red has NO vertex of degree `≥ a[0]`, so `¬ Embeds R a`! Thus `Embeds B b`, where every Blue star not touching `X ∪ V_u` packs inside `⋃ Ks` (`2*w_tot + m` vertices):
     **`2 * (b'.length - t_u) + ∑_{h=2}^{D-1} (countGe b' h - t_u) ≤ 2 * w_tot + m`** (in fact `2*(b'.length - t_u) + ex(b'.drop t_u) ≤ 2*w_tot + m`, and for `u ≥ 3`, `t_u ≤ t_3`!).

3. **Lemma C (`seamB_tauAB_1_Dm1_le_sumMax` from `OddDegDComp`, Steps 1830 & 1850)**:
   - *Why needed*: For `v = D - 1` in Case D1 (and `D = 5` Case D2), we want `countGe B_0 (D - 1) ≤ sumMax` (using `B_0 = dropSeqIter B_1 1` so `countGe B_0 (D - 1) = countGe B_1 D`, and `(A_1, B_1) ∈ F` has `A_1[0] ≥ 2`!).
   - *Careful note from Step 1850*: `Step3NonShift.lean:673` proves `tauAB G 1 (D - 1) ≤ sumMax` assuming `LovaszComp`, whereas Seam B has `hcomp : ∀ K ∈ Ks, OddDegDComp G D K` + `hbdry_deg` + `hH_deg`.
   - *How to prove it directly (NO `LovaszComp` needed!)*:
     Check whether `OddDegDComp` ALREADY gives `∀ K ∈ Ks, ∃ U_K ⊆ K, U_K.card ≤ max 1 (bdryDef G D K) ∧ HasABColoring (G - U_K) 1 (D - 1)`!
     - Take `U_K := {v ∈ K | degIn G K v < D}` (if nonempty, its size is `≤ ∑_{v ∈ K} (D - degIn G K v) = bdryDef G D K ≤ max 1 b*`!). If empty (so `K` is `D`-regular inside `K`), pick any 1 vertex `v₀ ∈ K` (`|U_K| = 1 ≤ max 1 b*`).
     - Wait: after deleting `U := ⋃_{K ∈ Ks} U_K` from `G`, EVERY remaining vertex `v ∈ K \ U_K` had `degIn G K v = D`, and since `K` is connected (`OddDegDComp.conn`? Check `VDTutteBergeCore.lean:27`!), every vertex in `K \ U_K` that is adjacent to `U_K` now has degree `≤ D - 1` in `G - U`... Wait: vertices in `K \ U_K` NOT adjacent to `U_K` still have degree `D`!
     - How does `Step3NonShift.lean:673` color `K \ U_K` with `(1, D - 1)`? By finding a **matching** `R_K` in `G[K \ U_K]` covering ALL vertices of degree `D` (since `K \ U_K` has a matching covering all vertices not adjacent to `U_K` — that's what `OddDegDComp` / Tutte-Berge gives when `|K|` is odd and `|U_K| ≥ 1` has the right parity, OR even simpler: **`hWtop_le : layerW F (D + 1) ≤ sumMax` ALREADY comes from `htau_ub : tauAB G 1 (D - 1) ≤ sumMax` inside `branch1_lovasz_extract`!!**).
     - **STOP AND READ THAT AGAIN!!** Look at `Gap2CaseIKPos.lean:325-327`:
       ```lean
       obtain ⟨Ks, X, hnd, hdisj, hKne, hcomp, hbdry3, hbdry7, hbdry_m3, hbdry_deg,
           hw_eq, htau_ub, hsum_bd, hm3_2e, he_del, hH_deg, he_X⟩ :=
         branch1_lovasz_extract hD hdeg ha3 hb3 hsum (le_trans hW_pos hWtop)
       ```
       **`htau_ub` IS LITERALLY `tauAB G 1 (D - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum` — ALREADY IN SCOPE AT LINE 326 OF `Gap2CaseIKPos.lean`!!**
       Just pass `htau_ub : tauAB G 1 (D - 1) ≤ sumMax` directly into `seamB_close`! Then for ANY `(a, b) ∈ F` with `2 ≤ a[0]` (such as `(A_1, B_1)`!), `tauAB G 1 (D - 1) ≤ sumMax` IMMEDIATELY gives `countGe b D ≤ sumMax` in **5 lines** (delete `U` of size `≤ sumMax` leaving a `(1, D - 1)`-coloring `(R₀, B₀)` of `G - U`: `Δ(R₀) ≤ 1 < 2 ≤ a[0]` kills Red `a`, and `Δ(B₀) ≤ D - 1` means every `D`-star in Blue `b` must hit `U`, so `countGe b D ≤ |U| ≤ sumMax`!).
       **Zero need to re-prove `Step3NonShift.lean:673`!**

### Complete Case Breakdown of `Regime3TB3.lean`

#### Branch TB3-Z: Zero-Side (`|A_0| ≥ Δ + 2 ∨ |B_k| ≥ Δ + 2`)
WLOG `|A_0| = Δ + z` with `z ≥ 2` (symmetric if `|B_k| ≥ Δ + 2`).
- By `seamB_xtop_heads`, `B_0[0] ≥ 2`, so `countGe B_0 2 ≥ 1`.
- Since `(A_0.drop Δ, B_0) ∈ F'` has `|(A_0.drop Δ)| = z ≥ 2` and `countGe B_0 2 ≥ 1`:
  - `layerW F' 1 ≥ z + |B_0| - 1`, so `1 ∈ T` forces `z + |B_0| ≤ W_1 - Δ` and `c_1 ≥ 1` (since `|A_{c_1}| ≤ Δ < |A_0|`).
  - `layerW F' 2 ≥ z + countGe B_0 2 - 1`. If `W_2 = |A_0| + countGe B_0 2 - 1`, then `2 ∉ T` ⇒ `W_2 ≤ Δ + τ_2` ⇒ `ν ≥ τ_2 ≥ z`!
  - In general, by `seamB_global_red_pack_nu` on `(A_0, B_0)`: `2 * (w_tot + z - ν) + ex(A_0.drop X) ≤ 2 * w_tot + m` ⇒ **`2 * z + ex(A_0.drop X) ≤ 2 * ν + m`**!
- Meanwhile, every `h ∈ T_B3` (achieved at `(a_B, b_B)` at `x_B > x_top`, `c = 0`) satisfies `seamB_fitBdryBlue_zero_m_bound`, AND `W_h ≤ |A_0| - 1 = Δ + z - 1` whenever `countGe B_0 h = 0`!
- **Action item for next session**: Run a quick Python stress-test of `Branch TB3-Z` (`|A_0| = Δ + z ≥ Δ + 2`, both `def_1 = 0` and `def_1 ≥ 1`, `X ≥ 0`, `m ≥ 1`) using `seamB_global_red_pack_nu` (`2*z + ex(A_0.drop X) ≤ 2*ν + m`), `seamB_fitBdryBlue_zero_m_bound`, `W_D` (`seamB_xtop_dom_D`), and `1 ∈ T`, to lock down the exact 10-line closure inequality before coding Branch TB3-Z.

#### Branch TB3-N: Normal (`|A_0| ≤ Δ + 1` and `|B_k| ≤ Δ + 1`, `T_B3 ≠ ∅`)
Here `A_0` embeds in `intEdgesGraph G Ks` (`2*|A_0| + ex(A_0) ≤ 2*w_tot + m`, `|A_0| + a0_3 ≤ w_tot`, `3 ≤ A_0[0]`, `B_0[0] ≤ D - 1`, `ex(A_0) ≥ A_0[0] - 1 = D + 1 - B_0[0] ≥ 2`, `countGe B_0 D = 0`).

Let `T_B0 := {h ∈ T_bad | h is Blue-Fit-Boundary at c = 0}` (contains all of `T_B3`).
- **Sub-check for `2 ∈ T_bad`**:
  - `2 ∈ T_B` at `c = 0` is already inside `T_B0`.
  - `2 ∈ T_R` at `c₂ ≥ 1` is **IMPOSSIBLE** (proved above!).
  - **`2 ∈ T_R` at `c₂ = 0`** *(Open Micro-Corner #3)*: forces BOTH `A_0` and `B_0` to embed in `Ks` (`2*|A_0| + ex(A_0) ≤ 2*w + m`, `2*|B_0| + ex(B_0) ≤ 2*w + m`, `|A_0| + a0_3 ≤ w`, `|B_0| + y_3 ≤ w`). Close via `I_spec = {1} ∪ T_bad ∪ {D}` (verify in Python in 10 seconds before coding!).
  - `2 ∈ T_B` at `c₂ ≥ 1`: note `A_{c₂}` embeds in `Ks`, `|A_{c₂}| = countGe A_0 (c₂ + 1) ≤ a0_2`, `countGe B_{c₂} 2 = countGe B_0 (2 - c₂)`. Handle alongside `T_B0` (check in Python!).

Now for **all `h ∈ T_B0`** (`2 * h ≤ D + b*`), we have the **Unconditional Nuclear Identity `(*)`** (Step 1814):
For **EVERY** `c_1 ∈ [0, k]`, **EVERY** `ν ≥ 0`, **EVERY** `def_1 ≥ 0`:
- By `seamB_global_blue_pack_nu` on `(A_{c_1}, B_{c_1})` (using `countGe (B_{c_1}.drop X) (h + c_1) = y_h` and `τ_{h + c_1} ≤ t_h`):
  `2 * (b1_1 - ν) + ∑_{h ∈ T_B0} (y_h - t_h) ≤ 2 * w_tot + m - ∑_{j ∉ T_B0 + c_1} (b1_j - τ_j)_+`.
- Combining with `W_1 - Δ = |A_{c_1}| + b1_1 - 1 - w_tot` and `2*(W_h - Δ - t_h) ≤ y_h - t_h` (`seamB_fitBdryBlue_zero_m_bound`):
  **`2*(W_1 - Δ - ν) + 2*∑_{h ∈ T_B0} (W_h - Δ - t_h) ≤ 2*|A_{c_1}| + m - 2 - ∑_{j ∉ T_B0 + c_1} (b1_j - τ_j)_+`**
  (and with Lemma A `K*\U` on `(A_{c_1}, B_{c_1})`, the RHS sharpens to **`|A_{c_1}| + m - 1 - ∑_{j ∉ T_B0 + c_1} (b1_j - τ_j)_+`**!).

Now split on `W_D` via **`seamB_xtop_dom_D`** at `c = 0 < k` (note Case 2 `0 < c` is impossible at `c = 0`!):

1. **Subcase D1 (`u ≥ 2, v ≥ 2, u + v = D + 1`, `W_D ≤ countGe A_0 u + countGe B_0 v - 1`) — VERIFIED GREEN (Step 1843)!**
   - `ex(A_0) ≥ max(2, (u - 1) * a_u)`, `2*a0 + ex(A_0) ≤ 2*w + m`, and `a0 + ex(A_0) ≤ w` (from `3 ∈ T_B3` + `seamB_fitBdryBlue_zero_m_bound` with `ex(A_0)`).
   - For `v = D - 1` (`u = 2`): `y_{D - 1} = countGe B_1 D ≤ sumMax` via **Lemma C** (`htau_ub`!).
   - For `u ≥ 3` (`v ≤ D - 2`): **Lemma B** (`seamB_head_ge_u_blue_pack_tau`) gives `2*(y_1 - t_u) + (y_2 - t_u) + r*(y_3 - t_u) ≤ 2*w + m` with `t_u ≤ t_3`, and `y_h ≤ (2*w + 1 + b*)/(h + 1)` (NO `+ t_3`!).
   - Step 1843 exhaustive Python check (`def_1 = 0`, `D = 5, 6, 7, 8, 10`): `worst = -6, -10, -10, -6, 0`, all **`≤ 2 * Bonus`**!
   - *(Also check `def_1 ≥ 1` in Subcase D1: by `seamB_def1_pos_both_fit`, BOTH sides fit in `K*`, which is even tighter — verified `worst = 0 ≤ Bonus` for `c_1 = 0` in Step 1725!)*

2. **Subcase D2 (`u = 1` at `c = 0`, `W_D ≤ |A_0| - 1`) — VERIFIED GREEN FOR ALL `D ≥ 6` (Step 1823), 1 TINY `D = 5` FIX!**
   - Use `I_spec := {1} ∪ T_B0 ∪ {h ∈ Icc (h_hi + 1) D | W_h < Δ + t_h}` (includes `[b0_head + 1, D]`, where `y_h = 0` gives `-(s + 1)` each, and `[h_hi + 1, b0_head]`, where `y_h = Y_mid` consumes `q_mid * Y_mid` of Lemma A's budget!).
   - Apply **Lemma A (`K*\U`)** on BOTH `(A_0, B_0)` AND the `W_D` achiever `(a_D, b_D)` at `x_D = x_top + shift` (`shift ≥ 1`, `1 ≤ y_D ≤ shift`):
     - Since `B_0[0] ≤ D - 1`, all `y_D` entries `≥ D` of `b_D` lie strictly before `B_0`, so `countGe (b_D.drop X) h ≥ y_h + y_D` for all `h ∈ [1, D - 1]`.
     - Thus `pack_A0 + (D + 1) * y_D - t_D ≤ 2*w + 2 - a0 + shift`, forcing `shift - y_D ≥ max(0, pack_A0 + D - (2*w + 2 - a0))` (`extra_drop`), so `W_D - Δ ≤ -(s + 1 + extra_drop)`!
   - Step 1823 exhaustive Python check (`w = 30`):
     - `D = 6`: `margin = -2`
     - `D = 7`: `margin = -1`
     - `D = 8`: `margin = -3`
     - `D = 9`: `margin = -9`
     - `D = 10`: `margin = -12`
     - `D = 11`: `margin = -15`
     - `D = 12`: `margin = -21`
   - **OPEN MICRO-CORNER #1 (`D = 5` in Subcase D2)**:
     - Step 1823 got `worst = 2` vs `bonus = 1` (`margin = +1`) at `(b0_head = 4, h_hi = 3, a0 = 27, Y = 6, Y_mid = 4, s = 3, extra_drop = 0)`.
     - **Immediate fix to verify**: In that exact configuration, `b0_head = 4 = D - 1`, so `Y_mid = y_4 = countGe B_0 (D - 1) = countGe B_1 D ≤ sumMax = max(1, b*) = 1` (by **Lemma C / `htau_ub`**!), NOT `4`!! Capping `Y_mid ≤ sumMax = 1` drops the `D = 5` objective by `3` (from `+2` to **`-1 ≤ 1 = Bonus`**)!
     - Also check `c_1 ≥ 1` and `m ≥ 2` for Subcase D2 in Python (quick 15-second check before coding).

3. **Subcase D3 (`V ≤ k`, `W_D ≤ countGe B_k V - 1`) — OPEN MICRO-CORNER #2 (`V = 1`)**:
   - **`V ≥ 2`**: `countGe B_k V ≤ countGe B_k 2`. By `seamB_global_blue_pack_nu` on `(A_k, B_k)` (using `countGe (B_k.drop X) (h + k) = y_h` and `τ_{h + k} ≤ t_h`):
     `3 * countGe (B_k.drop X) 2 - 2*ν - t_2 + ∑_{h ∈ T_B0} (y_h - t_h) ≤ 2*w_tot + m`.
   - **`V = 1`** (`W_D ≤ |B_k| - 1`):
     - Step 1812–1813 noted that `V = 1` requires `W_D` to be achieved at some `(x_D, c = k, u = D, v = 1)` with `(n.drop x_D)[0] = D + k` and `(m.drop (d - x_D))[0] ≤ k` (otherwise `(x_D, c = 0)` would be in `F` with head `D + k > D`, impossible!).
     - Step 1833 showed that `seamB_global_blue_pack_nu` on `(A_k, B_k)` alone only gives `2*(W_D - Δ) + 2*∑_{h ∈ T_B0}(W_h - Δ - t_h) ≤ 2*ν + m - 2`, which leaves `+2*(W_1 - Δ) + m - 2` when combined with `2*(W_1 - Δ - ν)`.
     - **How to close `V = 1`**: Note that at `x_D` (`(x_D, c = k)` has `a_D[0] = D`), **`seamB_global_blue_pack_headD`** (`Regime3Pack.lean:717`!) applies to `(a_D, b_D)` giving **`2 * |b_D.drop X| + ex(b_D.drop X) ≤ 2*w_tot + m`** (ZERO `-ν`!!), AND since `u = D, v = 1` at `c = k`, `x_D < x_top` (so `b_D = m.drop (d - x_D)` is a **DROP** of `B_k`? Wait: `d - x_D > d - x_top`, so `b_D = B_k.drop (x_top - x_D)` and `a_D` has `r = x_top - x_D` extra entries `≥ D + k` before `A_0`!), so `W_D = countGe a_D D + |b_D| - 1 ≤ r + (|B_k| - r) - 1 = |B_k| - 1` — AND even better, **`b_D` has `b_D[0] ≤ k`**, which means EVERY entry of `B_k` of size `≥ k + 1` (i.e. ALL of `B_0 = dropSeqIter B_k k`, length `y_1`!) MUST sit in the dropped prefix of length `r = x_top - x_D`! Therefore **`r ≥ y_1`**, AND `countGe a_D D ≤ r` (with `countGe a_D D ≤ sumMax` by **Lemma C / `htau_ub`** since `b_D` has `b_D[0] ≥ 2`? Wait: if `b_D[0] = 1` then `countGe a_D D` is bounded by `seamB_partial_dom_kills_top_star_red`!).
     - Even simpler: since `b_D[0] ≤ k`, **`|b_D| ≤ |B_k| - y_1`** (because all `y_1` entries `≥ k + 1` of `B_k` are NOT in `b_D`!), and `countGe a_D D ≤ sumMax` (when `b_D[0] ≥ 2`), so **`W_D = countGe a_D D + |b_D| - 1 ≤ sumMax + |B_k| - y_1 - 1`**!
     - **Verify this `V = 1` bound in Python** at the start of the next session before coding `Regime3TB3.lean`!

---

## 6. Exact Checklist for the Next Session (In Order)

1. **Quick 5-minute Python Verification of the 4 Micro-Corners** (do NOT spin; verify each in one script):
   - Subcase S1 (`T_bad = ∅, def_1 ≥ 1`): confirm the exact `I_spec` / Abel inequality for arbitrary `x_1`, `X ≥ 0`, `m ≥ 1`.
   - Subcase S3 (`T_bad = {2}, def_1 ≥ 1`) & `x_2 ≠ x_top` in Subcase S2 (`def_1 = 0, T_bad = {2}`).
   - `Branch TB3-Z` (`|A_0| ≥ Δ + 2`), `2 ∈ T_R` at `c_2 = 0` (`TB3-N`), `D = 5` in Subcase D2 (with `Y_mid ≤ sumMax = 1`), and `V = 1` in Subcase D3 (with `|b_D| ≤ |B_k| - y_1`).
2. **Write & build `Erdos561/Gap2CaseIKPosSeamBRegime3Small.lean`** (~500–700 lines, 0 `sorry`, build `.olean`).
3. **Write & build `Erdos561/Gap2CaseIKPosSeamBRegime3TB3.lean`** (~600–800 lines, or split into `TB3Aux` + `TB3` if > 800 lines, 0 `sorry`, build `.olean`).
4. **Write & build `Erdos561/Gap2CaseIKPosSeamB.lean`** (~250 lines, exports `seamB_close`, 0 `sorry`, build `.olean`).
5. **Wire `seamB_close` into `Erdos561/Gap2CaseIKPos.lean`**:
   - Add `import Erdos561.Gap2CaseIKPosSeamB` at top of `Gap2CaseIKPos.lean`.
   - Replace line 330 (`· left; sorry`) with `· left; exact seamB_close ...` (passing `htau_ub` from line 326 as well!).
6. **Final Verification**:
   ```bash
   source /Users/root1/Code/Mathwork/.tools/env && cd /Users/root1/Code/Mathwork/erdos-561
   lake build \
     Erdos561.Gap2CaseIKPosSeamBPack \
     Erdos561.Gap2CaseIKPosSeamBBase \
     Erdos561.Gap2CaseIKPosSeamBGrid \
     Erdos561.Gap2CaseIKPosSeamBRegime2Sub2 \
     Erdos561.Gap2CaseIKPosSeamBRegime2BF \
     Erdos561.Gap2CaseIKPosSeamBRegime2 \
     Erdos561.Gap2CaseIKPosSeamBRegime2M3 \
     Erdos561.Gap2CaseIKPosSeamBRegime3Base \
     Erdos561.Gap2CaseIKPosSeamBRegime3Pack \
     Erdos561.Gap2CaseIKPosSeamBRegime3Aux \
     Erdos561.Gap2CaseIKPosSeamBRegime3Small \
     Erdos561.Gap2CaseIKPosSeamBRegime3TB3 \
     Erdos561.Gap2CaseIKPosSeamB \
     Erdos561.Gap2CaseIKPos
   ```
   ```bash
   source /Users/root1/Code/Mathwork/.tools/env && cd /Users/root1/Code/Mathwork/erdos-561
   printf 'import Erdos561.Gap2CaseIKPos\n#print axioms Erdos561.gap2_caseI_shift_or_caseII\n' | lake env lean --stdin
   ```
   ```bash
   grep -rn "sorry\|admit\|axiom " /Users/root1/Code/Mathwork/erdos-561/Erdos561/Gap2CaseIKPosSeamB*.lean /Users/root1/Code/Mathwork/erdos-561/Erdos561/Gap2CaseIKPos.lean
   ```
   Confirm exit code 0, zero warnings/errors, zero `sorry`/`admit`/custom axioms, and `#print axioms` prints ONLY `propext`, `Classical.choice`, `Quot.sound`.
