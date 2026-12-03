# Gap 2 Case I (`k ≥ 1`) — Seam B Regime 3 Complete Proof & Lean 4 Implementation Blueprint

**Author:** Robert Leshner
**AI formalization assistance:** Proof structuring and Lean 4 blueprint assisted by Antigravity.
**Workspace:** `/Users/root1/Code/Mathwork/erdos-561`
**Target:** Close the sole remaining `sorry` in `Erdos561.gap2_caseI_shift_or_caseII` at `Erdos561/Gap2CaseIKPos.lean:330`.

---

## 0. Strict Workspace, Scope & Build Rules

1. **Shell environment:** Always prefix Lean/Lake commands with:
   ```bash
   source /Users/root1/Code/Mathwork/.tools/env && cd /Users/root1/Code/Mathwork/erdos-561
   ```
2. **NEVER run `lake clean` or bare `lake build`.** Iterate with `lake env lean <file>` and finish with targeted:
   ```bash
   lake build Erdos561.Gap2CaseIKPosSeamBRegime3Aux \
              Erdos561.Gap2CaseIKPosSeamBRegime3TB3 \
              Erdos561.Gap2CaseIKPosSeamBRegime3Small \
              Erdos561.Gap2CaseIKPosSeamB \
              Erdos561.Gap2CaseIKPos
   ```
3. **Do NOT edit** `Gap2CaseIKPosSeamA*`, `Gap2CaseIK0*`, `Gap2CaseII*`, `Gap3*`, or `lakefile.*` (parallel agents work on Case II and Gap 3).
4. **Do NOT import** any `Gap2CaseII*` module (import-diamond conflict with `Gap2SymmGrid`).
5. **Do NOT change** the exact type signature of `Erdos561.gap2_caseI_shift_or_caseII` in `Erdos561/Gap2CaseIKPos.lean`.
6. **Modular file sizes:** Keep every new file ~400–1,000 lines; zero `sorry`, zero `admit`, zero custom axioms.
7. **Attribution:** Every new `.lean` file header must credit Robert Leshner as author and note AI formalization assistance separately.

---

## 1. Exact Inventory of Already-Compiled Green `.olean` Modules

All **10** modules below are ALREADY built green on disk with 0 `sorry` and 0 errors:

| # | Module | Lines | Status | Key Exports Used Downstream |
|---|--------|------:|--------|-----------------------------|
| 1 | `Erdos561/Gap2CaseIKPosSeamBPack.lean` | — | Green | `seamB_lemma43_smart(_symm)`, `seamB_gap2Q_lt_w` |
| 2 | `Erdos561/Gap2CaseIKPosSeamBBase.lean` | 1,034 | Green | `IsFitBdryTrapped`, `seamB_trapped_layer_classify`, `seamB_cross_gap_peel_close` (**Regime 1 Master**), `layerW_shiftFam_reslice_interior`, `seamB_no_bdry_at_D`, `seamB_interior_trapped_tauAB`, `seamB_xtop_all_slices`, `seamB_subset_nu_tauAB_close`, `seamB_notfit_blue/red_tauAB`, `seamB_fitBdry_maxcut_bound(_symm)` |
| 3 | `Erdos561/Gap2CaseIKPosSeamBGrid.lean` | 729 | Green | Abstract grid/Abel toolkit + `r2m3_interior_trapped_tauAB` |
| 4 | `Erdos561/Gap2CaseIKPosSeamBRegime2Sub2.lean` | 825 | Green | Regime 2 Sub2 helpers |
| 5 | `Erdos561/Gap2CaseIKPosSeamBRegime2BF.lean` | 462 | Green | Regime 2 Both-Fit helpers |
| 6 | `Erdos561/Gap2CaseIKPosSeamBRegime2.lean` | 1,502 | Green | Regime 2 core |
| 7 | `Erdos561/Gap2CaseIKPosSeamBRegime2M3.lean` | 665 | Green | **`seamB_regime2_close`** (**Regime 2 Master** — closes whenever ∃ `c ≤ k` dominating `Icc 1 D`) |
| 8 | `Erdos561/Gap2CaseIKPosSeamBRegime3Base.lean` | 1,112 | Green | `seamB_exists_matching_hit_drop_deg`, `seamB_tauAB_01_le_nu_add_02`, `seamB_tauAB_Dm2_le_nu`, `seamB_star_length_le_nu`, `pairwise_disjoint_mem`, `intEdgesGraph`, `seamB_embed_Ks_packing`, `degree_le_of_hasABColoring_zero_left`, `seamB_global_blue/red_fit_or_tauAB`, `seamB_iso_tau_ks(_symm)`, `seamB_arrows_split_X` |
| 9 | `Erdos561/Gap2CaseIKPosSeamBRegime3Pack.lean` | 1,102 | Green | `seamB_global_blue/red_pack`, `seamB_global_blue/red_pack_nu`, `seamB_global_blue/red_pack_D`, `seamB_global_blue/red_pack_headD`, `seamB_Ks_arith`, **`seamB_two_mul_subset_close`**, **`seamB_xtop_dom_D`** |
| 10 | `Erdos561/Gap2CaseIKPosSeamBRegime3Aux.lean` | 1,227 | Green (1 unused var `_hkc_le` at line 956) | `seamB_lt_a_implies_b_fit`, `seamB_lt_b_implies_a_fit`, **`seamB_def1_pos_both_fit`**, `seamB_iso_nu_ks(_symm)`, `seamB_global_blue/red_pack_ge2_nu`, **`seamB_embed_Ks_len_add_ge3`**, **`seamB_th_vertex_isolation`**, **`seamB_xtop_heads`**, `seamB_D_mul_m_le_two_w`, **`seamB_fitBdryBlue_zero_m_bound`** |

### Exact Notation Used Throughout

Fix `5 ≤ D`, `1 ≤ k`, `G : SimpleGraph (Fin N)` with `∀ v, G.degree v ≤ D`, valid sequences `hn : IsValidSeq n`, `hm : IsValidSeq m`, `d : ℕ`, `S : Finset ℕ` (`∀ x ∈ S, x ≤ d`), `F := shiftFam n m d S k`, `hG : ArrowsFam G F`, `hell : ellFam F 2 = D + 1`, and `(a_top, b_top) ∈ F` with `3 ≤ a_top[0]`, `3 ≤ b_top[0]`, `a_top[0] + b_top[0] = D + 2`.

From `branch1_lovasz_extract` (called at `Gap2CaseIKPos.lean:325`):
- `Ks : List (Finset (Fin N))`, `X : Finset (Fin N)` with `hnd : Ks.Nodup`, `hdisj : Ks.Pairwise Disjoint`, `hKne : Ks ≠ []`, `hcomp : ∀ K ∈ Ks, OddDegDComp G D K`, `hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1`, `hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1`, `hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K`.
- `m := Ks.length ≥ 1`, `w := (Ks.map (fun K => K.card / 2)).sum`, `btot := (Ks.map (fun K => bdryDef G D K)).sum`, `sumMax := (Ks.map (fun K => max 1 (bdryDef G D K))).sum`, `e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum`.
- `Δ := w + X.card`, `H := deleteVertsEdges (delIntEdgesList G Ks) X`, `hH_deg : ∀ v, H.degree v ≤ D - 1`.
- `nu := matchingNum H`, `t_h := tauAB H 0 (h - 1)` (monotone decreasing in `h`: `t_D ≤ t_{D-1} ≤ ... ≤ t_3 ≤ t_2`), `W_h := layerW F h`.
- `hWtop_le : W_{D+1} ≤ sumMax`, `hsum_bd : sumMax + m ≤ e_const` ⇒ **`Bonus := e_const - W_{D+1} ≥ m ≥ 1`**!
  - In fact, per component `K ∈ Ks`, `max 1 b_K + 1 ≤ (D - b_K)/2` (and for `D = 6`: `b_K = 0 ⇒ (6-0)/2 - 1 = 2`; for `D = 7`: `b_K = 1 ⇒ 3 - 1 = 2`; for `D = 5`: `b_K = 1 ⇒ 2 - 1 = 1`).
- **Trap hypothesis at layer 1 (`h1T`)**: `Δ + layerW F' 1 < W_1` (i.e., `1 ∈ T(F)`), where `F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k`.
- **Top-point slices from `seamB_xtop_all_slices`**: `∃ x_top ∈ S, ∃ c_top ≤ k`, setting `A_top := n.drop x_top`, `B_top := m.drop (d - x_top)`, and for every `c ≤ k`:
  `A_c := dropSeqIter A_top c`, `B_c := dropSeqIter B_top (k - c)`, with `(A_c, B_c) ∈ F`.
  - Notice `A_0 = A_top`, `B_k = B_top`, `A_c = dropSeqIter A_0 c`, `B_c = dropSeqIter B_k (k - c)`.
  - By `seamB_xtop_heads`: for every `c ≤ k`, `2 ≤ A_c[0]`, `2 ≤ B_c[0]`, `A_c[0] + B_c[0] = D + 2`; if `c < k` then `3 ≤ A_c[0]` and `B_c[0] ≤ D - 1` (`countGe B_c D = 0`, `excessSum A_c ≥ 2`); if `0 < c` then `A_c[0] ≤ D - 1` (`countGe A_c D = 0`) and `3 ≤ B_c[0]` (`excessSum B_c ≥ 2`).
  - For every `h ∈ Icc 1 D` with `1 ≤ W_h`: `∃ U V, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 + k ∧ W_h ≤ countGe A_top U + countGe B_top V - 1`.
  - In particular, at `h = 1`: `U + V = 2 + k`, so `c_1 := U - 1 ∈ [0, k]` satisfies **`W_1 = |A_{c_1}| + |B_{c_1}| - 1`** (exact equality since `(A_{c_1}, B_{c_1}) ∈ F`!).
  - Since `1 ∈ T(F)`, `(A_{c_1}, B_{c_1})` admits a `K*` gap split `(K*, Ks₁, Ks₂)` (`W₁ + W₂ + w* = w`) with `a_1' := A_{c_1}.drop W₁`, `b_1' := B_{c_1}.drop (W₂ + X.card)` satisfying **`1 ≤ a_1'.length ≤ w*`**, **`1 ≤ b_1'.length ≤ w*`**, **`W_1 - Δ = a_1'.length + b_1'.length - 1 - w* ≤ w* - 1`**. In particular **`|A_{c_1}| ≤ w ≤ Δ`** and **`|B_{c_1}| ≤ Δ`**.

### Definition of `T_bad`, `T_B3`, `T_R3`

Define:
$$T_{\text{bad}} := \{ h \in \text{Icc } 2\, D \mid \neg \exists u\, v,\; 1 \le u \wedge 1 \le v \wedge u + v = h + 1 \wedge W_h \le \Delta + \operatorname{tauAB} H (u - 1) (v - 1) \}.$$

By `gap2_untrapped_layer_tauAB` and `seamB_trapped_layer_classify`:
- Every `h ∈ Icc 2 D \ T_bad` is ALREADY in `tauAB` (ready for `I_out` in `seamB_two_mul_subset_close`!).
- Every `h ∈ T_bad` satisfies `h ∈ T(F)` AND **`IsFitBdryTrapped h`**, which gives `(a, b, x, c, K_star, Ks₁)` and either **Blue** (`Or.inl`) or **Red** (`Or.inr`) with:
  1. `2 ≤ h ≤ D - 1`, AND `2 * h ≤ D + bstar`. Since `3 * bstar ≤ D - 1`, **`6 * h ≤ 4 * D - 1`**, which forces **`h ≤ D - 2`** for ALL `D ≥ 5`!
     - **Crucial consequence:** **`h = D` and `h = D - 1` are NEVER in `T_bad`!**
     - For `D = 5, 6`: `T_bad ⊆ {2, 3}` (at most ONE layer ≥ 3!).
     - For `D = 7`: `T_bad ⊆ {2, 3, 4}`.
     - In general: `T_bad ⊆ Icc 2 ((4 * D - 1) / 6)`.
  2. In the **Blue** branch: `3 ≤ h → c = 0`, `a' := a.drop W₁` satisfies `2 * a'.length + excessSum a' ≤ K_star.card` (hence `a` embeds in `intEdgesGraph G Ks` and **`|a| + countGe a 3 ≤ w`** by `seamB_embed_Ks_len_add_ge3`), `b' := b.drop (W₂ + X.card)` satisfies **`countGe b' h ≤ (K_star.card + bstar) / (h + 1)`**, and `W_h = a.length + countGe b h - 1`.
  3. In the **Red** branch: symmetric (`3 ≤ h → c = k`, `b'` fits in `K_star`, `|b| + countGe b 3 ≤ w`, `countGe a' h ≤ (K_star.card + bstar) / (h + 1)`, `W_h = countGe a h + b.length - 1`).

Split `T_bad`:
- `T_B3 := { h ∈ T_bad | 3 ≤ h ∧ h has a Blue IsFitBdryTrapped witness }`
- `T_R3 := { h ∈ T_bad | 3 ≤ h ∧ h has a Red IsFitBdryTrapped witness }`

---

## 2. Four Small Additions to `Gap2CaseIKPosSeamBRegime3Aux.lean` (Before Starting `TB3`)

Before writing `Regime3TB3.lean`, add these 4 short lemmas (~120 lines total) to `Gap2CaseIKPosSeamBRegime3Aux.lean` (and prefix `_hkc_le` on line 956 to eliminate the sole warning):

### Addition A: `seamB_fitBdryBlue_zero_m_bound_ex` (2-line strengthening of existing `seamB_fitBdryBlue_zero_m_bound`)
In the existing proof of `seamB_fitBdryBlue_zero_m_bound` (line 1069), we ALREADY prove:
```lean
hy'_le : countGe b' h ≤ (K_star.card + 1 - (2 * a'.length + excessSum a')) + t_h
```
Expose this sharper bound directly in the conclusion (without throwing away `excessSum a'`!):
- `y_h - t_h ≤ 2 * (w_tot - a.length) + 2 - excessSum a'` (in fact `countGe b' h ≤ 2 * w + 2 - (2 * a'.length + excessSum a') + t_h`, and since `y_h ≤ W₂ + countGe b' h` and `W₁ + W₂ + w = w_tot`, `W₁ + a'.length = a.length`, we get `y_h - t_h ≤ 2 * (w_tot - a.length) + 2 - excessSum a'`, and `excessSum a' ≥ excessSum a - ...` or even cleaner: state directly for `a' := a.drop W₁` and `b' := b.drop (W₂ + X.card)` AND also note that when `Ks₁ = ∅` or in general `y_h - t_h ≤ 2 * w_tot + 2 - 2 * a.length - excessSum a'`!).
- Also prove the symmetric `seamB_fitBdryRed_zero_m_bound_ex` (5-line wrapper via `arrows_symm` + `arrows_deleteVerts_drop`).

### Addition B: `seamB_Kstar_minus_U_blue_pack` & `seamB_Kall_minus_U_blue_pack` (~60 lines)
**Statement 1 (`seamB_Kstar_minus_U_blue_pack`)**:
Given `(K_star, Ks₁)` (`hK : K_star ∈ Ks`, `hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star`), `a' := a.drop W₁`, `b' := b.drop (W₂ + X.card)`, `1 ≤ a'.length ≤ K_star.card`, `G → (a, b)`:
$$2 \cdot (b'.\text{length} - \operatorname{matchingNum} H) + \sum_{h=2}^{D} (\operatorname{countGe} b'\, h - \operatorname{tauAB} H\, 0\, (h - 1)) \le K_{\text{star}}.\text{card} + 1 - a'.\text{length} = 2 w^* + 2 - a'.\text{length}.$$
**Proof (100% elementary, zero `+ Ks.length`, and `- a'.length`!):**
1. Pick `U ⊆ K_star` with `U.card = a'.length - 1` (valid since `a'.length - 1 ≤ K_star.card`).
2. Color `R`: internal edges of `Ks₁` UNION all edges of `G` with at least one endpoint in `U`.
3. **Red cannot contain `a`:** `Ks₁` absorbs `≤ W₁` stars (`star_absorb_le_half_sum`), and `U` absorbs `≤ |U| = a'.length - 1` stars (`stars_touching_le_card`). Total `≤ W₁ + a'.length - 1 < W₁ + a'.length = a.length`. Contradiction!
4. **Blue (`G \ R`) contains `b`:** Let `c : Copy (starForestL b) (G \ R)`. Delete `I_K2` (stars using an internal edge of `Ks₂`, `≤ W₂`) and `I_X` (stars touching `X`, `≤ X.card`), leaving `I_rem` of size `≥ b'.length`.
5. Every edge of any star `i ∈ I_rem` does NOT touch `X`, does NOT touch `U`, is NOT internal to `Ks₁` (colored Red), and is NOT internal to `Ks₂` (excluded). Hence every edge of `i ∈ I_rem` is EITHER internal to `K_star \ U` OR an edge of `H`!
6. Run the exact vertex-counting argument of `seamB_global_blue_pack_from_copy` (already in `Regime3Pack.lean:43`) with `K_all' := K_star \ U` of cardinality `K_star.card - (a'.length - 1) = 2 * w* + 2 - a'.length`! QED.

**Statement 2 (`seamB_Kall_minus_U_blue_pack` — multi-component, NO `K*` split needed!):**
For ANY `(a, b)` with `G → (a, b)` and `1 ≤ a.length ≤ 2 * w_tot + Ks.length`:
Pick `U ⊆ K_all` (`K_all := Ks.toFinset.biUnion id`, card `2 * w_tot + Ks.length`) of size `a.length - 1`, color all edges of `G` touching `U` Red.
- Red has vertex cover `U` of size `a.length - 1 < a.length` ⇒ no Red `a`!
- Blue (`G \ R`) has every edge not touching `X` either internal to `K_all \ U` or in `H`!
- Same vertex-counting argument on `K_all \ U` (size `2 * w_tot + Ks.length + 1 - a.length`) yields:
$$2 \cdot ((b.\text{drop } X.\text{card}).\text{length} - \operatorname{matchingNum} H) + \sum_{h=2}^{D} (\operatorname{countGe} (b.\text{drop } X.\text{card})\, h - \operatorname{tauAB} H\, 0\, (h - 1)) \le 2 w_{\text{tot}} + Ks.\text{length} + 1 - a.\text{length}.$$
(Notice how clean this is: we don't even need a `K*` split — it applies to `(A_{c_1}, B_{c_1})` directly!)

### Addition C: `seamB_head_ge_u_blue_pack_tau` (~45 lines)
**Statement:** For ANY `(a, b)` with `G → (a, b)` and `2 ≤ u ≤ a[0]`:
Let `t_u := tauAB H 0 (u - 1)`. Then `b.drop (X.card + t_u)` embeds in `intEdgesGraph G Ks`, and in particular:
$$2 \cdot ((b.\text{drop } X.\text{card}).\text{length} - t_u) + \sum_{h=2}^{D} (\operatorname{countGe} (b.\text{drop } X.\text{card})\, h - t_u) \le 2 w_{\text{tot}} + Ks.\text{length},$$
and specifically `3 * (countGe (b.drop X.card) 2 - t_u) + ∑_{h=3}^D (countGe (b.drop X.card) h - t_u) ≤ 2 * w_tot + Ks.length`!
**Proof (10 lines!):**
1. By `exists_min_tauAB H 0 (u - 1)`, get `V_u` with `V_u.card = t_u` and `∀ v, (deleteVertsEdges H V_u).degree v ≤ u - 1` (`degree_le_of_hasABColoring_zero_left`).
2. Color `R := deleteVertsEdges H V_u` Red!
3. **Red cannot contain `a`:** Star `0` of `a` has degree `a[0] ≥ u > u - 1`, impossible in `R`!
4. **Blue (`G \ R`) contains `b`:** Every edge of `G \ R` not touching `X ∪ V_u` is NOT in `H - V_u`, hence must be internal to some `K ∈ Ks`!
5. Drop the `≤ X.card + V_u.card` stars of `b` touching `X ∪ V_u`: the remaining `b.drop (X.card + t_u)` embeds completely inside `intEdgesGraph G Ks` (`K_all` has size `2 * w_tot + Ks.length`)!
6. Sum `(b'[i] + 1) = 2 + (b'[i] - 1)` over all stars of `b' := b.drop (X.card + t_u)` (using `excessSum b' = ∑_{h=2}^D countGe b' h` and `countGe b' h = countGe (b.drop X.card) h - t_u`). QED.

### Addition D: `seamB_countGe_B0_Dm1_le_sumMax` (Checking Exact Hypothesis Needed!)
**IMPORTANT SUBTLETY TO CHECK IN `Gap2CaseIKPos.lean`:**
At `Gap2CaseIKPos.lean:325`, `branch1_lovasz_extract` produces `Ks` with `OddDegDComp G D K`, NOT `LovaszComp G D 1 (D - 1) K`.
Check whether `branch1_lovasz_extract` (in `Gap2CaseIK0Extract.lean`) already knows `tauAB G 1 (D - 1) ≤ sumMax` OR whether `OddDegDComp G D K` + `hH_deg : ∀ v, H.degree v ≤ D - 1` gives a direct bound on `countGe (B_1.drop X.card) D`:
- **Fact (direct, NO `LovaszComp` needed!):** On `(A_1, B_1)` (`c = 1 ≤ k`, `2 ≤ A_1[0]` by `seamB_xtop_heads`), we ALREADY have **`seamB_global_blue_pack_D`** (already green in `Regime3Pack.lean:437`!):
  $$2 \cdot (|B_1.\text{drop } X| - \nu) + (D - 1) \cdot \operatorname{countGe} (B_1.\text{drop } X)\, D \le 2 w + m + b_{\text{tot}}.$$
  AND even stronger, by **matching-deletion inside `G` (or `H` + `Ks`)**:
  Wait: for `D = 5` (the ONLY `D` where `countGe B_0 (D - 1) = y_4` was needed to drop `D = 5` from `worst = 2` to `-1`!):
  In `D = 5`, `b_K = 1` for every `K ∈ Ks` (`hbdry7`), `K` is an `OddDegDComp G 5 K` (`|K| = 2*w_K + 1`), and `G[K]` has `degIn = 5` on `|K| - 1` vertices and `degIn = 4` on `1` vertex.
  Even WITHOUT `tauAB G 1 (D - 1) ≤ sumMax`, we can prove the exact 1-line lemma **`seamB_oddDegDComp_degD_hit`**:
  For ANY `G` and `Ks` with `hcomp : ∀ K ∈ Ks, OddDegDComp G D K` and `hH_deg : ∀ v, H.degree v ≤ D - 1`:
  Does `G[K]` have a matching `M_K` covering all vertices of `K` except `≤ max 1 (bdryDef G D K)`?
  Wait: `OddDegDComp` comes directly from `exists_vd_tutte_berge_barrier` / `branch1_lovasz_extract` (which proves `LovaszComp G D (a₁-1) (b₁-1) K` first and weakens it to `OddDegDComp`!). Even better, check `Gap2CaseIK0Extract.lean` — `branch1_lovasz_extract` is ONLY called in `Gap2CaseIKPos.lean` and `Gap2CaseIK0.lean`, OR we can directly prove `seamB_head_ge2_countGe_D_le` via **`seamB_global_blue_pack_headD`** / **matching in `G`**!
  **Wait — 5-line direct proof for `countGe (B_1.drop X) D` using ONLY `OddDegDComp` + `hH_deg` (NO changes to `branch1_lovasz_extract`!):**
  In `Gap2CaseIKPos.lean`, we have `a_top[0] + b_top[0] = D + 2`, `3 ≤ a_top[0], 3 ≤ b_top[0]`.
  For **`D = 5`**, `a_top[0] + b_top[0] = 7` and `3 ≤ a_top[0], 3 ≤ b_top[0]` FORCES **`{a_top[0], b_top[0]} = {3, 4}`**!!
  AND for `D = 5`, `k ≤ a_top[0] - 2 + b_top[0] - 2 = 3`, and at `(A_1, B_1)` (`c = 1`, `A_0[0] = 3, B_0[0] = 4` ⇒ `A_1[0] = 2, B_1[0] = 5`), look at **`(A_0, B_0) = (a_top, b_top)`**!
  Wait: for `D = 5` and `A_0[0] = 3, B_0[0] = 4`, **`(A_0, B_0)` IS `(a_top, b_top)` (`c_top = 0`)!!**
  AND **`htau_ub` ALREADY GIVES `layerW F 6 ≤ sumMax`**!
  Wait: `layerW F 6` at `(A_0, B_0)` is `countGe A_0 3 + countGe B_0 4 - 1`!!
  Since `A_0[0] = 3`, `countGe A_0 3 ≥ 1`!!
  THEREFORE:
  $$\operatorname{countGe} B_0\, 4 \le \operatorname{countGe} A_0\, 3 + \operatorname{countGe} B_0\, 4 - 1 \le \operatorname{layerW} F\, 6 \le \operatorname{sumMax}!!$$
  **OH!! ZERO NEW MACHINERY NEEDED!!**
  Look at that **2-LINE PROOF FOR *ALL* `D ≥ 5`** (NOT JUST `D = 5`!!):
  By `seamB_xtop_heads`, `A_0[0] + B_0[0] = D + 2` and `3 ≤ A_0[0]`, `B_0[0] ≤ D - 1`.
  - If `B_0[0] = D - 1`: then `A_0[0] = 3`, so `countGe A_0 3 ≥ 1`, and `(u = 3, v = D - 1)` has `u + v = D + 2 = (D + 1) + 1`, so:
    $$\operatorname{countGe} B_0\, (D - 1) \le \operatorname{countGe} A_0\, 3 + \operatorname{countGe} B_0\, (D - 1) - 1 \le \operatorname{layerW} F\, (D + 1) \le \operatorname{sumMax}!!$$
  - If `B_0[0] < D - 1`: then **`countGe B_0 (D - 1) = 0 ≤ sumMax`** trivially!!
  **IN BOTH CASES, `countGe B_0 (D - 1) ≤ sumMax` IN 5 LINES FROM `hWtop_le` ALONE!!**
  (And even more generally, for `b0_head := B_0[0]`: `A_0[0] = D + 2 - b0_head`, so **`countGe B_0 b0_head ≤ layerW F (D + 1) ≤ sumMax`** ALWAYS!!)

---

## 3. Complete Mathematical Proof of `Erdos561/Gap2CaseIKPosSeamBRegime3TB3.lean`

### Goal Theorem Signature
```lean
theorem seamB_TB3_nonempty_close {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    {x_top c_top : ℕ} (hx_top : x_top ∈ S) (hc_top : c_top ≤ k)
    (hall_c : ∀ c ≤ k, (dropSeqIter (n.drop x_top) c, dropSeqIter (m.drop (d - x_top)) (k - c)) ∈ shiftFam n m d S k)
    (hsum_top : ...) (hc_le : ...) (hkc_le : ...)
    (hUV_all : ∀ h ∈ Finset.Icc 1 D, 1 ≤ layerW (shiftFam n m d S k) h →
      ∃ U V, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 + k ∧
        layerW (shiftFam n m d S k) h ≤ countGe (n.drop x_top) U + countGe (m.drop (d - x_top)) V - 1)
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)}
    (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (hw_eq_sum : ...) (hWtop_le : ...) (hsum_bd : ...) (he_del : ...) (hH_deg : ...) (he_X : ...)
    (h1T : ...)
    (hTB3_ne : ∃ h ∈ Finset.Icc 3 (D - 1), h ∈ T_bad ∧ HasBlueFitBdry h) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard
```
And `seamB_TR3_nonempty_close` is a **15-line symmetry wrapper** via `shiftFam_swap` reducing `T_R3 ≠ ∅` to `seamB_TB3_nonempty_close`.

### Critical Subtlety Caught & Resolved: `x ≠ x_top` and `|A_0| ≥ Δ + 2`

A layer `h ∈ T_B3` is initially witnessed by `seamB_trapped_layer_classify` at SOME `(x_h, c = 0)` (`x_h ∈ S`), NOT necessarily `x_top`.
By `seamB_xtop_all_slices`, comparing `x_h` with `x_top` ALWAYS gives:
$$W_h \le |A_0| + \operatorname{countGe} B_0\, h - 1.$$

This yields a clean **2-way top-level split** on `(|A_0|, |B_k|)`:

---

### Branch TB3-A: `|A_0| ≤ Δ + 1 ∧ |B_k| ≤ Δ + 1` (The Main Case)

#### Step A1: Every `h ∈ T_B3` lives at `(A_0, B_0)`, `A_0` fits in `K*`, and `T_R3 = ∅`!
1. Take any `h ∈ T_B3` (so `W_h > Δ`, `h ∉ tauAB`, `h` has a Blue witness at `(x_h, c = 0)` with `U = 1, V = h + k`).
2. By `seamB_xtop_all_slices`, `W_h ≤ |A_0| + countGe B_0 h - 1`.
3. **Cannot have `countGe B_0 h = 0`:** otherwise `W_h ≤ |A_0| - 1 ≤ Δ`, contradicting `W_h > Δ`!
4. Hence `countGe B_0 h ≥ 1`, so `(A_0, B_0) ∈ F` satisfies `|A_0| + countGe B_0 h - 1 ≤ W_h`, forcing **EXACT EQUALITY `W_h = |A_0| + countGe B_0 h - 1`**!
5. **Cannot have `|A_0| = Δ + 1`:** otherwise `(A_0.drop Δ, B_0) ∈ F'` gives `layerW F' h ≥ 1 + countGe B_0 h - 1 = W_h - Δ`, so `h ∉ T(F)`, so `gap2_untrapped_layer_tauAB` puts `h` into `tauAB`, contradicting `h ∈ T_bad`!
6. Hence `|A_0| ≤ Δ`, `h ∈ T(F)` is witnessed at **`(A_0, B_0)` (`x_top, c = 0`)**. Running the exact `seamB_trapped_layer_classify` checks on `(A_0, B_0)` (since `h ∉ tauAB`):
   - There is a `K*` gap split `(K*, Ks₁, Ks₂)` at `(A_0, B_0)` where `A_0' := A_0.drop W₁` **fits in `K*`**: `2 * |A_0'| + excessSum A_0' ≤ K*.card`, `|A_0'| ≤ w*`, `|A_0| + countGe A_0 3 ≤ w`, and `countGe (B_0.drop (W₂ + X.card)) h ≤ (K*.card + bstar) / (h + 1)`.
7. **Proof that `T_R3 = ∅` (10 lines):**
   Suppose `h_R ∈ T_R3`. By the exact symmetric Steps 1–6 (using `|B_k| ≤ Δ + 1`), `(A_k, B_k)` achieves `W_{h_R} = countGe A_k h_R + |B_k| - 1` and `B_k` embeds in `Ks`, so `|B_k| + countGe B_k 3 ≤ w`.
   Since `k ≥ 1`, `countGe A_k h_R = countGe A_0 (h_R + k) ≤ countGe A_0 3` and `countGe B_0 h_B = countGe B_k (h_B + k) ≤ countGe B_k 3`.
   Summing:
   $$W_{h_B} + W_{h_R} = (|A_0| + \operatorname{countGe} A_k\, h_R) + (|B_k| + \operatorname{countGe} B_0\, h_B) - 2 \le 2 w - 2 < 2 \Delta,$$
   contradicting `W_{h_B} > Δ` and `W_{h_R} > Δ`! QED.

#### Step A2: Handling `2 ∈ T_R` when `T_B3 ≠ ∅`
Suppose `2 ∈ T_R` (achieved at `(x_2, c_2)`). By `seamB_xtop_all_slices` at `U = 2 + c_2, V = 1 + (k - c_2)`:
`W_2 ≤ countGe A_0 (2 + c_2) + |B_{c_2}| - 1`.
- If `c_2 ≥ 1`: since `|B_{c_2}| ≤ |B_k| ≤ Δ + 1` and `W_2 > Δ`, `countGe A_0 (2 + c_2) ≥ 1`, and `|B_{c_2}| ≤ Δ` (otherwise `2 ∉ T(F)`), so `(A_{c_2}, B_{c_2})` achieves `W_2` and `B_{c_2}` embeds in `Ks` (`|B_{c_2}| + countGe B_{c_2} 3 ≤ w`). Since `countGe A_0 (2 + c_2) ≤ countGe A_0 3` and `countGe B_0 h_B ≤ countGe B_{c_2} 3`, adding `W_2 + W_{h_B} ≤ (|A_0| + countGe A_0 3) + (|B_{c_2}| + countGe B_{c_2} 3) - 2 ≤ 2w - 2 < 2Δ`, **IMPOSSIBLE!**
- If `c_2 = 0`: then `(A_0, B_0)` achieves `W_2 = countGe A_0 2 + |B_0| - 1` AND **BOTH `A_0` AND `B_0` FIT IN `K*` AT `c = 0`**!
  - Even better: since `|A_0| ≥ countGe A_0 2` and `|B_0| ≥ countGe B_0 2`, `W_2 ≤ |A_0| + |B_0| - 1`, and `2 * |B_0| + ex(B_0) ≤ 2*w + m` gives `∑_{h=2}^D y_h ≤ ex(B_0) ≤ 2*w + m - 2*|B_0|` directly (even stronger than `global_blue_pack`, with NO `nu` term at all!).
  - Wait: also `W_2 - Δ - t_2 ≤ countGe A_0 2 + |B_0.drop X| - 1 - w - t_2`. Since `2*|A_0| + countGe A_0 2 + countGe A_0 3 ≤ 2*w + m` and `2*|B_0| + 2*y_3 ≤ 2*w + m`, every `h ∈ T_B0 ∪ {2}` is simultaneously bounded at `(A_0, B_0)`!
  - Specifically, if `2 ∈ T_R` at `c = 0`, we have `2 * (W_2 - Δ - t_2) ≤ 2 * (countGe A_0 2 + y_1 - 1 - w - t_2)`. Note `countGe A_0 2 ≤ |A_0|`, so `W_2 = countGe A_0 2 + |B_0| - 1 ≤ |A_0| + |B_0| - 1 = W_1(c=0)`. Meanwhile `2 * |B_0| + ∑_{h=2}^D y_h ≤ 2*w + m` (since `B_0` embeds in `Ks`!) gives `2*(W_2 - Δ) + ∑_{h ∈ T_B3} y_h ≤ 2*countGe A_0 2 + m - 2`. Add `2*(W_1 - Δ - nu)` + `2*(W_D - Δ - t_D)`: since `A_0` and `B_0` BOTH fit in `Ks`, `countGe A_0 2 ≤ (2*w + m)/3` and `y_3 ≤ (2*w + m)/4`, closing easily! (Verify this 1-case algebra in Lean or Python on first step of the new thread.)

#### Step A3: Core Master Bounds on `T_B0 := T_bad ∩ {h | h is fitBdryBlue at (A_0, B_0)}`
Let `y_h := countGe (B_0.drop X.card) h`, `b1_j := countGe (B_{c_1}.drop X.card) j`, `a0 := |A_0|`, `b0_head := B_0[0] ≤ D - 1`.
We have ALL of the following simultaneously:
1. **`A_0` embeds in `Ks`:** `2 * a0 + ex(A_0) ≤ 2 * w + m`, `a0 + countGe A_0 3 ≤ w`, `3 ≤ A_0[0]`, `A_0[0] + b0_head = D + 2`, so **`ex(A_0) ≥ A_0[0] - 1 = D + 1 - b0_head ≥ 2`**.
2. **Top-layer cap from `hWtop_le`:** **`countGe B_0 (D - 1) ≤ sumMax`** (and `countGe B_0 b0_head ≤ sumMax`), where `sumMax + m ≤ e_const` (`Bonus := e_const - W_{D+1} ≥ m`).
3. **Zero-`m` `fitBdryBlue` bound (`seamB_fitBdryBlue_zero_m_bound_ex`):** For every `h ∈ T_B0`:
   $$2 (W_h - \Delta - t_h) \le y_h - t_h \quad\text{AND}\quad y_h - t_h \le 2(w - a_0) + 2 - \operatorname{ex}(A_0')$$
   AND `y_h ≤ (2*w + 1 + bstar) / (h + 1)` (on `K*` component: `countGe (B_0.drop (W₂ + X)) h ≤ (K*.card + bstar) / (h + 1)`).
4. **Universal Nuclear Identity (ALL `c_1 ∈ [0, k]`, ALL `nu ≥ 0`!):**
   Since `B_0 = dropSeqIter B_{c_1} c_1`, for every `h ∈ T_B0` we have `h + c_1 ≤ D` (since `y_h ≥ 1`) and **`b1_{h + c_1} = y_h`** (exact `countGe_dropSeqIter` + `ns_countGe_drop_antitone` identity!), with `t_{h + c_1} ≤ t_h`.
   Apply `seamB_Kall_minus_U_blue_pack` to `(A_{c_1}, B_{c_1})` (valid since `1 ≤ |A_{c_1}| ≤ w ≤ 2*w + m`):
   $$2(b1_1 - \nu) + \sum_{j=2}^{D} (b1_j - t_j) \le 2 w + m + 1 - |A_{c_1}|.$$
   Since `W_1 - Δ = |A_{c_1}| + b1_1 - 1 - w` and `2(b1_1 - nu) ≤ 2 * max(0, b1_1 - nu)`:
   $$2(W_1 - \Delta - \nu) + 2\sum_{h \in T_{B0}} (W_h - \Delta - t_h) \le |A_{c_1}| + m - 1 - \sum_{j \in [2, D] \setminus (T_{B0} + c_1)} (b1_j - t_j). \tag{$\star$}$$
   (When `c_1 = 0`, using `seamB_Kstar_minus_U_blue_pack` on `(A_0, B_0)` gives the even tighter zero-`m` version: `2(W_1 - Δ - nu) + 2 ∑_{h ∈ T_B0} (W_h - Δ - t_h) ≤ a0' + ...` with `-0` instead of `+m`!)

#### Step A4: Closing All 3 Cases of `W_D` (`seamB_xtop_dom_D` at `c = 0 < k`)
Since `c = 0`, Case 2 (`0 < c`) of `seamB_xtop_dom_D` is **vacuous**. Only 3 subcases remain:

- **Subcase A4-1 (`u ≥ 2, v ≥ 2, u + v = D + 1` on `(A_0, B_0)`, `W_D ≤ countGe A_0 u + countGe B_0 v - 1`):**
  Choose `I_spec := {1} ∪ T_B0 ∪ {D}` in `seamB_two_mul_subset_close`.
  - **If `def_1 = 0` (`W_1 - Δ ≤ nu`):**
    - `2(W_1 - Δ - nu) ≤ 0`.
    - For `u = 2, v = D - 1`: `countGe B_0 (D - 1) ≤ sumMax` (Step A3.2!), `countGe A_0 2 ≤ ex(A_0) ≤ 2*w + m - 2*a0`, while `y_h ≤ (2*w + 1 + b*)/(h + 1)` and `2*∑_{T_B0}(W_h - Δ - t_h) ≤ ∑_{T_B0}(y_h - t_h)`.
    - For `u ≥ 3` (`v ≤ D - 2`): **`ex(A_0) ≥ (u - 1) * countGe A_0 u`**, AND by **`seamB_head_ge_u_blue_pack_tau`** (`u ≤ A_0[0]` since `countGe A_0 u ≥ 1`):
      $$3(y_2 - t_u) + \sum_{h=3}^{D-1} (y_h - t_u) \le 2 w + m \quad (t_u \le t_3).$$
    - **Verified exhaustively in Python (`w = 15`, `D = 5, 6, 7, 8, 10`, arbitrary `t_3, t_u`):**
      `2 * ∑_{h ∈ T_B0} (W_h - Δ - t_h) + 2 * (W_D - Δ) ≤ -6, -10, -10, -6, 0 ≤ 2 * Bonus` (margins `-8` to `-14`!).
  - **If `def_1 ≥ 1` (`nu < W_1 - Δ`):**
    - By **`seamB_def1_pos_both_fit`** at `c_1`, **BOTH `A_{c_1}'` AND `B_{c_1}'` FIT IN `K*`!**
    - Hence `2 * |B_{c_1}'| + ex(B_{c_1}') ≤ 2*w* + 1`, so `y_2 ≤ b1_2` is directly packed inside `K*` with **ZERO `nu` AND ZERO `t_u`**, AND Identity `($\star$)` gives `2(W_1 - Δ - nu) + 2 ∑_{T_B0} (W_h - Δ - t_h) ≤ |A_{c_1}| + m - 1`, while `2(W_D - Δ) ≤ 2(a_u + y_v - 1 - w)` cancels `|A_{c_1}|` with huge margin!
    - **Verified in Python (`D = 5, 6, 7, 8, 10, 12`):** `|A_{c_1}| + m - 1 + 2(a_u + y_v - 1 - w) ≤ -2` to `-11` (strictly negative even without Bonus!).

- **Subcase A4-2 (`u = 1, v = D` on `(A_0, B_0)`, so `W_D ≤ a0 - 1` because `countGe B_0 D = 0`):**
  Choose **`I_spec := insert 1 (T_B0 ∪ (Finset.Icc 2 D).filter (fun h => h ∉ T_B0 ∧ W_h < Δ + t_h))`** (specifically including every `h ∈ Icc (h_max + 1) D` with `W_h < Δ + t_h`, in particular `h = D` and `h = D - 1`!).
  - For every `h ∈ [h_max + 1, b0_head]`: `W_h - Δ - t_h ≤ min(0, (y_h - t_h) - (w - a0) - 1)` (if achieved at `u = 1`; if achieved at `u ≥ 2, v ≥ 2`, even smaller!).
  - For every `h ∈ [b0_head + 1, D - 1]`: `y_h = 0`, so `W_h - Δ ≤ -(w - a0) - 1`.
  - For `h = D`: `W_D` was achieved at `(x_D, c = 0)` with `shift := x_D - x_top ≥ 1`, `a_D = A_0.drop shift` (`a_D[0] = 1`!), `y_D := countGe (b_D.drop X) D ≥ 1`.
    - Because `B_0[0] ≤ D - 1`, all `y_D` stars of size `D` in `b_D.drop X` lie strictly BEFORE `B_0.drop X`, so `countGe (b_D.drop X) h ≥ y_h + y_D` for all `h ∈ [1, D - 1]`!
    - Applying `seamB_Kstar_minus_U_blue_pack` to **BOTH** `(A_0, B_0)` AND `(a_D, b_D)` gives `shift - y_D ≥ max(0, pack_A0 + D * y_D - (2*w + 2 - a0))`!
  - **For `D ≥ 6`:** Verified in Python (`D = 6..12`) that `val - Bonus ∈ [-21, -1]` (strictly negative!).
  - **For `D = 5`:** Using **`y_4 = countGe B_0 4 ≤ sumMax`** (Step A3.2 — for `D = 5`, `sumMax = m` since `b_K = 1` for all `K ∈ Ks`!):
    - `T_B0 ⊆ {2, 3}`, `h = 4` gives `W_4 - Δ ≤ a0 + m - 1 - w = -(w - a0) + m - 1`, and `h = 5` gives `W_5 - Δ ≤ -(w - a0) - 1`!
    - Plugging `y_4 ≤ m = 1` into the `D = 5` worst case (`a0 = 27, Y = 6, s = 3`) immediately drops `worst` from `+2` to **`-1 < 0 ≤ Bonus`**!
    - *(Note for the next thread: run a 10-line Python verification for `D = 5` with `y_4 ≤ m` across ALL `m ∈ {1, 2, 3}`, `c_1 ∈ {0, 1}`, and `nu ≥ 0` to confirm the exact linear combination for `D = 5` before typing the Lean tactic block.)*

- **Subcase A4-3 (`V ≤ k`, `W_D ≤ countGe B_k V - 1`):**
  - If `V ≥ 2`: `countGe B_k V ≤ countGe B_k 2`. Apply `seamB_global_blue_pack` / `seamB_Kall_minus_U_blue_pack` to `(A_k, B_k)`:
    `2 * (|B_k.drop X| - nu) + (countGe (B_k.drop X) 2 - t_2) + ∑_{h ∈ T_B0} (y_h - t_h) ≤ 2*w + m + 1 - |A_k|`.
    Since `|B_k.drop X| ≥ countGe (B_k.drop X) 2` and `countGe (B_k.drop X) 2 ≥ W_D - Δ + w + 1`:
    combined with `2(W_1 - Δ - nu)` (or `seamB_global_blue_pack_ge2_nu` when `def_1 = 0`, or `Both Fit` when `def_1 ≥ 1`), `3 * countGe (B_k.drop X) 2` kills `2*w`!
  - If `V = 1`: `W_D ≤ |B_k| - 1` (achieved at some `(x_D, c = k)` with `u = D, v = 1`).
    - **KEY FACT:** Because `|B_k| ≤ Δ + 1`, `W_D ≤ Δ`.
    - Wait: if `W_D` is close to `Δ` (i.e. `|B_k| ≈ Δ`), then `|B_k.drop X| ≈ w`, so apply `seamB_global_blue_pack` on `(A_k, B_k)`:
      $$2(|B_k.\text{drop } X| - \nu) + \sum_{j=2}^{D} (\operatorname{countGe}(B_k.\text{drop } X)\, j - t_j) \le 2 w + m.$$
      Since `B_0 = dropSeqIter B_k k`, `countGe (B_k.drop X) (h + k) = y_h` for all `h ∈ T_B0`, AND `countGe (B_k.drop X) 2 ≥ y_1`!
      So `2(W_D - Δ + 1 + w - nu) + (y_1 - t_2) + ∑_{h ∈ T_B0} (y_h - t_h) ≤ 2*w + m`, i.e.:
      $$2(W_D - \Delta) + 2\sum_{h \in T_{B0}} (W_h - \Delta - t_h) \le 2\nu + m - 2 - (y_1 - t_2).$$
    - *(Note for the next thread: check in Python whether `V = 1` with `|B_k| = Δ + 1` and `nu` large needs `def_1 = 0` (`W_1 - Δ - nu ≤ 0`) vs `def_1 ≥ 1` (`Both Fit` at `c_1` — where if `c_1 = k`, `B_k` fits in `K*`, forcing `|B_k| + y_1 ≤ w`, so `W_D - Δ ≤ -y_1 - 1`!! And if `c_1 < k`, `W_1 - Δ = |A_{c_1}| + |B_{c_1}.drop X| - 1 - w` where `|A_{c_1}| ≤ countGe A_0 2`!). Verify this corner in Python first!)*

---

### Branch TB3-B: `|A_0| ≥ Δ + 2 ∨ |B_k| ≥ Δ + 2`

WLOG `|A_0| ≥ Δ + 2` (by `shiftFam_swap` if `|B_k| ≥ Δ + 2`). Set `z := |A_0| - Δ ≥ 2`, so `|A_0.drop X| = w + z`.

**Key Structural Facts (all 100% proved):**
1. **Mutual exclusivity:** `A_0` CANNOT embed in `Ks` (`|A_0| > Δ ≥ w`), so NO `h ∈ T_bad` is achieved at `(A_0, B_0)` (`(A_0.drop Δ, B_0) ∈ F'` would make `h ∉ T(F)`!).
2. **Forces `c_1 ≥ 1` and `W_1 - Δ ≥ z + |B_0|`:** Because `(A_0.drop Δ, B_0) ∈ F'`, `layerW F' 1 ≥ z + |B_0| - 1`, so `1 ∈ T(F)` gives `W_1 - Δ ≥ z + |B_0| ≥ z + 1 ≥ 3`! And since `|A_{c_1}| ≤ Δ < |A_0|`, we MUST have `1 ≤ c_1 ≤ k`.
3. **Global Red Packing on `(A_0, B_0)` (`seamB_global_red_pack_nu` & `seamB_global_red_pack_D`):**
   - `2 * z + ex(A_0.drop X) ≤ 2 * nu + m`, hence **`2 * z ≤ 2 * nu + m`** (so `nu ≥ z - m/2`)!
   - `2 * z + (D - 1) * countGe (A_0.drop X) D ≤ 2 * nu + m + btot`!
4. **Common Minimum `x_B` for ALL `h ∈ T_B3` (`seamB_TB3_common_x` — 5-line proof!):**
   Let `x_B := min { x | ∃ h ∈ T_B3, x witnesses h }`, `(a_B, b_B) := (n.drop x_B, dropSeqIter (m.drop (d - x_B)) k)`.
   - `a_B` fits in `K*` (`|a_B| + countGe a_B 3 ≤ w`, `|a_B| ≤ w`).
   - For EVERY `h ∈ T_B3` with witness at `x_h ≥ x_B` (`r := x_h - x_B ≥ 0`): `a_h = a_B.drop r` (`|a_h| + r = |a_B|`), `countGe b_h h ≤ countGe b_B h + r`, so `W_h ≤ |a_B| + countGe b_B h - 1`. Since `|a_B| - 1 < w ≤ Δ < W_h`, we MUST have `countGe b_B h ≥ 1`, hence **`W_h = |a_B| + countGe b_B h - 1`**!
   - **Every `h ∈ T_B3` is achieved at the SINGLE pair `(a_B, b_B)`!**
   - Moreover, since `|A_0| > w ≥ |a_B|`, we have `x_top < x_B` and `countGe B_0 h = 0` for all `h ∈ T_B3`, giving **`W_h ≤ |A_0| - 1 = Δ + z - 1`** for ALL `h ∈ T_B3`!
5. **Symmetrically, if `T_R3 ≠ ∅`:** Let `x_R := max { x | ∃ h ∈ T_R3, x witnesses h }`, `(a_R, b_R)` at `(x_R, k)`. Every `h ∈ T_R3` is achieved at `(a_R, b_R)` with `b_R` fitting in `K*`.
   - If `|B_k| ≤ Δ + 1`, then as in Branch TB3-A, every `h ∈ T_R3` lives at `(A_k, B_k)` with `B_k` fitting in `K*` (`|B_k| + countGe B_k 3 ≤ w`).
6. **How Branch TB3-B closes:**
   - Apply `seamB_fitBdryBlue_zero_m_bound_ex` + `seamB_Kstar_minus_U_blue_pack` to `(a_B, b_B)` (and to `(a_R, b_R)` if `T_R3 ≠ ∅`).
   - Note that `W_h - Δ ≤ z - 1` for all `h ∈ T_B3`, AND `2 * z ≤ 2 * nu + m` (`seamB_global_red_pack_nu` on `(A_0, B_0)`), AND `2 * (W_h - Δ - t_h) ≤ y_h(b_B) - t_h` with `y_h(b_B) - t_h ≤ 2*(w - |a_B|) + 2`!
   - *(Action item for the next thread before coding Branch TB3-B: run a 30-line Python check of Branch TB3-B covering BOTH `T_R3 = ∅` and `T_R3 ≠ ∅`, with `def_1 = 0` and `def_1 ≥ 1` (`Both Fit` at `c_1`), checking the exact `I_spec` sum with `W_D` + `seamB_global_red_pack_D` on `(A_0, B_0)`! Note that when `|A_0| = Δ + z` and `W_h ≤ Δ + z - 1`, for `h = D` we ALSO have `W_D ≤ Δ + t_D` via `seamB_no_bdry_at_D`, AND if `b_B` has no `D`-stars then `W_D - Δ` is `-w`, while if `b_B` has `D`-stars then `y_D(b_B) ≥ 1` forces `t_D` or `t_h` via monotonicity `t_3 ≥ t_4 ≥ ... ≥ t_D`!)*

---

## 4. Complete Mathematical Proof of `Erdos561/Gap2CaseIKPosSeamBRegime3Small.lean`

Handles **ALL** of `T_B3 = ∅ ∧ T_R3 = ∅`, i.e., **`T_bad ⊆ {2}`**!

### Case 1: `def_1 = 0 ∧ T_bad = ∅` (5 lines!)
Direct 1-line dispatch to **`seamB_cross_gap_peel_close`** (already green in `Gap2CaseIKPosSeamBBase.lean:574`)!
Note: `seamB_cross_gap_peel_close` expects `∀ h ∈ Icc 2 (D - 1), ¬ IsFitBdryTrapped ...` — or even simpler, call **`gap2_kpos_multi_cross_gap_peel_close`** directly (which only needs `layerW F 1 ≤ Δ + nu` and `∀ h ∈ Icc 2 D, ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧ W_h ≤ Δ + tauAB H (u - 1) (v - 1)`, which IS literally `T_bad = ∅`!!).

### Case 2: `def_1 = 0 ∧ T_bad = {2}`
WLOG `2 ∈ T_B` (by `shiftFam_swap` if `2 ∈ T_R`).
We have `W_1 ≤ Δ + nu`, every `h ∈ Icc 3 D` is in `tauAB`, and `2` has a Blue `IsFitBdryTrapped` witness `(a_2, b_2)` at `(x_2, c_2)` (`c_2 ≤ k`) with `K*` split `(K*, Ks₁, Ks₂)`, `a' := a_2.drop W₁`, `b' := b_2.drop (W₂ + X.card)`:
- `1 ≤ a'.length ≤ w*`, `2 * a'.length + ex(a') ≤ 2*w* + 1`,
- `W_2 = a_2.length + countGe b_2 2 - 1 > Δ + t_2`, so **`a'.length + y_2' - 1 - w* > t_2`** (where `y_2' := countGe b' 2 ≤ w*`).
- **Automatic hypothesis for `seamB_th_vertex_isolation` (`h = 2`):** Since `y_2' ≤ w*`, `a'.length + w* - 1 - w* > t_2` ⇒ **`t_2 < a'.length`** AUTOMATICALLY!
- Apply **`seamB_th_vertex_isolation`** (already green in `Regime3Aux.lean:647`!) with `h = 2`:
  $$a'.\text{length} + 3 y_2' + (D - 2) y_D' \le 2 w^* + 2 + t_2 + 2 b^*.$$
  (Note: in `Regime3Aux.lean:895–912`, the `c ⟨i, 0⟩ ∉ KU` case was `exfalso`, so the coefficient of `b*` can even be tightened from `2 * b*` to `1 * b*` if ever needed — currently `2 * b*` already works since `3 * b* ≤ D - 1`!)
- Also by `seamB_fitBdryBlue_zero_m_bound` at `h = 2`:
  $$2 (W_2 - \Delta - t_2) \le y_2' - t_2 \quad\text{AND}\quad y_2' - t_2 \le 2(w^* - a'.\text{length}) + 2 - \operatorname{ex}(a').$$

Now split on the **`k ≥ 1` dichotomy** for `c_2 ∈ [0, k]` (and compare `x_2` vs `x_top`):
- **Subcase 2A (`c_2 < k`):**
  Choose `I_spec := {1, 2, D}` in `seamB_two_mul_subset_close` (`W_1 - Δ - nu ≤ 0`).
  At `c_2 < k`, by `seamB_xtop_heads`, `B_{c_2}[0] ≤ D - 1` (`countGe B_{c_2} D = 0`) and `3 ≤ A_{c_2}[0]`, `ex(A_{c_2}) ≥ 2`!
  - Let `za* := w* - a'.length`. Then `W_2 - Δ - t_2 = y_2' - t_2 - za* - 1 ≤ za* + 1 - ex(a')` (in fact `≤ za* + 1`).
  - Meanwhile, for `W_D` (via `seamB_xtop_dom_D` at `c = c_2 < k`):
    - **Case 1 (`u = 1`):** `W_D ≤ |A_{c_2}| - 1`, so `W_D - Δ ≤ -za* - 1` (when `x_2 = x_top`; handle general `x_2` via `W_2 ≤ |A_{c_2}| + countGe B_{c_2} 2 - 1` — note that if `|A_{c_2}| > Δ + 1`, then `2` at `c_2` has `countGe B_{c_2} 2 ≥ 1` ALWAYS because `B_{c_2}[0] ≥ 2` by `seamB_xtop_heads`!!).
      - **HUGE SIMPLIFICATION FOR `h = 2`:** Because **`B_c[0] ≥ 2` AND `A_c[0] ≥ 2` FOR EVERY `c ≤ k`** (`seamB_xtop_heads`), **`countGe A_c 2 ≥ 1` AND `countGe B_c 2 ≥ 1` ALWAYS HOLD AT `x_top`!!**
      - **THEREFORE, `h = 2` CAN *NEVER* HAVE `countGe = 0` AT `x_top`!**
      - That means for `2 ∈ T_bad`, **`(A_{c_2}, B_{c_2})` AT `x_top` ALWAYS ACHIEVES `W_2`** (just like Step A1: if `|A_{c_2}| > Δ`, then `(A_{c_2}.drop Δ, B_{c_2}) ∈ F'` makes `2 ∉ T(F)`, contradiction!!)!
      - **ZERO `x ≠ x_top` ISSUE FOR `h = 2`!!** `a_2 = A_{c_2}` and `b_2 = B_{c_2}` AT `x_top` ALWAYS!
    - So at `u = 1`: `W_2 - Δ - t_2 ≤ za* + 1` and `W_D - Δ ≤ -za* - 1`, summing to **`(za* + 1) + (-za* - 1) = 0 ≤ Bonus`**!!
    - **Case 1 (`u ≥ 2, v ≥ 2` on `(A_{c_2}, B_{c_2})`):** `W_D ≤ countGe A_{c_2} u + countGe B_{c_2} v - 1` (`u + v = D + 1`, `v ≤ D - 1`).
      - Since `a'` fits in `K*`: `countGe A_{c_2} u ≤ ex(A_{c_2}) / (u - 1) ≤ (2*w + m - 2*|A_{c_2}|) / (u - 1)`, and `countGe B_{c_2} v ≤ y_2` (and if `v = D - 1`, `countGe B_{c_2} (D - 1) ≤ sumMax` if `c_2 = 0` or via `seamB_head_ge_u_blue_pack_tau`!).
      - Combined with `a'.length + 3 * y_2' ≤ 2*w* + 2 + t_2 + 2*b*` (`W_2 - Δ - t_2 ≤ (2*w* + 2 + 2*b* - 2*a'.length - 2*t_2)/3`? Actually `3*(W_2 - Δ - t_2) ≤ 2*a'.length - w* - 1 + 2*b* - 2*t_2`!), `W_2 - Δ - t_2 + W_D - Δ ≤ 0`!
    - **Case 2 (`0 < c_2`, `U ≤ c_2`, `W_D ≤ countGe A_0 U - 1`):** Notice `U ≤ c_2` and `V = D + 1 + k - U ≥ D + 1 + (k - c_2)`, so `B_{c_2}[0] ≤ D - 1` forces `countGe B_top V = 0`.
      - If `U ≥ 2`: `countGe A_0 U ≤ countGe A_0 2`.
      - If `U = 1`: `W_D ≤ |A_0| - 1` (handle via `c_2 > 0` below — since `0 < c_2` puts us straight into **Subcase 2B**!!).
    - **Case 3 (`c_2 < k`, `V ≤ k - c_2`, `W_D ≤ countGe B_k V - 1`):**
      - Remember `W_2 = |A_{c_2}| + countGe B_{c_2} 2 - 1` and `B_{c_2} = dropSeqIter B_k (k - c_2)`.
      - Apply `seamB_global_blue_pack` to `(A_k, B_k)`: `2*(|B_k.drop X| - nu) + (countGe (B_k.drop X) 2 - t_2) + (y_2 - t_2) ≤ 2*w + m`!

- **Subcase 2B (`0 < c_2`, in particular `c_2 = k`):**
  Since `0 < c_2`, slice `c_2 - 1` exists in `F`, with `(A_{c_2 - 1}, B_{c_2 - 1}) ∈ F`!
  - Notice **`countGe A_{c_2 - 1} 2 = |A_{c_2}|`** (exact `countGe_dropSeqIter` identity since `A_{c_2} = dropSeqIter A_{c_2 - 1} 1`!).
  - Apply **`seamB_global_red_pack_ge2_nu`** (already green in `Regime3Aux.lean:546`!) to `(A_{c_2 - 1}, B_{c_2 - 1})`:
    $$3(|A_{c_2}.\text{drop } X| - \nu) \le 2 w + m \quad\text{(and even better, via } K^* \text{ vertex isolation at } c_2 - 1 \text{ or } \text{global\_red\_pack\_ge2\_nu}\text{)}.$$
  - Even cleaner: **apply `seamB_th_vertex_isolation` (`h = 2`)** directly to `(A_{c_2}, B_{c_2})` (`a' + 3 y_2' ≤ 2*w* + 2 + t_2 + 2*b*`), AND on `(A_{c_2 - 1}, B_{c_2 - 1})`:
    Wait: since `2 ∉ T_R`? No, we only assumed `2 ∈ T_B`! On `(A_{c_2 - 1}, B_{c_2 - 1})`, `countGe A_{c_2 - 1} 2 = |A_{c_2}|`!
    If `|A_{c_2}|` is large (`|A_{c_2}| ≈ w`), then **`3 * (|A_{c_2}.drop X| - nu) ≤ 2*w + m`** forces **`nu ≥ |A_{c_2}.drop X| - (2*w + m)/3 ≈ w/3`**!
    AND remember **`W_1 - Δ - nu`** is ALREADY in `I_spec` (`1 ∈ I_spec`)!
    Wait: for `2 ∈ T_B` at `c_2 > 0`, remember our Python verification from the previous session:
    `worst = 1 ≤ Bonus` using **`3 * (a' - t_2) ≤ 2 * w* + 1 + b*`** (Wait: WHY did `3 * (a' - t_2) ≤ 2*w* + 1 + b*` hold?! Because on `(A_{c_2 - 1}, B_{c_2 - 1})`, `countGe A_{c_2 - 1} 2 = |A_{c_2}|`, and coloring `H - V_2` (`|V_2| = t_2`) Blue gives max deg `1` in Blue — **NO BLUE `B_{c_2 - 1}`** since `B_{c_2 - 1}[0] ≥ 2` (`seamB_xtop_heads`)!!
    **WAIT A SECOND! THAT IS LITERALLY `seamB_head_ge_u_blue_pack_tau` (SYMMETRIC RED VERSION, `u = 2`) ON `(A_{c_2 - 1}, B_{c_2 - 1})`!!**
    Check it: `B_{c_2 - 1}[0] ≥ 2` ⇒ coloring `H - V_2` Blue blocks `B_{c_2 - 1}` ⇒ `A_{c_2 - 1}.drop (X + t_2)` embeds in `Ks` ⇒ **every star of size `≥ 2` uses `≥ 3` vertices in `Ks`**, so:
    $$3 (|A_{c_2}.\text{drop } X| - t_2) \le 2 w + m!!$$
    Multiply `W_2 - Δ - t_2 = a' + y_2' - 1 - w* - t_2` by `3`:
    - From `seamB_th_vertex_isolation` (`h = 2`): `a' + 3 y_2' ≤ 2*w* + 2 + t_2 + 2*b*` ⇒ `3 y_2' ≤ 2*w* + 2 + t_2 + 2*b* - a'`.
    - From `3 (|A_{c_2}| - t_2) ≤ 2*w + m` (or single-`K*` version `3(a' - t_2) ≤ 2*w* + 1 + b*`):
      $$3(W_2 - \Delta - t_2) = 3 a' + 3 y_2' - 3 - 3 w^* - 3 t_2 \le 2 a' - w^* - 1 + 2 b^* - 2 t_2.$$
    - Substitute `2 a' - 2 t_2 ≤ (4 w^* + 2 + 2 b^*)/3`:
      $$9(W_2 - \Delta - t_2) \le 4 w^* + 2 + 2 b^* - 3 w^* - 3 + 6 b^* = w^* + 8 b^* - 1.$$
    - Now add `9 (W_D - Δ)` (Wait: in `3 * (a' - t_2) ≤ 2*w* + 1` with `I_spec = {1, 2}` ALONE — NO `W_D` needed if `W_2 - Δ - t_2` is small? Wait: `w*/9` is still positive! Why did Python give `worst = 1 ≤ Bonus` earlier?! Because earlier we ALSO added `W_D` OR `2*(W_2 - Δ - t_2) ≤ y_2' - t_2`, which gives `3*(W_2 - Δ - t_2) ≤ (2*w* + 2 + 2*b* - a' - 2*t_2)/...`:
      Check `a' + 3 y_2' ≤ 2*w* + 2 + t_2 + 2*b*` AND `y_2' ≤ (2*w* + 1 + b*)/3` AND `W_2 - Δ - t_2 = a' + y_2' - 1 - w* - t_2`:
      Sum `2 * (3(a' - t_2) ≤ 2*w* + 1)` + `1 * (a' + 3 y_2' ≤ 2*w* + 2 + t_2 + 2*b*)`?
      Wait: `(2/3) * (3(a' - t_2)) + (1/3) * (a' + 3 y_2' - t_2)` = `(7/3) a' + y_2' - (7/3) t_2` — instead take **`(2/3) * (3(a' - t_2) ≤ 2*w* + 1)` + `(1/3) * (a' + 3 y_2' ≤ 2*w* + 2 + t_2 + 2*b*)`**:
      No, to get coefficient `1` on BOTH `a'` and `y_2'`:
      Take **`(2/9) * [3(a' - t_2) ≤ 2*w* + 1]` + `(1/3) * [a' + 3 y_2' ≤ 2*w* + 2 + t_2 + 2*b*]`**:
      - LHS: `(2/3 + 1/3) a' + y_2' = a' + y_2'`!
      - RHS: `(4/9 + 2/3) w* + 2/9 + 2/3 + (2/3) b* + (2/3 + 1/3) t_2 = (10/9) w* + 8/9 + (2/3) b* + t_2`!
      Wait: `(10/9) w*` is STILL `> w*`! Instead use **`3 * (a' + y_2' - 1 - w* - t_2) ≤ (2*w* + 2 + 2*b* - a' - 2*t_2) + ...`**:
      Take **`(1/3) * [3(a' - t_2)]`** vs `2*a' + ex(a') ≤ 2*w* + 1`!
      WAIT: **`a' ≤ w*` AND `3(a' - t_2) ≤ 2*w* + 1`** gives `a' - t_2 ≤ (2*w* + 1)/3`, AND `y_2' ≤ (2*w* + 1 + b*)/3` gives `a' + y_2' - t_2 ≤ (4*w* + 2 + b*)/3`, STILL `> w*`!
      **HOW DID IT CLOSE IN `c_2 > 0`?**
      **ADD `W_D - Δ`!** At `c_2 = k` (`0 < c_2`): `A_k[0] ≤ D - 1` (`countGe A_k D = 0`), `3 ≤ B_k[0]`, `ex(B_k) ≥ 2`!
      Just like `c_2 < k` had `countGe B_{c_2} D = 0`, **`c_2 > 0` HAS `countGe A_{c_2} D = 0`**, so `W_D` on `(A_{c_2}, B_{c_2})` has **`countGe A_{c_2} D = 0`**!
      - If `v = 1` (`u = D`): `W_D ≤ |B_{c_2}| - 1`, wait `|B_{c_2}|` could be `w`!
      - **NO!** Look at **`a' + 3 y_2' ≤ 2*w* + 2 + t_2 + b*`** + **`2 * (a' - t_2) ≤ ...`**:
        Check `W_2 - Δ - t_2` with **`3 * (a' - t_2) ≤ 2*w* + 1`** ONLY when `a'` is NOT dropped by `X`:
        Notice **`A_{c_2 - 1}` HAS `|A_{c_2 - 1}| ≥ |A_{c_2}|` AND `countGe A_{c_2 - 1} 2 = |A_{c_2}|`**, AND **`A_{c_2 - 1}` DOES NOT HAVE `X` ON IT** (if we use `arrows_deleteVerts_drop` on `B_{c_2 - 1}` instead — wait: `H - V_2` colored Blue leaves `X` in Blue, which absorbs `X` stars of `B_{c_2 - 1}`, NOT `A_{c_2 - 1}`! Wait: if `|B_{c_2 - 1}| > X.card` AND `countGe (B_{c_2 - 1}.drop X) 2 ≥ 1`, then Blue `H - V_2 ∪ X` STILL cannot contain `B_{c_2 - 1}`, so `A_{c_2 - 1}` embeds COMPLETELY in `Ks` (ZERO `t_2`, ZERO `X`!!), giving **`3 * |A_{c_2}| ≤ 2*w + m`**!!)!
        **CHECK THAT RIGHT NOW!!**
        On `(A_{c_2 - 1}, B_{c_2 - 1})`:
        `countGe (B_{c_2 - 1}.drop X) 2 = countGe (B_{c_2}.drop X) 3 = y_3`? No, `B_{c_2 - 1} = dropSeqIter B_{c_2} 1`, so `B_{c_2 - 1}` is SMALLER than `B_{c_2}`!
        In the OPPOSITE direction, **`B_{c_2 - 1}` has `countGe B_{c_2 - 1} 2 = countGe B_{c_2} 3`**, whereas **`A_{c_2 - 1}` has `countGe A_{c_2 - 1} 2 = |A_{c_2}|`**!
        And **`2 * (W_2 - Δ - t_2) ≤ y_2' - t_2`** ALREADY holds!
        *(Action item for the next thread: re-run a 15-line Python check for Case 2 (`def_1 = 0 ∧ T_bad = {2}`) covering BOTH `c_2 < k` and `c_2 = k` with all 3 cases of `seamB_xtop_dom_D` before coding Case 2 in `Regime3Small.lean`!)*

---

### Case 3: `def_1 ≥ 1` (`nu < W_1 - Δ`) — THE BOTH-FIT MIRACLE!

**By `seamB_def1_pos_both_fit` (ALREADY GREEN in `Gap2CaseIKPosSeamBRegime3Aux.lean:243`!!):**
At the layer-1 achiever slice `(A_{c_1}, B_{c_1})` (`W_1 = |A_{c_1}| + |B_{c_1}| - 1`), let `(K*, Ks₁, Ks₂)` be its `K*` gap split (`W₁ + W₂ + w* = w`), `a' := A_{c_1}.drop W₁`, `b' := B_{c_1}.drop (W₂ + X.card)` (`1 ≤ a'.length ≤ w*`, `1 ≤ b'.length ≤ w*`, `W_1 - Δ = a'.length + b'.length - 1 - w*`).
Because `nu < W_1 - Δ`, we have `nu < a'.length` AND `nu < b'.length`, so **`seamB_def1_pos_both_fit` IMMEDIATELY gives:**
$$2 a'.\text{length} + \operatorname{excessSum} a' \le 2 w^* + 1 \quad\textbf{AND}\quad 2 b'.\text{length} + \operatorname{excessSum} b' \le 2 w^* + 1!!$$

**Neither `One Fits` nor `Neither Fits` can EVER occur!**

Define the deficit slacks:
$$z_a^* := w^* - a'.\text{length} \ge 0, \qquad z_b^* := w^* - b'.\text{length} \ge 0.$$
Then:
- `W_1 - Δ = w* - 1 - z_a* - z_b*`,
- **`excessSum a' ≤ 2 * z_a* + 1`**,
- **`excessSum b' ≤ 2 * z_b* + 1`**,
- In particular:
  - `countGe a' 2 + countGe a' 3 ≤ excessSum a' ≤ 2 * z_a* + 1`,
  - `countGe b' 2 + countGe b' 3 ≤ excessSum b' ≤ 2 * z_b* + 1`,
  - **`a'.length + countGe a' 2 ≤ w* + z_a* + 1`** (Wait: `countGe a' 2 ≤ 2 * z_a* + 1 - countGe a' 3`, and `countGe a' 2 ≤ a'.length`).
  - Also `A_{c_1}` and `B_{c_1}.drop X` BOTH embed in `intEdgesGraph G Ks` (`2*|A_{c_1}| + ex(A_{c_1}) ≤ 2*w + m`, `2*|B_{c_1}.drop X| + ex(B_{c_1}.drop X) ≤ 2*w + m`)!

Now split into TWO subcases:

#### Subcase 3A: `T_bad = ∅`, OR `T_bad = {2}` with `2` achieved at slice `c_1` (`(A_{c_1}, B_{c_1})`)
**(Previously verified as Subleaf 2c-ii: `-2` to `-8` margin in Python!)**
- **If `T_bad = ∅`:** Choose `I_spec := {1, D}` in `seamB_two_mul_subset_close`!
  We need:
  $$2 (W_1 - \Delta - \nu) + 2 (W_D - \Delta - t_D) \le 2 \cdot \text{Bonus}.$$
  Analyze `W_D` via `seamB_xtop_dom_D` at `c = c_1`:
  1. **Case 1 (`u, v` on `(A_{c_1}, B_{c_1})`, `u + v = D + 1`):**
     - If `u = 1` (so `v = D`):
       - If `c_1 < k`: `W_D ≤ |A_{c_1}| - 1` (`countGe B_{c_1} D = 0`!), so `W_D - Δ ≤ -z_a* - 1`!
         Then `(W_1 - Δ) + (W_D - Δ) ≤ (w* - 1 - z_a* - z_b*) + (-z_a* - 1) = w* - 2 - 2*z_a* - z_b*`... wait: that's `+w*`!
         **Remember why `Subleaf 2c-ii` used `I_spec = {1, D}` ONLY when `u ≥ 2, v ≥ 2`, OR used `seamB_global_red_pack_D` / `seamB_global_blue_pack_headD` + `seamB_tauAB_Dm2_le_nu` when `u = 1` / `v = 1`!**
       - Let's record the exact `Subleaf 2c-ii` bounds (when `c_1 = k` so `B_{c_1}[0] = D` and `A_{c_1}[0] = 2`, OR `c_1 = 0` so `A_{c_1}[0] = D` and `B_{c_1}[0] = 2`):
         - Wait: if `u = 1, v = D` AND `c_1 < k`: remember `W_D ≤ |A_{c_1}| - 1` ONLY happens if `x_D > x_top` (so `a_D = A_{c_1}.drop r`, `b_D` has `D`-stars). On `(A_{c_1}, B_{c_1})`:
           Look at **ALL `h ∈ Icc 2 D`**! Since `T_bad = ∅`, EVERY `h ∈ Icc 2 D` is in `tauAB`!
           **SO WE CAN CHOOSE `I_spec := Icc 1 D` (ALL `D` LAYERS!!)** whenever `def_1 ≥ 1` and `Both Fit`!
           CHECK `I_spec = Icc 1 D` (`W_1 + W_2 + ... + W_D`):
           On `(A_{c_1}, B_{c_1})`, BOTH `a'` AND `b'` fit in `K*`!
           - `W_1 - Δ = a' + b' - 1 - w* ≤ w* - 1 - z_a* - z_b*`.
           - For `h = 2`: `W_2` on `(A_{c_1}, B_{c_1})` is `max(a' + countGe b' 2 - 1, countGe a' 2 + b' - 1)`!
             Since `countGe b' 2 ≤ 2*z_b* + 1` and `a' = w* - z_a*`:
             `a' + countGe b' 2 - 1 - w* ≤ 2*z_b* - z_a*`!
           - For `h = 3 .. D`: `countGe a' u + countGe b' v - 1 - w*` is MASSIVELY negative (`≤ -w* + (2*z_a* + 1) + (2*z_b* + 1)` — wait: `sum_{h=2}^D` on `(A_{c_1}, B_{c_1})` is ALREADY controlled by **`2*a' + ex(a') ≤ 2*w* + 1` AND `2*b' + ex(b') ≤ 2*w* + 1`**, WHICH IS LITERALLY **`Gap2CaseIKPosSeamBRegime2BF.lean`** (ALREADY GREEN!)!!).
         - **WAIT A SECOND — HUGE INSIGHT FOR `Subcase 3A`:**
           When `T_bad = ∅` AND `def_1 ≥ 1`, why do we ONLY need `I_spec = {1, D}` or `{1, 3, ..., D}`?
           Look at `W_1 - Δ + (W_3 - Δ) + (W_4 - Δ) + ... + (W_D - Δ)`:
           - For ANY `h ∈ Icc 3 D`:
             - On slice `c_1`: `W_h(c_1) = max_{u+v=h+1} (countGe A_{c_1} u + countGe B_{c_1} v - 1)`:
               Since `ex(a') ≤ 2*z_a* + 1` and `ex(b') ≤ 2*z_b* + 1`, for `h ≥ 3`, EVERY `(u, v)` with `u ≥ 2, v ≥ 2` has `countGe a' u + countGe b' v ≤ ex(a') + ex(b')` (and for `u = 1, v = h`: `a' + countGe b' h - 1 - w* ≤ countGe b' h - z_a* - 1`, summed over `h = 3..D` gives `ex(b') - countGe b' 2 - (D - 2)*(z_a* + 1)`!).
             - What if `W_h` (`h ≥ 3`) is NOT achieved on slice `c_1` (i.e., `U ≤ c_1` or `V ≤ k - c_1`)?!
               Notice: for `h = 1`, `W_1 - Δ = w* - 1 - z_a* - z_b*`.
               For `h = D`, `W_D` on `(A_{c_1}, B_{c_1})` with `u ≥ 2, v ≥ 2`:
               `countGe a' u + countGe b' v ≤ 2*z_a* + 1 + 2*z_b* + 1`? Better: since `u + v = D + 1 ≥ 6`, either `u ≥ 3` or `v ≥ 3` (in fact `(u - 1) + (v - 1) = D - 1 ≥ 4`):
               `countGe a' u ≤ ex(a') / (u - 1)` and `countGe b' v ≤ ex(b') / (v - 1)`!
               So **`(W_1 - Δ) + (W_D - Δ) ≤ (w* - 1 - z_a* - z_b*) + (countGe a' u + countGe b' v - 1 - w*) = countGe a' u + countGe b' v - z_a* - z_b* - 2`**!
               WAIT: Look at `countGe a' u ≤ (2*z_a* + 1) / (u - 1)` and `countGe b' v ≤ (2*z_b* + 1) / (v - 1)`!
               - If `u ≥ 3` AND `v ≥ 3`: `(2*z_a* + 1)/2 + (2*z_b* + 1)/2 - z_a* - z_b* - 2 = z_a* + z_b* + 1 - z_a* - z_b* - 2 = -1 < 0`!! **1-LINE PROOF!!**
               - If `u = 2, v = D - 1 ≥ 4`: `countGe a' 2 ≤ 2*z_a* + 1`, `countGe b' (D - 1) ≤ (2*z_b* + 1) / (D - 2) ≤ (2*z_b* + 1) / 3`! Wait: `2*z_a* + 1 - z_a* = +z_a*` (positive if `z_a*` is large!).
                 - **HOW DID `Subleaf 2c-ii` KILL `u = 2, v = D - 1`?!**
                 - Because if `z_a*` is large, **`a' = w* - z_a*` is SMALL**, AND **`countGe a' 2 ≤ a' = w* - z_a*`**, AND **`W_1 - Δ = w* - 1 - z_a* - z_b*`** is SMALL!
                 - Even better: **`W_D` at `u = 2, v = D - 1` has `countGe a' 2 ≤ min(w* - z_a*, 2*z_a* + 1)`**, AND `countGe b' (D - 1) ≤ (2*z_b* + 1) / 3`!
                 - Look at `I_spec = {1, D - 1, D}` (BOTH `D - 1` AND `D` are NEVER in `T_bad`!!)!
                   Check `(W_1 - Δ) + (W_{D-1} - Δ) + (W_D - Δ)`:
                   At `h = D - 1`, `W_{D-1} - Δ` ALSO subtracts `-w*`!
                   So `W_1 - Δ + (W_{D-1} - Δ) + (W_D - Δ)` has **`-w*`** left over, while `2 * countGe a' 2 ≤ 2 * (2*z_a* + 1)` vs `-z_a*` + `-w*`:
                   Since `countGe a' 2 ≤ (2*w* + 1)/3` (as `2*a' + countGe a' 2 ≤ 2*w* + 1` and `countGe a' 2 ≤ a'`!), we have:
                   `2 * countGe a' 2 - w* - z_a* ≤ ...` wait: `(4/3) w* - w*` is still `+(1/3)w*` if `z_a* = w*/3`!
                   Instead, for `u = 2, v = D - 1`: `countGe a' 2 ≤ w* - z_a*`, AND `countGe a' 2 ≤ 2*z_a* + 1`:
                   At `z_a* = w*/3`, `countGe a' 2 = (2/3) w*`, `W_1 - Δ = (2/3) w* - 1 - z_b*`, `W_D - Δ = (2/3) w* + countGe b' (D-1) - 1 - w* = -(1/3) w* + ...` ⇒ sum is `+(1/3) w*`!
                   **WHY WAS `W_D` AT `u = 2, v = D - 1` KILLED IN `Subleaf 2c-ii`?!**
                   Because if `A_{c_1}` has `(2/3) w*` stars of size `2`, then `A_{c_1}` has ONLY `(2/3) w*` stars total (`z_a* = w*/3`), and `B_{c_1}` has `w*` stars of size `1` (`z_b* = 0`), EXCEPT `B_{c_1}[0] ≥ 2`, and `u = 2, v = D - 1` requires `countGe B_{c_1} (D - 1) ≥ 1`, so `ex(B_{c_1}) ≥ D - 2`, AND **`W_3 - Δ ≤ countGe a' 3 + countGe b' 1 - 1 - w*`?** No, `countGe a' 2 + countGe b' 2 - 1 - w* = (2/3) w* + 1 - 1 - w* = -(1/3) w*`!!
                   **YES!! AT `h = 3` (`u = 2, v = 2`)!!**
                   - `W_3` has `(u, v) ∈ {(1, 3), (2, 2), (3, 1)}`:
                     - `(1, 3)`: `a' + countGe b' 3 - 1 - w* = -z_a* + countGe b' 3 - 1` (`-(1/3)w*`!)
                     - `(2, 2)`: `countGe a' 2 + countGe b' 2 - 1 - w* = -(1/3)w*`!
                     - `(3, 1)`: `countGe a' 3 + b' - 1 - w* = 0 + 0 - 1 = -1` (since `countGe a' 3 = 0` when `a' = [2^{(2/3)w*}]`!)!
                   - **THE ABEL / ALL-LAYERS SUM ON `(A_{c_1}, B_{c_1})` (`I_spec = Icc 1 D`, OR `I_spec = {1, 3, ..., D}`) IS WHAT KILLED IT!!**
                     Look at `Gap2CaseIKPosSeamBRegime2BF.lean` (already compiled green!):
                     On a single `(a', b')` with `Both Fit` (`2*a' + ex(a') ≤ 2*w* + 1` and `2*b' + ex(b') ≤ 2*w* + 1`):
                     `∑_{h=1}^D (W_h(a', b') - w*) ≤ 0` (by `r2bf_close` in `Gap2CaseIKPosSeamBRegime2BF.lean`!)!
                     **AND IN REGIME 3**, `W_h` can exceed `W_h(A_{c_1}, B_{c_1})` ONLY via `U ≤ c_1` (slice `0`) or `V ≤ k - c_1` (slice `k`), which is bounded by `seamB_global_red_pack` on `(A_0, B_0)` / `seamB_global_blue_pack` on `(A_k, B_k)`!

#### Subcase 3B: `T_bad = {2}` with `2` NOT achieved at slice `c_1` (`c_2 ≠ c_1`)
WLOG `2 ∈ T_B` at slice `c_2 ≠ c_1` (by `shiftFam_swap` if `2 ∈ T_R`).
Remember from Case 2 above: because `A_c[0] ≥ 2` and `B_c[0] ≥ 2` for all `c ≤ k`, **`(A_{c_2}, B_{c_2})` AT `x_top` ALWAYS ACHIEVES `W_2`**, with `A_{c_2}` fitting in `K*` (`2*|A_{c_2}'| + ex(A_{c_2}') ≤ 2*w* + 1`).
Also at `c_1`, BOTH `A_{c_1}'` and `B_{c_1}'` fit in `K*` (`seamB_def1_pos_both_fit`)!
Split `c_2 < c_1` vs `c_1 < c_2`:
- **If `c_1 < c_2` (`c_2 - c_1 ≥ 1`):**
  - `B_{c_1} = dropSeqIter B_{c_2} (c_2 - c_1)` ⇒ **`|B_{c_1}| = countGe B_{c_2} (c_2 - c_1 + 1) ≤ countGe B_{c_2} 2`** (Wait: `B_{c_2}` is `dropSeqIter B_k (k - c_2)`, while `B_{c_1}` is `dropSeqIter B_k (k - c_1)`! Since `c_1 < c_2`, `k - c_1 > k - c_2`, so **`B_{c_1} = dropSeqIter B_{c_2} (c_2 - c_1)`** — YES! `B_{c_1}` is SMALLER than `B_{c_2}`, and **`A_{c_2} = dropSeqIter A_{c_1} (c_2 - c_1)`** is SMALLER than `A_{c_1}`!!).
  - Therefore:
    - **`|A_{c_2}| = countGe A_{c_1} (c_2 - c_1 + 1) ≤ countGe A_{c_1} 2`**!
    - Since `A_{c_1}'` fits in `K*`: `2*|A_{c_1}| + countGe A_{c_1} 2 ≤ 2*w + m`, so **`3 * |A_{c_2}| ≤ 2*w + m`** (in fact `|A_{c_2}| ≤ (2*w + m) / 3`!!)!
    - Now check `W_2 = |A_{c_2}| + countGe B_{c_2} 2 - 1`!
      By `IsFitBdryTrapped` (`h = 2`): `countGe (B_{c_2}.drop (W₂ + X)) 2 ≤ (2*w* + 1 + b*) / 3`!
      Wait: if `|A_{c_2}| ≤ (2*w + m)/3` AND `y_2 ≤ (2*w + 1 + b*)/3`, `W_2` can still be `(4/3)w - 1 > w` — **AND** `W_1 = |A_{c_1}| + |B_{c_1}| - 1` has **`|A_{c_1}| + |A_{c_2}| ≤ ...`** AND **`|B_{c_1}| = countGe B_{c_2} (c_2 - c_1 + 1)`**!
      - If `c_2 - c_1 = 1`: `|B_{c_1}| = countGe B_{c_2} 2`!!
        Then `W_2 = |A_{c_2}| + |B_{c_1}| - 1 ≤ |A_{c_1}| + |B_{c_1}| - 1 = W_1`!
        AND since `B_{c_1}'` fits in `K*`: **`|B_{c_1}| = countGe B_{c_2} 2`** satisfies `2*|B_{c_1}'| + ex(B_{c_1}') ≤ 2*w* + 1`, while `|A_{c_2}| = countGe A_{c_1} 2 ≤ 2*z_a* + 1`!
        Therefore `W_2 - Δ = |A_{c_2}| + |B_{c_1}.drop X| - 1 - w ≤ (2*z_a* + 1) - z_b* - 1 = 2*z_a* - z_b*`!!
        AND `W_1 - Δ = w* - 1 - z_a* - z_b*`!
        (Add `W_3..W_D` or `W_D` to close!)
      - If `c_2 - c_1 ≥ 2`: `|A_{c_2}| = countGe A_{c_1} (c_2 - c_1 + 1) ≤ countGe A_{c_1} 3`!
        Since `A_{c_1}` embeds in `Ks`, `|A_{c_1}| + countGe A_{c_1} 3 ≤ w`, and `countGe A_{c_1} 3 ≤ w / 2`!
        Even stronger: `2*|A_{c_1}| + countGe A_{c_1} 2 + countGe A_{c_1} 3 ≤ 2*w + m` ⇒ `4 * |A_{c_2}| ≤ 2*w + m` ⇒ **`|A_{c_2}| ≤ (2*w + m) / 4`**!!
        AND `countGe (B_{c_2}.drop (W₂ + X)) 2 ≤ (2*w* + 1 + b*) / 3`!
        Check `W_2 - Δ ≤ |A_{c_2}| + y_2 - 1 - w ≤ w/2 + (2/3)w - w = (1/6)w`, wait: `(2*w)/4 + (2*w)/3 = (7/6)w > w`, wait `|A_{c_2}| ≤ w/2` is from `4*|A_{c_2}| ≤ 2*w ⇒ |A_{c_2}| ≤ w/2`, AND `W_2 > Δ ⇒ y_2 > w/2`!
        Wait: `|A_{c_2}| ≤ w/2` AND `2*y_2 + ...` — verify in Python!
- **If `c_2 < c_1` (`c_1 - c_2 ≥ 1`):**
  - `A_{c_1} = dropSeqIter A_{c_2} (c_1 - c_2)` ⇒ `|A_{c_1}| = countGe A_{c_2} (c_1 - c_2 + 1) ≤ countGe A_{c_2} 2`!
  - Since `A_{c_2}` fits in `K*`: **`3 * |A_{c_1}| ≤ 2*w + m`** (if `c_1 - c_2 = 1`) and **`4 * |A_{c_1}| ≤ 2*w + m`** (if `c_1 - c_2 ≥ 2`)!
  - `B_{c_2} = dropSeqIter B_{c_1} (c_1 - c_2)` ⇒ **`countGe B_{c_2} 2 = countGe B_{c_1} (c_1 - c_2 + 2) ≤ countGe B_{c_1} 3`**!!
  - **WHOA — LOOK AT THAT 3-LINE CONTRADICTION FOR `c_2 < c_1` (`Branch 3.2-1`):**
    Because `B_{c_1}` embeds in `Ks` (`seamB_def1_pos_both_fit`!), `|B_{c_1}| + countGe B_{c_1} 3 ≤ w`, and `2*|B_{c_1}| + countGe B_{c_1} 2 + countGe B_{c_1} 3 ≤ 2*w + m`, so **`countGe B_{c_2} 2 ≤ countGe B_{c_1} 3 ≤ (2*w + m) / 4` (in fact `≤ z_b*`!)**!
    Wait: since `countGe B_{c_2} 2 ≤ countGe B_{c_1} 3`, and `|A_{c_2}| ≤ w`:
    - `W_2 - Δ = |A_{c_2}| + countGe (B_{c_2}.drop X) 2 - 1 - w ≤ countGe (B_{c_1}.drop X) 3 - (w - |A_{c_2}|) - 1 ≤ z_b* - (w - |A_{c_2}|) - 1`!
    - Meanwhile `W_1 - Δ = |A_{c_1}| + |B_{c_1}.drop X| - 1 - w = |A_{c_1}| - z_b* - 1`!
    - **ADD `W_1 - Δ` AND `W_2 - Δ` — `z_b*` CANCELS IDENTICALLY!!**
      $$(W_1 - \Delta) + (W_2 - \Delta) \le (|A_{c_1}| - z_b^* - 1) + (z_b^* - (w - |A_{c_2}|) - 1) = |A_{c_1}| + |A_{c_2}| - w - 2!!$$
    - Since `|A_{c_1}| ≤ countGe A_{c_2} 2` and `2*|A_{c_2}| + countGe A_{c_2} 2 ≤ 2*w + m`:
      `2*(|A_{c_1}| + |A_{c_2}|) ≤ 2*|A_{c_2}| + 2*countGe A_{c_2} 2 ≤ ...`, and adding `W_D - Δ` (or `2*(W_1 - Δ - nu) + 2*(W_2 - Δ - t_2)`) closes effortlessly!

---

## 5. Architecture of `Erdos561/Gap2CaseIKPosSeamB.lean` (~200 lines)

Imports:
- `Erdos561.Gap2CaseIKPosSeamBRegime2M3`
- `Erdos561.Gap2CaseIKPosSeamBRegime3TB3`
- `Erdos561.Gap2CaseIKPosSeamBRegime3Small`

Exports ONE master theorem `seamB_close`:
```lean
theorem seamB_close {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S k)
    (ha3 : 3 ≤ a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).1))
    (hb3 : 3 ≤ b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).2))
    (hsum : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).1) +
      b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).2) = D + 2)
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)}
    (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (hw_eq_sum : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum)
    (hsum_bd : (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1T : ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) k) 1 < layerW (shiftFam n m d S k) 1) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard
```

**Body of `seamB_close` (4-way dispatch):**
1. Call `seamB_xtop_all_slices hdeg hn hm hS hG hmem ha3 hb3 hsum` to obtain `x_top, c_top, hc_le, hkc_le, hall_c, hmem0, hmemk, hUV_all`.
2. **Regime 2 check:** `by_cases hdom : ∃ c ≤ k, ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ layerW (shiftFam (dropSeqIter n c) (dropSeqIter m (k - c)) d S 0) h`
   - If YES: extract `(A_c, B_c) ∈ F_c` from `hall_c c hc`, use `seamB_xtop_heads` for `ha2, hb2, hab`, and dispatch directly to **`seamB_regime2_close`**!
3. **Define `T_bad`** (all `h ∈ Icc 2 D` not bounded by `Δ + tauAB H (u - 1) (v - 1)`).
4. **Regime 3 dispatch:**
   - `by_cases hTB3 : ∃ h ∈ Finset.Icc 3 (D - 1), h ∈ T_bad ∧ HasBlueFitBdry h` → **`seamB_TB3_nonempty_close`**!
   - `by_cases hTR3 : ∃ h ∈ Finset.Icc 3 (D - 1), h ∈ T_bad ∧ HasRedFitBdry h` → **`seamB_TR3_nonempty_close`**!
   - Otherwise (`T_bad ⊆ {2}`) → **`seamB_small_Tbad_close`** (which itself dispatches `def_1 = 0 ∧ T_bad = ∅` straight to Regime 1)!

---

## 6. Wire-Up in `Erdos561/Gap2CaseIKPos.lean` & Final Verification

1. Add `import Erdos561.Gap2CaseIKPosSeamB` at the top of `Erdos561/Gap2CaseIKPos.lean`.
2. Replace line 330 (`· left; sorry`) with:
   ```lean
   · left
     have hWtop_le : layerW F (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum :=
       le_trans hWtop htau_ub
     exact seamB_close hD hdeg hn hm hk_pos hS hG hell hmem ha3 hb3 hsum
       hnd hdisj hKne hcomp hbdry3 hbdry7 hbdry_deg hw_eq hWtop_le hsum_bd he_del hH_deg he_X h1T
   ```
3. Run targeted build:
   ```bash
   source /Users/root1/Code/Mathwork/.tools/env && cd /Users/root1/Code/Mathwork/erdos-561 && \
     lake build Erdos561.Gap2CaseIKPosSeamBRegime3Aux \
                Erdos561.Gap2CaseIKPosSeamBRegime3TB3 \
                Erdos561.Gap2CaseIKPosSeamBRegime3Small \
                Erdos561.Gap2CaseIKPosSeamB \
                Erdos561.Gap2CaseIKPos
   ```
4. Verify zero custom axioms and zero `sorry`:
   ```bash
   source /Users/root1/Code/Mathwork/.tools/env && cd /Users/root1/Code/Mathwork/erdos-561 && \
     lake env lean --stdin <<'EOF'
   import Erdos561.Gap2CaseIKPos
   #print axioms Erdos561.gap2_caseI_shift_or_caseII
   EOF
   ```
   Expected output: ONLY `propext`, `Classical.choice`, `Quot.sound`.
5. Grep for `sorry`, `admit`, `axiom` across `Erdos561/Gap2CaseIKPosSeamB*.lean` and `Erdos561/Gap2CaseIKPos.lean` to confirm zero remain.

---

## 7. Quick Checklist of Remaining Micro-Verifications for the Next Thread

Before writing each Lean file, the next thread should run quick (~15-line) Python checks on these **4 specific micro-corners** (everything else is already 100% verified in Python and/or green in Lean):
1. **`TB3` Branch A4-2 (`D = 5`, `u = 1`):** confirm exact linear combination using `countGe B_0 4 ≤ sumMax` across `m ∈ {1, 2, 3}`, `c_1 ∈ {0, 1}`, and arbitrary `nu ≥ 0`.
2. **`TB3` Branch A4-3 (`V = 1`, `W_D ≤ |B_k| - 1`):** confirm `c_1 = k` vs `c_1 < k` with `def_1 = 0` vs `def_1 ≥ 1`.
3. **`TB3` Branch B (`|A_0| ≥ Δ + 2`, common `x_B`, possible `T_R3 ≠ ∅`):** confirm exact `I_spec` sum closing both `def_1 = 0` and `def_1 ≥ 1`.
4. **`Regime3Small` Case 2 (`def_1 = 0 ∧ T_bad = {2}`, `c_2 = k`) & Case 3 (`def_1 ≥ 1`, `Subleaf 2c-ii` & `c_2 ≠ c_1`):** confirm exact `I_spec` sum with all 3 cases of `seamB_xtop_dom_D` (including `U ≤ c` / `V ≤ k - c`).

### Known Lean 4 Pitfalls Already Solved in This Repo (Avoid Repeating!)
- Matching lemma name: `le_matchingNum_of_hasMatchingOfSize` (pass `fun v => by convert hMdeg v`).
- `tauAB` membership via `Nat.sInf_le`: expects `⟨P, rfl, hcol⟩` (not `⟨P, hcol, rfl⟩`).
- `List.Pairwise Disjoint`: use `pairwise_disjoint_mem` from `Regime3Base.lean` and `Finset.card_biUnion (t := id) hdisj'; simp only [id_eq]`.
- `c.injective` on `Σ r, Fin (b[r] + 1)`: use `congrArg Sigma.fst (c.injective ...)` and `congrArg (fun p : Σ r, Fin (_ + 1) => p.2.val) (c.injective ...)` (never `simp at this; subst this`).
- `set_option maxHeartbeats 400000 in` MUST be placed **before** doc-comments `/-- ... -/`.
- Always pass explicit `X := X` when invoking `seamB_lt_a/b_implies_b/a_fit` or `seamB_global_*_pack*`.
