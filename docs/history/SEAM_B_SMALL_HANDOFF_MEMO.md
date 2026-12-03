# Seam B — Regime 3 `Small` (`T_bad ⊆ {2}`) Handoff Memo

**Workspace:** `/Users/root1/Code/Mathwork/erdos-561`
**Status:** 5 modular `.lean` files (1,792 lines total) in `Erdos561/Gap2/CaseIKPos/SeamB/` are complete, `sorry`-free, warning-free, and compiled in Lean 4.33 `module` mode (`lake build Erdos561.Gap2.CaseIKPos.SeamB.Gap2CaseIKPosSeamBRegime3SmallDef0B1`).
**API Index:** Read `Erdos561/Gap2/API_SEAMB.md` + `Erdos561/Engine/API_ENGINE.md` instead of grepping raw `.lean` files. Every new `.lean` file MUST begin with `module`, `public import ...`, `@[expose] public section` (zero `import Mathlib` or `import Mathlib.Tactic`).

---

## 1. Completed & Green Modules (Ready to Import)

1. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallAux.lean`** (439 lines)
   - `seamB_tauAB_le_t2`: `tauAB H u v ≤ tauAB H 0 1` when `u ≥ 1, v ≥ 2` (or via antitone).
   - `seamB_fitBdryRed_zero_m_h1`: Red symmetric partner to `seamB_fitBdryBlue_zero_m_h1`.
   - `seamB_head_ge2_blue_pack_t2_t3` & `seamB_head_ge2_red_pack_t2_t3`: packing bounds when head `≥ 2` tracking `t_2, t_3`.
   - `seamB_h2_xtop_blue_fit`: extracts the Blue fitting-boundary witness at `h = 2` on `(A_c, B_c)` (`c < k`).
   - `seamB_h1_xtop_split`: layer-1 achiever slice `c₁ ≤ k` extraction at `x_top`.

2. **`Erdos561/Gap2CaseIKPosSeamBRegime3IsoTight.lean`** (269 lines)
   - `seamB_th_vertex_isolation_tight` & `seamB_th_vertex_isolation_tight_red`: tightened isolation bound using `1 * bstar` instead of `h * bstar`:
     `a'.length + (h + 1) * countGe b' h + (D - h) * countGe b' D ≤ 2 * w + 2 + tauAB H 0 (h - 1) + bstar`.

3. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallAux2.lean`** (358 lines)
   - `seamB_head_ge2_blue_pack_all` & `seamB_head_ge2_red_pack_all`: head `≥ 2` global packing across all layers `2..D` with **zero `btot`**:
     `2 * (b'.length - t_2) + 2 * (countGe b' 3 - t_3) + ∑ h ∈ Icc 4 D, (countGe b' h - t_h) ≤ 2 * w_tot + Ks.length`.
   - `seamB_wstar_le_of_odd_comps`: `2 * (K_star.card / 2) + D * (Ks.length - 1) ≤ 2 * w_tot`.
   - `seamB_btot_le_Dm1_mul_m`, `seamB_bonus_ge_m`.

4. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallAux2B.lean`** (280 lines)
   - `seamB_head_ge2_blue_pack_t2_th_btot` & `seamB_head_ge2_red_pack_t2_th_btot`: for `2 ≤ a[0]` and `3 ≤ h`,
     `2 * (b'.length - t_2) + (h - 1) * (countGe b' h - t_h) ≤ 2 * w_tot + Ks.length + btot`.

5. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallDef0B1.lean`** (446 lines)
   - Helpers: `seamB_mul_countGe_le_excessSum`, `seamB_countGe_antitone`, `seamB_countGe_dropSeqIter_one`.
   - `seamB_small_def0_branch1`: completely closes `def_1 = 0 ∧ T_bad ⊆ {2}`, `2 ∈ T_bad`, Blue at `(A_c, B_c)` (`c < k`) under `seamB_xtop_dom_D` Case 1 (Branches 1a `u = 1`, 1b `u = 2`, 1c `3 ≤ u` including `v = 1 ∧ A_c[0] = D`, all `D ≥ 5, m ≥ 1`).

---

## 2. Remaining `Small` (`T_bad ⊆ {2}`) Work

1. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallDef0B3.lean`** (not yet written):
   - Closes `def_1 = 0, T_bad = {2}, c < k` in `seamB_xtop_dom_D` Case 3 (`V_D ≤ k - c`, forcing `x_D < x_top` and `r = x_top - x_D ≥ s ≥ 1` on the `h = D` achiever `(a_D, b_D)` from `exists_layerh_achiever_shiftFam`) and `v = 1 ∧ A_c[0] < D`.
   - *Note:* Quick numerical checks showed that using only `(b_D + r ≤ b_k, nuclear bounds (1)+(2) on (a_D, b_D), E_D ≤ 0)` still leaves a small positive gap (`E_2 + E_D - m > 0` for `D = 5, 6, 8`), so one additional already-available inequality (e.g. tighter `A_k`/`B_k` packing or `seamB_no_bdry_at_D` / `tauAB` on the achiever) is needed here.
2. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallDef0.lean`** (not yet written):
   - `seamB_small_def0_empty_close` (`def_1 = 0 ∧ T_bad = ∅`), `k = 1, U = 2, V = 2` handler, and full `seamB_small_def0_close` dispatcher via `shiftFam_swap` + `SmallDef0B1` + `SmallDef0B3`.
3. **`Erdos561/Gap2CaseIKPosSeamBRegime3SmallBF.lean`** (not yet written):
   - Case 3 (`def_1 ≥ 1 ∧ T_bad ⊆ {2}`), covering `T_bad = ∅` and `T_bad = {2}` (`U = c₁ + 1`, `U = c₁ + 2` via `shiftFam_swap`, `U ≤ c₁`, `U ≥ c₁ + 3`).
4. **`Erdos561/Gap2CaseIKPosSeamBRegime3Small.lean`** (not yet written):
   - Thin wrapper exporting `seamB_small_Tbad_close` (dispatches `W_1 ≤ Δ + matchingNum H` vs `Δ + matchingNum H < W_1`).

Once both `Erdos561/Gap2CaseIKPosSeamBRegime3TB3.lean` and `Erdos561/Gap2CaseIKPosSeamBRegime3Small.lean` are green, **`Erdos561/Gap2CaseIKPosSeamB.lean`** (`seamB_close`) can be built and wired into `Erdos561/Gap2CaseIKPos.lean:330`.
