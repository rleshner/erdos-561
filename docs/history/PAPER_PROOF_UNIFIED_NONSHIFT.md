# Erdős Problem #561 — Unified Paper Proof of Step 3 (Gaps 1, 2, and 3)

**Author**: Robert Leshner  
**AI assistance**: Mathematical exploration and Lean 4 formalization assistance by Antigravity.

---

## Status Summary

- **Gap 1 (Branch II Shift & Mixed $k=0$ Shift, all $D \ge 3$ to $\infty$)**: **100% PROVED ON PAPER AND FORMALIZED UNCONDITIONALLY IN LEAN 4** (`VDTutteBergeCore.lean`, `VDTutteBerge.lean`, `Erdos561MasterV2.lean`, standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`s).
- **Gaps 2 + 3 Unified (`PureBranchIResidual` + `VDNonShiftResidual`, all $D \ge 3$ to $\infty$)**: **Paper proof ~90% locked down** — five core theorems proved completely below; three razor-sharp seams remain to be sealed on paper before writing any Lean.

---

## Section 1. Completed Gap 1 — Exact $V_D$-Tutte–Berge Theorem

**Theorem 1.1 (`exists_vd_small_comps`, formally proved in `VDTutteBerge.lean`)**:  
Let $D \ge 3$, $G$ be a finite simple graph on $N$ vertices with $\Delta(G) \le D$, and suppose $\tau_{1, D-1}(G) \ge 1$. Then there exists a nonempty pairwise-disjoint list $Ks$ of odd connected $V_D$-components (`OddDegDComp G D K`: $|K| = 2 w_K + 1 \ge D + 1$, $\forall v \in K, \deg_G(v) = D$, $b_K := \mathrm{bdryDef}(G, D, K) \le D - 2$, $(D - b_K) \equiv 0 \pmod 2$) such that:
1. $e(G) = D \cdot w_{\mathrm{tot}} + e_{\mathrm{const}} + e(G_{\mathrm{rem}})$, where $w_{\mathrm{tot}} = \sum_{K \in Ks} w_K$, $e_{\mathrm{const}} = \sum_{K \in Ks} (D - b_K)/2$, and $G_{\mathrm{rem}} = G \setminus \bigsqcup_{K \in Ks} E(G[K])$.
2. $\forall K \in Ks, \forall v \in K,\; \deg_{G_{\mathrm{rem}}}(v) \le b_K \le D - 2$.
3. **Global Exact Inequality**:
   $$D \cdot \tau_{1, D-1}(G) \;\le\; 2 \cdot e_{\mathrm{const}}(Ks) \;=\; \sum_{K \in Ks} (D - b_K).$$
   In particular, for all $D \ge 3$ to $\infty$, $\tau_{1, D-1}(G) + 1 \le e_{\mathrm{const}}(Ks)$.

**Corollary 1.2 (`dkFam_step3_vd_shift_close`, formally proved in `VDTutteBerge.lean`)**:  
Whenever `hshift Ks X` holds on $(Ks, X)$ (for ANY $(2, D)$ top-layer achiever — both Pure Branch II and Mixed $k = 0$, all $D \ge 3$ to $\infty$), since $W_{D+1}(F) \le \tau_{1, D-1}(G) \le e_{\mathrm{const}}(Ks)$, `oddDegD_shift_ih_bound` + `sum_layerW_min_bounds` closes $L(F) \le e(G)$ unconditionally in one line.

---

## Section 2. Proved Core Theorems for Unified `¬ hshift` (Gaps 2 + 3)

### Theorem 2.1 — Exact Shift Family `shiftFam n m d S k` & Gap-Excess Dichotomy

*(Counterexample note: Arbitrary finite families $F$ do NOT satisfy $e(G) \ge L(F)$: $G = 3 \cdot C_5$ with $15$ edges arrows $F = \{((1^4),(1^4)), ((2^1,1^5),(2^1)), ((2^2),(2^2))\}$, which has $L(F) = 7 + 6 + 3 = 16 > 15$.)*

For valid sequences $n, m$, integers $d, k \ge 0$, and any nonempty subset $S \subseteq \{0, 1, \dots, d\}$, define:
$$\mathrm{shiftFam}(n, m, d, S, k) := \big\{\, (\mathrm{dropSeqIter}(n.\mathrm{drop}\, x, c),\; \mathrm{dropSeqIter}(m.\mathrm{drop}(d - x), k - c)) \;\big|\; x \in S,\; c \le k \,\big\}$$
(retaining nonempty pairs).

1. **Base case $D = 2$ ($\ell_2 = 3, \Delta(G) \le 2$)**: Holds **verbatim** for every nonempty $S \subseteq \{0, \dots, d\}$ by the exact proof of `base_ell2_eq_three_dkFam`.
2. **Step 1 ($\Delta(G) \ge \ell_2$)**: $S \mapsto S \oplus \{0, 1\}$, $d \mapsto d + 1$, dropping $L$ by at most $\ell_2$.
3. **Step 2 ($\nu(G) \ge \mathrm{lenFam}$)**: $k \mapsto k + 1$ (same $S$), dropping $L$ by $\mathrm{lenFam}$.
4. **Step 3 Zero-`hshift` Shift**: Deleting edge-disjoint $(Ks, X)$ of total weight $\Delta = w_{\mathrm{tot}} + r$ sends $S \mapsto S' := S \oplus \mathrm{Achievable}(Ks, X)$, $d \mapsto d + \Delta$, unconditionally.
5. **Exact Gap-Excess Dichotomy**: Let $g$ be the maximum number of consecutive integers missing from $\mathrm{Achievable}(Ks, X) \subseteq [0, \Delta]$. For every layer $h \in \{1, \dots, D\}$:
   $$W_h(F) - W_h(F') > \Delta \implies \Delta < W_h(F) \le \Delta + g \;\land\; c_a(u) \le \Delta \;\land\; c_b(v) \le \Delta.$$

---

### Theorem 2.2 — Multi-Level $V_j$ / Lovász Extraction ($j = D, D-1, \dots, 2$)

Starting from $G_D := G$, at each level $j = D, D-1, \dots, 2$ with $\Delta(G_j) \le j$:
1. For any layer-$(j+1)$ achiever $(\alpha_j, \beta_j)$ with $\alpha_j + \beta_j = j$, extract pairwise-disjoint `OddDegDComp G_j j` components $Ks^{(j)}$ with $\tau_{\alpha_j, \beta_j}(G_j) \le e_{\mathrm{const}}^{(j)}$ (using $\Delta \le j$ if $0$, `hasABColoring_even_even` if both even, `exists_vd_small_comps` / odd cycles if $\min = 1$, `iterated_lovasz_extraction` if both $\ge 2$ with one odd).
2. Extract greedy degree-$j$ vertices $Y_j$ from $G_j' = \mathrm{delIntEdgesList}(G_j, Ks^{(j)})$ and set $G_{j-1} := G_j' - Y_j$ ($\Delta(G_{j-1}) \le j - 1$).
3. Since star absorption counts (`Finset.card_biUnion_le`) only require edge-disjointness across levels, for every $t \in \{1, \dots, D\}$ with $\Delta_t := \sum_{j=t}^D (w^{(j)} + |Y_j|)$:
   $$e(G) \;\ge\; t \cdot \Delta_t \;+\; \sum_{h = t + 1}^D \big(\Delta_h + e_{\mathrm{const}}^{(h - 1)}\big) \;+\; e_{\mathrm{const}}^{(D)} \;+\; e(G_{t - 1}).$$

---

### Theorem 2.3 — Exact Gap Structure Lemma (Unifies Type A and Type B)

Let $(L, R)$ be ANY gap of $\mathrm{Achievable}(Ks, X)$ (consecutive elements $L < R$ with no element strictly between them) containing $(\Delta - t, s)$, i.e., $L \le \Delta - t < s \le R$.
1. Since $R - 1 \notin \mathrm{Achievable}$, any realization $R = w(Ks_R) + |X_R|$ has $X_R = \emptyset$ (all $r$ vertices of $X$ are in Blue).
2. Pick any $K^* \in Ks_R$ (nonempty since $R > L \ge 0$), and set $Ks_1 := Ks_R \setminus \{K^*\}$, $Ks_2 := Ks \setminus Ks_R$. Moving $K^*$ to Blue and all of $X$ to Red gives $R - w(K^*) + r \in \mathrm{Achievable}$; since $R - w(K^*) + r < R$, we must have $R - w(K^*) + r \le L$, hence $w(K^*) \ge (R - L) + r$.
3. Letting $W_1 := w(Ks_1)$, $W_2 := w(Ks_2)$, $w^* := w(K^*)$, $s' := s - W_1$, and $t' := t - (W_2 + r)$:
   $$1 \le s' \le w^*, \qquad 1 \le t' \le w^* - r, \qquad s' + t' - 1 > w^*.$$
Thus **every** multi-component gap (both Type A and Type B) reduces cleanly to a single giant component $K^*$ of weight $w^*$ after putting $Ks_1$ in Red and $Ks_2 \cup X$ in Blue.

---

### Theorem 2.4 — Boundary-Free Vertex-Isolation on $K^*$ (All $b_K \ge 0$, All $q \ge 1$, All $H \neq \emptyset$)

In the setup of Theorem 2.3, let $H := G_{\mathrm{rem}} - X$ and $\nu_H := \nu(H)$.
- Suppose $\nu_H < t'$. Pick ANY subset $U \subseteq K^*$ of size $u := t' - 1 - \nu_H \in [0, w^* - 1]$.
- Color $E(Ks_2) \cup E(X) \cup E(H) \cup E_{K^*}(U)$ **Blue**, and $E(Ks_1) \cup E(K^* \setminus U)$ **Red**.
- **Blue**: Every boundary edge of $K^*$ lies in $G_{\mathrm{rem}} = E(X) \cup E(H)$, so it is already accounted for in $r + \nu_H$ (**zero boundary loss from $b^* > 0$!**). Hence Blue has at most $W_2 + r + \nu_H + u = t - 1 < t$ disjoint stars — no Blue copy of $b$.
- **Red**: All boundary edges of $K^*$ are Blue, so no Red edge leaves $K^* \setminus U$. At most $W_1$ stars of $a$ touch $E(Ks_1)$, so the remaining $s'$ stars (dominating $a' := a.\mathrm{drop}\, W_1$) lie wholly inside $K^* \setminus U$:
  $$s' + S_{a'} + t' \;\le\; 2 w^* + 2 + \nu_H.$$
- Symmetrically, if $\nu_H < s'$, with $b' := b.\mathrm{drop}(W_2 + r)$:
  $$s' + S_{b'} + t' \;\le\; 2 w^* + 2 + \nu_H.$$

**Immediate Corollary (Gap 3, Case I, $B \neq \emptyset$, ALL $D \ge 3$, ALL $b_K \ge 0$, ALL $H \neq \emptyset$, ALL $W_{D+1} \ge 1$)**:  
If $a[0] = D$, $b[0] = 2$, $c_b(2) = 1$, $q = 1$, and $B := \{h \in [2, D] \mid c_a(h - 1) > c_a(h) + t - 1\} \neq \emptyset$, then $t \le s - 1$, $3 t + 2 \le 2 s + t \le 2 w + 2 + \nu_H$, and:
$$\sum_{h = 1}^D W_h(a, b) \le S_a + (D - 1)(t - 1) + (s - 1) \le 2 w + (D - 2) t + \nu_H - D + 2 \le \frac{2 D + 2}{3} w + \frac{D + 1}{3} \nu_H - D + 2 \le D w + \nu_H$$
since $D \ge 3$ and $\nu_H < t \le w$.

---

### Theorem 2.5 — 5-Line Independent-Set Edge Bound for Gap 3 (All $D \ge 3$, All $G$)

Let $G$ be ANY graph with $\Delta(G) \le D$ and $G \to (a, b)$ with $a[0] = D$.
1. Let $I$ be ANY maximal independent set of $G[V_D]$. If $|I| \le |b| - 1$, coloring edges incident to $I$ Blue and $G - I$ Red gives $\Delta(\mathrm{Red}) \le D - 1 < D$ (no Red $a$) and $\le |I| < |b|$ Blue stars (no Blue $b$), contradiction. Thus $|I| \ge |b|$.
2. Moreover, if $I$ is a **maximum** independent set of $G[V_D]$, picking $I' \subseteq I$ of size $|b| - 1$ forces $G - I'$ to contain a Red copy of `starForestL a`, whose $c_a(D)$ centers of $K_{1, D}$ have zero neighbors in $I'$ and are pairwise non-adjacent, so $\alpha(G[V_D]) \ge |b| + c_a(D) - 1$.
3. Since $I' \subseteq V_D$ is an independent set of degree-$D$ vertices, deleting $I'$ deletes **exactly** $D(|b| - 1)$ edges, and $G - I' \supseteq \mathrm{starForestL}\, a$ has at least $S_a = \sum_{i = 0}^{|a| - 1} a[i]$ edges:
   $$e(G) \;\ge\; D(|b| - 1) + \sum_{i = 0}^{|a| - 1} a[i]. \qquad (\clubsuit\clubsuit)$$
4. **Closure of $B = \emptyset, W_{D + 1} = 1$ (ALL $D \ge 3$, ALL $G$)**:
   When $B = \emptyset$ and $W_{D + 1} = 1$ ($c_a(D) = c_b(2) = 1$), $L(a, b) = D(|b| - 1) + S_a + 1$. If $e(G - I') = S_a$, then $G - I' = \mathrm{starForestL}\, a$ has a unique $K_{1, D}$ center $v_0 \in I \setminus I'$. Swapping any $x \in I'$ with $v_0$ yields $G - I^*$ also isomorphic to $\mathrm{starForestL}\, a$, forcing every $x \in I'$ to be adjacent only to leaves of $v_0$ or isolated vertices of $(G - I') \setminus \{v_0\}$. Hence $G$ is **bipartite**, so König's line coloring theorem gives a $(1, D - 1)$-coloring of $G$, contradicting $\tau_{1, D - 1}(G) \ge 1$. Thus $e(G - I') \ge S_a + 1$, giving $e(G) \ge D(|b| - 1) + S_a + 1 = L(a, b)$. $\square$

---

## Section 3. Exact Three Remaining Paper Seams to Seal Before Writing Lean

1. **Seam 1 (Gap 3, Case I, $B = \emptyset$, $W_{D + 1} \ge 2$)**:
   Boost Theorem 2.5 from $e(G) \ge D(t - 1) + S_a$ to $e(G) \ge D(t - 1) + S_a + W_{D + 1}$ (or combine selective component dropping from `VDTutteBerge`, where $e_{\mathrm{const}}(Ks \setminus \{K^*\}) \ge W_{D + 1}$ for all $D \ge 4, W_{D+1} \ge 2$ and all $D = 3, W_4 \ge 1$, with Theorem 2.4 on $K^*$).
2. **Seam 2 (Gap 2, Case I, $D \ge 5$, $3 \le a_1, b_1 \le D - 1$, $s', t' \le w^*$)**:
   Write a clean, general algebraic proof (replacing the 5-combination check at $D = 5$ and tightening the 2-level convexity decomposition at the top level $a_1, b_1$) that Theorem 2.4 (+ Engine B if needed) implies $\sum_{h = 1}^D W_h(a, b) \le D w^* + \nu_H$ for ALL $D \ge 5$ (and handle $\nu_H \ge \min(s', t')$ cleanly).
3. **Seam 3 (Case II: $W_1(F) > \Delta + g$, intermediate layer(s) $h^* \in [2, D]$ trapped in $(\Delta, \Delta + g]$)**:
   Prove cleanly that Multi-Level Extraction + `shiftFam` (Theorem 2.2 + Theorem 2.1) closes all Case II instances (eliminating any remaining Case 2 of Universal $\tau$-Drop / lower-level band traps).
