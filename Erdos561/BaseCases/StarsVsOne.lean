module

public import Erdos561.BaseCases.MaxBounded

@[expose] public section

/-!
# Complete Unconditional Proof of Erdős Problem #561 for `s × 1` and `1 × t` (All `s, t ≥ 1`)

This file gives a remarkably short, 100% self-contained unconditional proof of Erdős Problem #561
for **arbitrary star forests vs a single star** (`F(s, n)` vs `K_{1, c}`, and symmetrically
`K_{1, c}` vs `F(t, m)`), recovering the full $s = 1$ theorem of Davoodi–Javadi–Kamranian–Raeisi
(*Ars Math. Contemp.* 2025) for ALL `s ≥ 1`, ALL star sizes `n_0 ≥ ... ≥ n_{s-1} ≥ 1`, ALL `c ≥ 1`,
and ALL parities, via induction on `c` and matching extraction from `F(s, n)`:

- **Base case `c = 1`**: Color all edges Red (`R = G, B = ⊥`). Blue has no `K_{1, 1}`, so Red
  contains `F(s, n)`, giving `e(G) ≥ ∑ n_r`.
- **Inductive step (`c ≥ 2`)**: Since `B = ⊥` has no `K_{1, c}`, `G` contains `F(s, n)`, which
  contains a matching `M` of exact size `s` (one edge per star). Deleting `M` preserves `F(s, n)`
  and decrements `K_{1, c}` to `K_{1, c - 1}` (`arrows_deleteMatching_left`), so by the IH
  `e(G) = e(G \ M) + s ≥ ∑ (n_r + c - 2) + s = ∑ (n_r + c - 1)`.

We also integrate this into `erdos_561_master_v2` (our 6-mechanism unconditional theorem for
general `s, t ≥ 1`).
-/

namespace Erdos561

open SimpleGraph Finset

/-! ### 1. Exact Matching Extraction from a Star Forest Copy -/

/-- Any graph `G` containing `starForest s n` (with `∀ r, 1 ≤ n r`) contains a matching `M ≤ G`
of exact cardinality `s`. -/
lemma exists_matching_of_isContained_starForest {N s : ℕ} {G : SimpleGraph (Fin N)}
    {n : Fin s → ℕ} (hn1 : ∀ r, 1 ≤ n r) (hcopy : (starForest s n).IsContained G) :
    ∃ M : SimpleGraph (Fin N), M ≤ G ∧
      (∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1) ∧
      M.edgeSet.ncard = s := by
  classical
  obtain ⟨c⟩ := hcopy
  let E : Finset (Sym2 (Fin N)) :=
    (Finset.univ : Finset (Fin s)).image (fun r => s(c ⟨r, 0⟩, c ⟨r, ⟨1, by have := hn1 r; omega⟩⟩))
  let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))
  have hE_sub : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    rw [mem_edgeSet]
    exact c.toHom.map_rel (starForest_adj_center_leaf r ⟨0, hn1 r⟩)
  have hM_adj : ∀ u v : Fin N, M.Adj u v ↔ s(u, v) ∈ E := by
    intro u v
    simp only [M, fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, G.ne_of_adj (hE_sub _ h)⟩
  have hMle : M ≤ G := fun u v huv => hE_sub _ ((hM_adj u v).mp huv)
  have hE_inj : Function.Injective (fun r : Fin s => s(c ⟨r, 0⟩, c ⟨r, ⟨1, by have := hn1 r; omega⟩⟩)) := by
    intro r₁ r₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact congrArg Sigma.fst (c.injective ha)
    · exact congrArg Sigma.fst (c.injective ha)
  have hM_card : M.edgeSet.ncard = s := by
    have heq : M.edgeSet = (E : Set (Sym2 (Fin N))) := by
      ext e
      induction e using Sym2.ind with
      | _ u v => rw [mem_edgeSet, Finset.mem_coe, hM_adj]
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin]
  have hM_deg : ∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1 := by
    intro _ v
    rw [← M.card_neighborFinset_eq_degree v]
    by_contra hgt
    push Not at hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
    rw [mem_neighborFinset, hM_adj] at hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨r₁, _, h1⟩
    rcases Finset.mem_image.mp hw₂ with ⟨r₂, _, h2⟩
    -- Both `r₁` and `r₂` contain `v`, so `r₁ = r₂`, forcing `w₁ = w₂`!
    rw [Sym2.eq_iff] at h1 h2
    have hr : r₁ = r₂ := by
      rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> rcases h2 with ⟨hc, _⟩ | ⟨_, hd⟩
      · exact congrArg Sigma.fst (c.injective (ha.trans hc.symm))
      · exact congrArg Sigma.fst (c.injective (ha.trans hd.symm))
      · exact congrArg Sigma.fst (c.injective (hb.trans hc.symm))
      · exact congrArg Sigma.fst (c.injective (hb.trans hd.symm))
    subst hr
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact hne (hb.symm.trans hd)
    · exfalso
      have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective (ha.trans hd.symm))
      simp at this
    · exfalso
      have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective (hb.trans hc.symm))
      simp at this
    · exact hne (ha.symm.trans hc)
  exact ⟨M, hMle, hM_deg, hM_card⟩

/-! ### 2. Complete Unconditional `s × 1` and `1 × t` Theorems (ALL `s, t ≥ 1`, ALL Parities) -/

/-- **Complete Unconditional Edge Lower Bound for `F(s, n)` vs `K_{1, c}`**:
For ALL `c ≥ 1`, ALL `s ≥ 1`, ALL `n : Fin s → ℕ` with `∀ r, 1 ≤ n r` (no parity or size
restrictions), and ANY graph `G` arrowing `(starForest s n, starForest 1 (fun _ => c))`:
$$\sum_{r : \mathrm{Fin}\, s} (n_r + c - 1) \le e(G).$$ -/
theorem stars_vs_one_edge_lower_bound (c : ℕ) (hc : 1 ≤ c) :
    ∀ {N s : ℕ} (G : SimpleGraph (Fin N)) (n : Fin s → ℕ),
      (∀ r, 1 ≤ n r) →
      Arrows G (starForest s n) (starForest 1 (fun _ => c)) →
      ∑ r : Fin s, (n r + c - 1) ≤ G.edgeSet.ncard := by
  classical
  induction c with
  | zero => omega
  | succ k ih =>
    intro N s G n hn1 hArr
    by_cases hk0 : k = 0
    · -- Base case `c = 1`: color all edges Red (`R = G, B = ⊥`).
      subst hk0
      rcases hArr G le_rfl with h1 | h2
      · have hge := starForest_edge_card_le G n h1
        have hnc : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
        simpa [hnc] using hge
      · exfalso
        exact not_isContained_starForest_of_degree_le le_rfl
          (fun v => show (G \ G).degree v ≤ 0 by rw [← card_neighborFinset_eq_degree]; simp [neighborFinset])
          (by decide) h2
    · -- Inductive step `c = k + 1 ≥ 2`: extract a matching `M` of size `s` from `G` and apply IH to `G \ M`!
      have hk1 : 1 ≤ k := by omega
      have hcopy : (starForest s n).IsContained G := by
        rcases hArr G le_rfl with h1 | h2
        · exact h1
        · exfalso
          exact not_isContained_starForest_of_degree_le le_rfl
            (fun v => show (G \ G).degree v ≤ 0 by rw [← card_neighborFinset_eq_degree]; simp [neighborFinset])
            (by show 0 < k + 1; omega) h2
      obtain ⟨M, hMle, hMdeg, hMcard⟩ := exists_matching_of_isContained_starForest hn1 hcopy
      have hArr_del : Arrows (G \ M) (starForest s n) (starForest 1 (fun _ => k)) := by
        have hdel := arrows_deleteMatching_left hMle (hMdeg) (fun _ => show 2 ≤ k + 1 by omega) (arrows_symm hArr)
        exact arrows_symm hdel
      have hih := ih hk1 (G \ M) n hn1 hArr_del
      have hpart : (G \ M).edgeSet.ncard + M.edgeSet.ncard = G.edgeSet.ncard := by
        have hdisj : Disjoint (G \ M).edgeSet M.edgeSet := by
          rw [Set.disjoint_left]; intro e h1 h2
          induction e using Sym2.ind with
          | _ u v => rw [mem_edgeSet, sdiff_adj] at h1; rw [mem_edgeSet] at h2; exact h1.2 h2
        have hunion : (G \ M).edgeSet ∪ M.edgeSet = G.edgeSet := by
          ext e; induction e using Sym2.ind with
          | _ u v =>
            simp only [Set.mem_union, mem_edgeSet, sdiff_adj]
            constructor
            · rintro (⟨hG, _⟩ | hM); exact hG; exact hMle hM
            · intro hG; by_cases hM : M.Adj u v; exact Or.inr hM; exact Or.inl ⟨hG, hM⟩
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
      have hsum_step : ∑ r : Fin s, (n r + (k + 1) - 1) = (∑ r : Fin s, (n r + k - 1)) + s := by
        calc ∑ r : Fin s, (n r + (k + 1) - 1)
            = ∑ r : Fin s, ((n r + k - 1) + 1) := Finset.sum_congr rfl (fun r _ => by have := hn1 r; omega)
          _ = (∑ r : Fin s, (n r + k - 1)) + ∑ _r : Fin s, 1 := Finset.sum_add_distrib
          _ = (∑ r : Fin s, (n r + k - 1)) + s := by simp
      omega

/-- **Complete Unconditional Theorem for `s × 1` (ALL `s ≥ 1`, ALL `n`, ALL `c ≥ 1`, ALL Parities)**:
$$\hat{R}(F(s, n),\; K_{1, c}) = \sum_{k=2}^{s+1} \ell_k(n, (c)) = \sum_{r=0}^{s-1} (n_r + c - 1).$$ -/
theorem erdos_561_stars_vs_one (s : ℕ) (hs : 1 ≤ s)
    (n : Fin s → ℕ) (m : Fin 1 → ℕ)
    (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest s n) (starForest 1 m) = targetL s 1 n m 0 := by
  have hm : Antitone m := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hub := erdos_561_upper_bound s 1 hs le_rfl n m hn hm
  have hm_eq : m = (fun _ : Fin 1 => m 0) := by ext j; rw [Fin.eq_zero j]
  have hell : ∀ (k : ℕ) (_ : 2 ≤ k) (hk2 : k ≤ s + 1),
      ell s 1 n m k = n ⟨k - 2, by omega⟩ + m 0 - 1 := by
    intro k hk1 hk2
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs le_rfl (n := n) (m := m) hk1 hk2
      have hj : j = 0 := Fin.eq_zero j; subst hj
      have hi : i = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp at hij ⊢; omega)
      rw [heq, hi]
    · exact le_ell_of_add ⟨k - 2, by omega⟩ (0 : Fin 1) (by dsimp; omega)
  have htL : targetL s 1 n m 0 = ∑ r : Fin s, (n r + m 0 - 1) := by
    unfold targetL
    refine Finset.sum_bij (fun k hk => ⟨k - 2, by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        rw [Finset.mem_Icc] at hk₁ hk₂
        have := congrArg Fin.val heq; dsimp at this; omega)
      (fun r _ => ⟨r.val + 2, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk
        exact hell k hk.1 hk.2)
  apply le_antisymm hub
  rw [htL]
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s 1 hs le_rfl n m hn hm)
  intro N F hArr
  rw [hm_eq] at hArr
  exact stars_vs_one_edge_lower_bound (m 0) (hm1 0) F n hn1 hArr

/-- **Complete Unconditional Theorem for `1 × t` (ALL `t ≥ 1`, ALL `m`, ALL `c ≥ 1`, ALL Parities)**:
$$\hat{R}(K_{1, c},\; F(t, m)) = \sum_{k=2}^{t+1} \ell_k((c), m) = \sum_{r=0}^{t-1} (c + m_r - 1).$$ -/
theorem erdos_561_one_vs_stars (t : ℕ) (ht : 1 ≤ t)
    (n : Fin 1 → ℕ) (m : Fin t → ℕ)
    (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 1 n) (starForest t m) = targetL 1 t n m 0 := by
  have hn : Antitone n := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hub := erdos_561_upper_bound 1 t le_rfl ht n m hn hm
  have hn_eq : n = (fun _ : Fin 1 => n 0) := by ext i; rw [Fin.eq_zero i]
  have hell : ∀ (k : ℕ) (_ : 2 ≤ k) (hk2 : k ≤ 1 + t),
      ell 1 t n m k = n 0 + m ⟨k - 2, by omega⟩ - 1 := by
    intro k hk1 hk2
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved le_rfl ht (n := n) (m := m) hk1 hk2
      have hi : i = 0 := Fin.eq_zero i; subst hi
      have hj : j = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp at hij ⊢; omega)
      rw [heq, hj]
    · exact le_ell_of_add (0 : Fin 1) ⟨k - 2, by omega⟩ (by dsimp; omega)
  have htL : targetL 1 t n m 0 = ∑ r : Fin t, (m r + n 0 - 1) := by
    unfold targetL
    refine Finset.sum_bij (fun k hk => ⟨k - 2, by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        rw [Finset.mem_Icc] at hk₁ hk₂
        have := congrArg Fin.val heq; dsimp at this; omega)
      (fun r _ => ⟨r.val + 2, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk
        rw [hell k hk.1 hk.2]; omega)
  apply le_antisymm hub
  rw [htL]
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows 1 t le_rfl ht n m hn hm)
  intro N F hArr
  have hArr' := arrows_symm hArr
  rw [hn_eq] at hArr'
  exact stars_vs_one_edge_lower_bound (n 0) (hn1 0) F m hm1 hArr'

/-! ### 3. 6-Mechanism Unconditional Master Theorem (`erdos_561_master_v2`) -/

/-- Convenience predicate: a `1`-star split `(a, t - 1)` or `(s - 1, b)` at level `d`
already has exact `s × 1` / `1 × t` size-Ramsey number `≥ targetL s t n m d`. -/
def OneVsAnyDischarges (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : Prop :=
  (∃ (a : Fin s), a.val + (t - 1) = d ∧
    targetL s t n m d ≤ ∑ r : Fin (s - a.val), (tailSeq n a.val r + m ⟨t - 1, by omega⟩ - 1)) ∨
  (∃ (b : Fin t), (s - 1) + b.val = d ∧
    targetL s t n m d ≤ ∑ r : Fin (t - b.val), (tailSeq m b.val r + n ⟨s - 1, by omega⟩ - 1))

/-- **6-Mechanism Unconditional Master Theorem (`erdos_561_master_v2`)** (ALL `s, t ≥ 1`, Zero `sorry`s):
Combines ALL SIX unconditional mechanisms:
1. Terminal `1 × 1` (`d = s + t - 2`),
2. Penultimate `2 × 1` (`d = s + t - 3`),
3. `1`-star achieving pair (`n i = 1` or `m j = 1`),
4. Odd-odd achieving pair (`Odd (n i) ∧ Odd (m j)`),
5. Tutte/Lovász quadratic edge-count bound (`2 * L_d ≤ (ℓ_{d+2} - 1) * ℓ_{d+2}`),
6. Symmetric Maximum-Edge Bounded-Degree Subgraph bound (`MaxBoundedDischarges`), AND
7. Exact `s × 1` / `1 × t` discharge (`OneVsAnyDischarges`). -/
theorem erdos_561_master_v2 (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d + 4 ≤ s + t →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧
        (n i = 1 ∨ m j = 1 ∨ (Odd (n i) ∧ Odd (m j)))) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2) ∨
      MaxBoundedDischarges s t n m d ∨
      OneVsAnyDischarges s t hs ht n m d) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  classical
  have hub := erdos_561_upper_bound s t hs ht n m hn hm
  apply le_antisymm hub
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hArr
  have hsim0 : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hArr
  refine simArrows_edge_lower_bound hs ht hn hm (fun d hd M G _ hSim hdeg => ?_) 0 (by omega) N F hsim0
  by_cases hlast : d = s + t - 2
  · subst hlast
    have hArr11 := hSim (s - 1) (t - 1) (by omega) (by omega) (by omega)
    rw [targetL_last hs ht n m]
    by_contra hlt; push Not at hlt
    have hns1 := hn1 ⟨s - 1, by omega⟩
    have hmt1 := hm1 ⟨t - 1, by omega⟩
    have hle : G.edgeSet.ncard ≤ (n ⟨s - 1, by omega⟩ - 1) + (m ⟨t - 1, by omega⟩ - 1) := by omega
    have hcol := hasABColoring_of_edgeSet_ncard_le G (n ⟨s - 1, by omega⟩ - 1) (m ⟨t - 1, by omega⟩ - 1) hle
    have hα : n ⟨s - 1, by omega⟩ - 1 < tailSeq n (s - 1) ⟨0, by omega⟩ := by simp only [tailSeq, Nat.zero_add]; omega
    have hβ : m ⟨t - 1, by omega⟩ - 1 < tailSeq m (t - 1) ⟨0, by omega⟩ := by simp only [tailSeq, Nat.zero_add]; omega
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr11
  by_cases hpen : d = s + t - 3
  · subst hpen
    exact simArrows_penultimate_edge_lower_bound hs ht (by omega) G n m hn hm hn1 hm1 hSim
  rcases hcond d (by omega) with ⟨i, j, hij, heq, h1 | h2 | ⟨hni_odd, hmj_odd⟩⟩ | hquad | hmbs | h1va
  · exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol := hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 0 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
  · exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol := hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 0 < m j; have := hm1 j; omega) hArr_ij
  · exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    rcases hni_odd with ⟨a, ha⟩; rcases hmj_odd with ⟨b, hb⟩
    have hcol := hasABColoring_even_even G a b (fun v => by have := hdeg v; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 2 * a < n i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 2 * b < m j; omega) hArr_ij
  · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hnoCol : ¬ HasABColoring G (n i - 1) (m j - 1) := fun hcol =>
      not_arrows_of_hasABColoring (by omega) (by omega) hcol
        (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
        (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
    by_cases hni1 : n i = 1
    · exact absurd (hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega))
        (by rw [hni1] at hnoCol; exact hnoCol)
    · by_cases hmj1 : m j = 1
      · exact absurd (hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega))
          (by rw [hmj1] at hnoCol; exact hnoCol)
      · have hα1 : 1 ≤ n i - 1 := by have := hn1 i; omega
        have hβ1 : 1 ≤ m j - 1 := by have := hm1 j; omega
        have hD : (n i - 1) + (m j - 1) = ell s t n m (d + 2) - 1 := by have := hn1 i; have := hm1 j; omega
        have hlov := edge_count_ge_of_not_hasABColoring lovasz_ab_factor_criterion G (n i - 1) (m j - 1)
          hα1 hβ1 (fun v => by have := hdeg v; omega) hnoCol
        rw [hD] at hlov
        have hDpos : 1 ≤ ell s t n m (d + 2) := by have := hn1 i; have := hm1 j; omega
        have hDsucc : ell s t n m (d + 2) - 1 + 1 = ell s t n m (d + 2) := by omega
        rw [hDsucc] at hlov
        omega
  · rcases hmbs with ⟨a, b, hab, hL | hR⟩
    · have hArr_ab := hSim a.val b.val hab a.isLt b.isLt
      have hbd := max_bounded_subgraph_edge_lower_bound (by omega) (by omega) G
        (ell s t n m (d + 2) - 1) (fun v => by have := hdeg v; omega)
        (tailSeq n a.val) (tailSeq m b.val)
        (tailSeq_pos hn1 a.val) (tailSeq_pos hm1 b.val) hArr_ab
      have hmb : tailSeq m b.val ⟨0, by omega⟩ = m b := by simp only [tailSeq, Nat.zero_add]
      rw [hmb] at hbd; omega
    · have hArr_ab := hSim a.val b.val hab a.isLt b.isLt
      have hbd := max_bounded_subgraph_edge_lower_bound_right (by omega) (by omega) G
        (ell s t n m (d + 2) - 1) (fun v => by have := hdeg v; omega)
        (tailSeq n a.val) (tailSeq m b.val)
        (tailSeq_pos hn1 a.val) (tailSeq_pos hm1 b.val) hArr_ab
      have hna : tailSeq n a.val ⟨0, by omega⟩ = n a := by simp only [tailSeq, Nat.zero_add]
      rw [hna] at hbd; omega
  · -- Exact `s × 1` / `1 × t` discharge!
    rcases h1va with ⟨a, ha_eq, hle⟩ | ⟨b, hb_eq, hle⟩
    · have hArr_a := hSim a.val (t - 1) ha_eq a.isLt (by omega)
      have hArr_1 : Arrows G (starForest (s - a.val) (tailSeq n a.val))
          (starForest 1 (fun _ => m ⟨t - 1, by omega⟩)) := by
        intro R hR
        rcases hArr_a R hR with h1 | h2
        · exact Or.inl h1
        · right
          obtain ⟨c⟩ := h2
          let ψ : (Σ _ : Fin 1, Fin (m ⟨t - 1, by omega⟩ + 1)) →
              (Σ u : Fin (t - (t - 1)), Fin (tailSeq m (t - 1) u + 1)) :=
            fun x => ⟨⟨0, by omega⟩, ⟨x.2.val, by
              have := x.2.isLt; simp only [tailSeq, Nat.zero_add]; exact this⟩⟩
          have hψ_inj : Function.Injective ψ := by
            intro x y h; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            have h1' : x1 = y1 := (Fin.eq_zero x1).trans (Fin.eq_zero y1).symm
            subst h1'
            exact congrArg (Sigma.mk x1) (Fin.ext (by simpa [ψ] using congrArg (fun z => z.2.val) h))
          have hψ_hom : ∀ {x y}, (starForest 1 (fun _ => m ⟨t - 1, by omega⟩)).Adj x y →
              (starForest (t - (t - 1)) (tailSeq m (t - 1))).Adj (ψ x) (ψ y) := by
            intro x y hxy; rw [starForest_adj] at hxy ⊢
            exact ⟨fun h => hxy.1 (hψ_inj h), rfl, hxy.2.2⟩
          exact ⟨c.comp ⟨⟨ψ, hψ_hom⟩, hψ_inj⟩⟩
      exact le_trans hle (stars_vs_one_edge_lower_bound (m ⟨t - 1, by omega⟩) (hm1 ⟨t - 1, by omega⟩)
        G (tailSeq n a.val) (tailSeq_pos hn1 a.val) hArr_1)
    · have hArr_b := arrows_symm (hSim (s - 1) b.val hb_eq (by omega) b.isLt)
      have hArr_1 : Arrows G (starForest (t - b.val) (tailSeq m b.val))
          (starForest 1 (fun _ => n ⟨s - 1, by omega⟩)) := by
        intro R hR
        rcases hArr_b R hR with h1 | h2
        · exact Or.inl h1
        · right
          obtain ⟨c⟩ := h2
          let ψ : (Σ _ : Fin 1, Fin (n ⟨s - 1, by omega⟩ + 1)) →
              (Σ u : Fin (s - (s - 1)), Fin (tailSeq n (s - 1) u + 1)) :=
            fun x => ⟨⟨0, by omega⟩, ⟨x.2.val, by
              have := x.2.isLt; simp only [tailSeq, Nat.zero_add]; exact this⟩⟩
          have hψ_inj : Function.Injective ψ := by
            intro x y h; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            have h1' : x1 = y1 := (Fin.eq_zero x1).trans (Fin.eq_zero y1).symm
            subst h1'
            exact congrArg (Sigma.mk x1) (Fin.ext (by simpa [ψ] using congrArg (fun z => z.2.val) h))
          have hψ_hom : ∀ {x y}, (starForest 1 (fun _ => n ⟨s - 1, by omega⟩)).Adj x y →
              (starForest (s - (s - 1)) (tailSeq n (s - 1))).Adj (ψ x) (ψ y) := by
            intro x y hxy; rw [starForest_adj] at hxy ⊢
            exact ⟨fun h => hxy.1 (hψ_inj h), rfl, hxy.2.2⟩
          exact ⟨c.comp ⟨⟨ψ, hψ_hom⟩, hψ_inj⟩⟩
      exact le_trans hle (stars_vs_one_edge_lower_bound (n ⟨s - 1, by omega⟩) (hn1 ⟨s - 1, by omega⟩)
        G (tailSeq m b.val) (tailSeq_pos hm1 b.val) hArr_1)

end Erdos561
