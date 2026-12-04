module

public import Erdos561.Core.Reductions

@[expose] public section

/-!
# A star forest versus a single star

Deleting one edge from each red star decreases the blue star size by one and costs exactly
one edge per red component. Induction gives the edge lower bound and hence the Ramsey formula
of Davoodi, Javadi, Kamranian and Raeisi (*Ars Math. Contemp.*, 2025) for this case.
-/

namespace Erdos561

open SimpleGraph Finset

/-- Any copy of `starForest s n` in `R` uses at least `∑ r : Fin s, n r` edges of `R`. -/
lemma starForest_edge_card_le {N s : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj]
    (n : Fin s → ℕ) (hcopy : (starForest s n).IsContained R) :
    ∑ r : Fin s, n r ≤ R.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  exact starForest_edgeSet_ncard_le hcopy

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
    intro N s G n hn hArr
    have red : (starForest s n).IsContained G := by
      refine (hArr G le_rfl).resolve_right ?_
      exact not_isContained_starForest_of_degree_le le_rfl (α := 0) (C := G \ G)
        (fun v => by simp) (Nat.zero_lt_succ k)
    cases k with
    | zero =>
      simpa only [Nat.add_sub_cancel, ← Set.ncard_coe_finset, coe_edgeFinset] using
        starForest_edge_card_le G n red
    | succ k =>
      obtain ⟨M, sub, degree, card⟩ := exists_matching_of_isContained_starForest hn red
      have remaining := arrows_symm (arrows_deleteMatching_left sub degree
        (fun _ : Fin 1 => by omega : ∀ _ : Fin 1, 2 ≤ k + 2) (arrows_symm hArr))
      have lower := ih (Nat.succ_pos k) (G \ M) n hn remaining
      have partition := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono sub)
      rw [← edgeSet_sdiff, card] at partition
      simp only [Nat.add_succ, Nat.succ_sub_one] at lower ⊢
      simp only [Nat.succ_eq_add_one, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one] at lower ⊢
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

lemma sizeRamsey_starForest_swap {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) :
    sizeRamsey (starForest s a) (starForest t b) = sizeRamsey (starForest t b) (starForest s a) := by
  unfold sizeRamsey; congr 1; ext e; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨N, F, h1, h2⟩ => ⟨N, F, h1, arrows_symm h2⟩, fun ⟨N, F, h1, h2⟩ => ⟨N, F, h1, arrows_symm h2⟩⟩

lemma targetL_zero_swap {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (a : Fin s → ℕ) (b : Fin t → ℕ) :
    targetL s t a b 0 = targetL t s b a 0 := by
  unfold targetL
  have hcomm : s + t = t + s := add_comm s t
  rw [hcomm]
  refine Finset.sum_congr rfl (fun k hk => ?_); rw [Finset.mem_Icc] at hk
  apply le_antisymm
  · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := a) (m := b) (k := k) hk.1 (by omega)
    rw [heq]; have := le_ell_of_add (s := t) (t := s) (n := b) (m := a) (k := k) j i (by omega); omega
  · obtain ⟨j, i, hij, heq⟩ := ell_achieved ht hs (n := b) (m := a) (k := k) hk.1 hk.2
    rw [heq]; have := le_ell_of_add (s := s) (t := t) (n := a) (m := b) (k := k) i j (by omega); omega

/-- **Complete Unconditional Theorem for `1 × t` (ALL `t ≥ 1`, ALL `m`, ALL `c ≥ 1`, ALL Parities)**:
$$\hat{R}(K_{1, c},\; F(t, m)) = \sum_{k=2}^{t+1} \ell_k((c), m) = \sum_{r=0}^{t-1} (c + m_r - 1).$$ -/
theorem erdos_561_one_vs_stars (t : ℕ) (ht : 1 ≤ t)
    (n : Fin 1 → ℕ) (m : Fin t → ℕ)
    (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 1 n) (starForest t m) = targetL 1 t n m 0 := by
  rw [sizeRamsey_starForest_swap n m, targetL_zero_swap le_rfl ht n m]
  exact erdos_561_stars_vs_one t ht m n hm hm1 hn1

end Erdos561
