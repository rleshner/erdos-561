module

public import Erdos561.BaseCases.GeneralLovaszPeel
public import Erdos561.BaseCases.StarsVsOne

@[expose] public section

/-!
# Universal $D = 2$ Theorem for Erdős Problem #561 (ALL $s, t \ge 1$)

This module proves Erdős Problem #561 unconditionally for **all** $s, t \ge 1$ whenever
$n_1 = m_1 = 2$ (so $D = n_1 + m_1 - 2 = 2$), retiring all bespoke $D = 2$ casework:

$$\hat{R}(F(s, (2^p, 1^{s-p})),\; F(t, (2^q, 1^{t-q}))) = s + t + p + q + \max(p + t, q + s) - 3.$$

## Proof Outline
1. **Exact $D = 2$ Target Formula (`targetL_D2_formula`)**:
   `targetL s t n m 0 = s + t + p + q + max (p + t) (q + s) - 3`.
2. **1-Step Degree-3 Vertex Deletion**:
   Whenever $\exists v, 3 \le d_G(v)$, deleting $v$ on the side with $\ge 2$ copies of $2$
   (or either side when $p = q = 1$, using `erdos_561_matching_left`) drops `targetL` by
   at most $3$, reducing immediately to $\Delta(G) \le 2$.
3. **Path/Cycle Classification of $\Delta(G) \le 2$ Components (`deg_le_two_comp_path_or_cycle`)**:
   Every connected component $C$ of size $k = |C|$ is either a path ($e(C) = k - 1$) or a
   cycle ($k \ge 3$, $e(C) = k$). Setting $\nu(C) = \lfloor k / 2 \rfloor$, every component
   satisfies $e(C) + \mathbf{1}_{\text{OddPath}}(C) = 2\nu(C) + \mathbf{1}_{\text{OddCycle}}(C)$.
4. **Three Universal $\Delta(G) \le 2$ Bounds**:
   - **Odd-cycle lower bound (`deg_le_two_oddCycles_ge`)**: $p + q - 1 \le r$ (1-Vertex-Peel).
   - **$P_5$-Blue alternating bound (`deg_le_two_p5_blue_bound`)**:
     $2s + p + 3(q - 1) + o \le e(G)$.
   - **Unified greedy split bound (`deg_le_two_nu_bound`)**: ordering even-length paths,
     then odd cycles, then even cycles & odd-length paths into Red up to $s - 1$ (splitting
     at most one component via `i < 2 * a` Red, `i ≥ 2 * a` Blue) shows either
     $s + t - 1 \le \sum \nu(C)$, or $\sum \nu(C) = s + t - 2$ with
     $r = p + q - 1$ and $s + q \le \sum_{C \in \text{EvenPaths} \cup \text{OddCycles}} \nu(C)$,
     which contradicts $o = t - q - 1$.
-/

namespace Erdos561

open SimpleGraph Finset

section UniversalD2
open Classical

/-! ### Part 1: Exact Closed Form for `targetL` when `n 0 = 2, m 0 = 2` -/

private lemma sizeRamsey_symm_gen {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) :
    sizeRamsey (starForest s a) (starForest t b) = sizeRamsey (starForest t b) (starForest s a) := by
  unfold sizeRamsey; congr 1; ext e; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨N, F, h1, h2⟩ => ⟨N, F, h1, arrows_symm h2⟩, fun ⟨N, F, h1, h2⟩ => ⟨N, F, h1, arrows_symm h2⟩⟩

private lemma targetL_symm_gen {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (a : Fin s → ℕ) (b : Fin t → ℕ) :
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

private lemma antitone_two_iff_lt {s : ℕ} {n : Fin s → ℕ} (hn : Antitone n)
    (hn1 : ∀ i, 1 ≤ n i) (hn2 : ∀ i, n i ≤ 2) :
    let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
    ∀ i : Fin s, n i = 2 ↔ i.val < p := by
  intro p
  have hprefix : Finset.univ.filter (fun i : Fin s => n i = 2) =
      Finset.univ.filter (fun i : Fin s => i.val < p) := by
    by_cases hp0 : p = 0
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp0, Nat.not_lt_zero, iff_false]
      intro h
      have hpos : 0 < p := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    · have hlt : ∀ i : Fin s, i.val < p → n i = 2 := by
        intro i hi
        by_contra hne
        have hsub : Finset.univ.filter (fun j : Fin s => n j = 2) ⊆ Finset.univ.filter (fun j : Fin s => j.val < i.val) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; push Not at hge
          have := hn (show i ≤ j from hge); have := hn1 i; have := hn2 i; omega
        have hcard := Finset.card_le_card hsub
        have hlt_card : (Finset.univ.filter (fun j : Fin s => j.val < i.val)).card = i.val := by
          have him : (Finset.univ.filter (fun j : Fin s => j.val < i.val)).image Fin.val = Finset.range i.val := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, hjeq⟩ => hjeq ▸ hj, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
        change p ≤ _ at hcard; omega
      have hcard_eq : (Finset.univ.filter (fun i : Fin s => i.val < p)).card = p := by
        have hp_le : p ≤ s := by
          calc p ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = s := by simp
        have him : (Finset.univ.filter (fun i : Fin s => i.val < p)).image Fin.val = Finset.range p := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨j, hj, hjeq⟩ => hjeq ▸ hj, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
      symm
      exact Finset.eq_of_subset_of_card_le
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt i (Finset.mem_filter.mp hi).2⟩)
        (by rw [hcard_eq])
  intro i
  have := Finset.ext_iff.mp hprefix i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this

/-- **Exact Closed Form for $D = 2$**:
For all $s, t \ge 1$ and antitone $n, m$ with values in $\{1, 2\}$ and $n_0 = m_0 = 2$,
`targetL s t n m 0 = s + t + p + q + max (p + t) (q + s) - 3`. -/
theorem targetL_D2_formula {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2) :
    let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
    targetL s t n m 0 = s + t + p + q + max (p + t) (q + s) - 3 := by
  intro p q
  have hn2 : ∀ i, n i ≤ 2 := fun i => le_trans (hn (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)) (le_of_eq hn0)
  have hm2 : ∀ j, m j ≤ 2 := fun j => le_trans (hm (show (⟨0, ht⟩ : Fin t) ≤ j from Nat.zero_le _)) (le_of_eq hm0)
  have hp_iff := antitone_two_iff_lt hn hn1 hn2
  have hq_iff := antitone_two_iff_lt hm hm1 hm2
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hp_le : p ≤ s := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have hq_le : q ≤ t := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have hell : ∀ k ∈ Finset.Icc 2 (s + t),
      ell s t n m k = 1 + (if k ≤ p + q then 1 else 0) + (if k ≤ max (p + t) (q + s) then 1 else 0) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    obtain ⟨i0, j0, hij0, heq0⟩ := ell_achieved hs ht (n := n) (m := m) hk.1 hk.2
    have hni0 := hn1 i0; have hni0' := hn2 i0; have hmj0 := hm1 j0; have hmj0' := hm2 j0
    by_cases hk1 : k ≤ p + q
    · have hk2 : k ≤ max (p + t) (q + s) := by omega
      rw [if_pos hk1, if_pos hk2]
      apply le_antisymm
      · omega
      · let a := min (p - 1) (k - 2)
        let b := k - 2 - a
        have ha : a < s := by omega
        have hb : b < t := by omega
        have hna : n ⟨a, ha⟩ = 2 := (hp_iff ⟨a, ha⟩).mpr (by dsimp [a]; omega)
        have hmb : m ⟨b, hb⟩ = 2 := (hq_iff ⟨b, hb⟩).mpr (by dsimp [a, b]; omega)
        have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) (k := k) ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp [a, b]; omega)
        omega
    · rw [if_neg hk1]
      by_cases hk2 : k ≤ max (p + t) (q + s)
      · rw [if_pos hk2]
        apply le_antisymm
        · by_contra hgt
          have h3 : n i0 = 2 ∧ m j0 = 2 := by omega
          have hi_lt := (hp_iff i0).mp h3.1
          have hj_lt := (hq_iff j0).mp h3.2
          omega
        · by_cases hpt : k ≤ p + t
          · let a := min (p - 1) (k - 2)
            let b := k - 2 - a
            have ha : a < s := by omega
            have hb : b < t := by omega
            have hna : n ⟨a, ha⟩ = 2 := (hp_iff ⟨a, ha⟩).mpr (by dsimp [a]; omega)
            have hmb : 1 ≤ m ⟨b, hb⟩ := hm1 ⟨b, hb⟩
            have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) (k := k) ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp [a, b]; omega)
            omega
          · have hqs : k ≤ q + s := by omega
            let b := min (q - 1) (k - 2)
            let a := k - 2 - b
            have ha : a < s := by omega
            have hb : b < t := by omega
            have hna : 1 ≤ n ⟨a, ha⟩ := hn1 ⟨a, ha⟩
            have hmb : m ⟨b, hb⟩ = 2 := (hq_iff ⟨b, hb⟩).mpr (by dsimp [b]; omega)
            have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) (k := k) ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp [a, b]; omega)
            omega
      · rw [if_neg hk2]
        apply le_antisymm
        · by_contra hgt
          have hge2 : n i0 = 2 ∨ m j0 = 2 := by omega
          rcases hge2 with hni | hmj
          · have hi_lt := (hp_iff i0).mp hni; have := j0.isLt; omega
          · have hj_lt := (hq_iff j0).mp hmj; have := i0.isLt; omega
        · omega
  unfold targetL
  rw [Finset.sum_congr rfl hell, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _k ∈ Finset.Icc 2 (s + t), 1 = s + t - 1 := by simp [Nat.card_Icc]
  have h2 : ∑ k ∈ Finset.Icc 2 (s + t), (if k ≤ p + q then 1 else 0) = p + q - 1 := by
    rw [Finset.sum_boole]
    have hEq : (Finset.Icc 2 (s + t)).filter (fun k => k ≤ p + q) = Finset.Icc 2 (p + q) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq]; simp [Nat.card_Icc]
  have h3 : ∑ k ∈ Finset.Icc 2 (s + t), (if k ≤ max (p + t) (q + s) then 1 else 0) = max (p + t) (q + s) - 1 := by
    rw [Finset.sum_boole]
    have hEq : (Finset.Icc 2 (s + t)).filter (fun k => k ≤ max (p + t) (q + s)) = Finset.Icc 2 (max (p + t) (q + s)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq]; simp [Nat.card_Icc]
  rw [h1, h2, h3]
  omega

/-! ### Part 2: Path/Cycle Classification of Connected Components with `Δ(G) ≤ 2` -/

/-- A connected component `C` of a `Δ(G) ≤ 2` graph is parameterized as either a **Path**
or a **Cycle** on `Fin k` (`k = C.supp.ncard`). -/
def IsPathComp {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) : Prop :=
  ∃ f : Fin C.supp.ncard ≃ C.supp,
    ∀ i j : Fin C.supp.ncard, G.Adj (f i).1 (f j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

def IsCycleComp {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) : Prop :=
  3 ≤ C.supp.ncard ∧ ∃ f : Fin C.supp.ncard ≃ C.supp,
    ∀ i j : Fin C.supp.ncard, G.Adj (f i).1 (f j).1 ↔
      (i.val + 1) % C.supp.ncard = j.val ∨ (j.val + 1) % C.supp.ncard = i.val

/-- Helper: a valid simple path list in `C.supp`. -/
def IsSimplePathList {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent)
    (l : List (Fin N)) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ C.supp) ∧
    ∀ (i : ℕ) (h : i + 1 < l.length), G.Adj l[i] l[i + 1]

/-- **Longest-Path Classification for `Δ(G) ≤ 2`**:
Every connected component `C` of a graph with `Δ(G) ≤ 2` is either a Path or a Cycle. -/
theorem deg_le_two_comp_path_or_cycle {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    IsPathComp G C ∨ IsCycleComp G C := by
  -- Every valid simple path has length ≤ N (since Nodup in Fin N)
  have hlen_le : ∀ l : List (Fin N), IsSimplePathList G C l → l.length ≤ N := by
    intro l hl
    have h1 : l.toFinset.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup hl.2.1, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  obtain ⟨v0, hv0⟩ := C.exists_rep
  have hv0C : v0 ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv0
  have hex_len : ∃ m : ℕ, ∃ l : List (Fin N), IsSimplePathList G C l ∧ l.length = m :=
    ⟨1, [v0], ⟨by simp, by simp, fun v hv => by simp at hv; exact hv ▸ hv0C, fun i hi => by simp at hi⟩, rfl⟩
  let S_len : Finset ℕ := (Finset.range (N + 1)).filter (fun m => ∃ l : List (Fin N), IsSimplePathList G C l ∧ l.length = m)
  have hS_ne : S_len.Nonempty := by
    obtain ⟨m, l, hl, rfl⟩ := hex_len
    exact ⟨l.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le l hl)), l, hl, rfl⟩⟩
  let M := S_len.max' hS_ne
  have hM_mem : M ∈ S_len := Finset.max'_mem S_len hS_ne
  obtain ⟨p, hp, hp_len⟩ := (Finset.mem_filter.mp hM_mem).2
  have hp_max : ∀ l : List (Fin N), IsSimplePathList G C l → l.length ≤ p.length := by
    intro l hl
    have hl_mem : l.length ∈ S_len := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le l hl)), l, hl, rfl⟩
    rw [hp_len]; exact Finset.le_max' S_len l.length hl_mem
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp.1
  -- Every neighbor of any vertex in `p` must also be in `p`!
  have hclosed : ∀ (i : Fin p.length) (w : Fin N), G.Adj p[i.val] w → w ∈ p := by
    intro i w hadj
    by_contra hnot
    have hwC : w ∈ C.supp := by
      have hiC := hp.2.2.1 p[i.val] (List.getElem_mem _)
      rw [ConnectedComponent.mem_supp_iff] at hiC ⊢
      exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hiC
    by_cases hi0 : i.val = 0
    · -- Prepend `w` to `p`
      have hne : w :: p ≠ [] := by simp
      have hnd : (w :: p).Nodup := List.nodup_cons.mpr ⟨hnot, hp.2.1⟩
      have hadj0 : G.Adj w p[0] := by simpa [hi0] using hadj.symm
      have hl : IsSimplePathList G C (w :: p) := ⟨hne, hnd,
        fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; exact hwC; exact hp.2.2.1 v hv',
        fun j hj => by
          cases j with
          | zero => exact hadj0
          | succ j' => exact hp.2.2.2 j' (by simp at hj; omega)⟩
      have := hp_max (w :: p) hl; simp at this
    · by_cases hi_last : i.val + 1 = p.length
      · -- Append `w` to `p`
        let p' := p ++ [w]
        have hnd : p'.Nodup := List.nodup_append.mpr ⟨hp.2.1, List.nodup_singleton w,
          fun a ha b hb => by simp at hb; subst hb; intro h; subst h; exact hnot ha⟩
        have hl : IsSimplePathList G C p' := ⟨by simp [p'], hnd,
          fun v hv => by rcases List.mem_append.mp hv with h1 | h2; exact hp.2.2.1 v h1; simp at h2; exact h2 ▸ hwC,
          fun j hj => by
            simp only [p', List.length_append, List.length_singleton] at hj
            by_cases hj' : j + 1 < p.length
            · simp only [p', List.getElem_append_left (by omega : j < p.length), List.getElem_append_left hj']
              exact hp.2.2.2 j hj'
            · have hjeq : j = p.length - 1 := by omega
              have h1 : p'[j] = p[i.val] := by
                simp only [p', List.getElem_append_left (by omega : j < p.length)]
                congr 1; omega
              have h2 : p'[j + 1] = w := by
                simp only [p', List.getElem_append_right (by omega : p.length ≤ j + 1)]
                have hidx : j + 1 - p.length = 0 := by omega
                simp [hidx]
              rw [h1, h2]; exact hadj⟩
        have := hp_max p' hl; simp [p'] at this
      · -- Internal vertex `0 < i.val < p.length - 1`: already has 2 distinct neighbors `p[i-1], p[i+1]` + `w` -> deg ≥ 3!
        have hi_lt : i.val + 1 < p.length := by omega
        have hprev : G.Adj p[i.val] p[i.val - 1] := by
          have := hp.2.2.2 (i.val - 1) (by omega)
          have hidx : i.val - 1 + 1 = i.val := by omega
          simp only [hidx] at this; exact this.symm
        have hnext : G.Adj p[i.val] p[i.val + 1] := hp.2.2.2 i.val hi_lt
        have hne12 : p[i.val - 1] ≠ p[i.val + 1] := fun h => by
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp.2.1)
            (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨i.val + 1, by omega⟩) h)
          simp at this
        have hne1w : p[i.val - 1] ≠ w := fun h => hnot (h ▸ List.getElem_mem _)
        have hne2w : p[i.val + 1] ≠ w := fun h => hnot (h ▸ List.getElem_mem _)
        have hsub : ({p[i.val - 1], p[i.val + 1], w} : Finset (Fin N)) ⊆ G.neighborFinset p[i.val] := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | rfl | rfl; exact hprev; exact hnext; exact hadj
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne1w]),
            Finset.card_insert_of_notMem (by simp [hne2w]), Finset.card_singleton,
            G.card_neighborFinset_eq_degree] at hcard
        have := hdeg p[i.val]; omega
  -- Since `C` is connected and `p` is closed under adjacency, `p` contains ALL of `C.supp`!
  have hmem_all : ∀ v ∈ C.supp, v ∈ p := by
    intro v hv
    have hp0C := hp.2.2.1 p[0] (List.getElem_mem _)
    have hreach : G.Reachable p[0] v :=
      ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff _ _).mp hp0C).trans ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm)
    obtain ⟨q⟩ := hreach
    have hwalk : ∀ {a b : Fin N} (w : G.Walk a b), a ∈ p → b ∈ p := by
      intro a b w; induction w with
      | nil => exact id
      | @cons a b c hab _ ihq =>
        intro ha
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
        exact ihq (hclosed ⟨idx, hidx⟩ b hab)
    exact hwalk q (List.getElem_mem _)
  -- Hence `p.length = C.supp.ncard` and `i ↦ ⟨p[i], ...⟩` is an equivalence `Fin k ≃ C.supp`!
  have hlen_eq : p.length = C.supp.ncard := by
    have hEq : p.toFinset = C.supp.toFinset := by
      ext v; simp only [List.mem_toFinset, Set.mem_toFinset]
      exact ⟨hp.2.2.1 v, hmem_all v⟩
    rw [← List.toFinset_card_of_nodup hp.2.1, hEq, Set.ncard_eq_toFinset_card']
  let f : Fin C.supp.ncard ≃ C.supp :=
    Equiv.ofBijective (fun i => ⟨p[i.val]'(by omega), hp.2.2.1 _ (List.getElem_mem _)⟩)
      ⟨fun i j h => Fin.ext (by
          have hval : p[i.val]'(by omega) = p[j.val]'(by omega) := congrArg Subtype.val h
          have hEq := (List.nodup_iff_injective_getElem.mp hp.2.1)
            (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval
          exact congrArg (Fin.val : Fin p.length → ℕ) hEq),
       fun ⟨v, hv⟩ => by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_all v hv)
          exact ⟨⟨idx, by omega⟩, rfl⟩⟩
  -- For any internal index `0 < i < k - 1`, its ONLY neighbors are `i - 1` and `i + 1`!
  have hmid_adj : ∀ (i j : Fin C.supp.ncard), 0 < i.val → i.val + 1 < C.supp.ncard →
      G.Adj (f i).1 (f j).1 → j.val = i.val - 1 ∨ j.val = i.val + 1 := by
    intro i j hi0 hi1 hadj
    by_contra hnot; push Not at hnot
    have hprev : G.Adj (f i).1 (f ⟨i.val - 1, by omega⟩).1 := by
      have := hp.2.2.2 (i.val - 1) (by omega)
      have hidx : i.val - 1 + 1 = i.val := by omega
      change G.Adj p[i.val] p[i.val - 1]
      simpa [hidx] using this.symm
    have hnext : G.Adj (f i).1 (f ⟨i.val + 1, by omega⟩).1 := hp.2.2.2 i.val (by omega)
    have hne12 : (f ⟨i.val - 1, by omega⟩).1 ≠ (f ⟨i.val + 1, by omega⟩).1 := fun h => by
      have := congrArg Fin.val (f.injective (Subtype.ext h)); simp at this
    have hne1j : (f ⟨i.val - 1, by omega⟩).1 ≠ (f j).1 := fun h => by
      have := congrArg Fin.val (f.injective (Subtype.ext h)); simp at this; omega
    have hne2j : (f ⟨i.val + 1, by omega⟩).1 ≠ (f j).1 := fun h => by
      have := congrArg Fin.val (f.injective (Subtype.ext h)); simp at this; omega
    have hsub : ({(f ⟨i.val - 1, by omega⟩).1, (f ⟨i.val + 1, by omega⟩).1, (f j).1} : Finset (Fin N)) ⊆
        G.neighborFinset (f i).1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl; exact hprev; exact hnext; exact hadj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne1j]),
        Finset.card_insert_of_notMem (by simp [hne2j]), Finset.card_singleton,
        G.card_neighborFinset_eq_degree] at hcard
    have := hdeg (f i).1; omega
  -- Check whether the endpoints `f 0` and `f (k - 1)` are adjacent (and `k ≥ 3`)
  by_cases hcyc : 3 ≤ C.supp.ncard ∧ G.Adj (f ⟨0, by omega⟩).1 (f ⟨C.supp.ncard - 1, by omega⟩).1
  · right
    refine ⟨hcyc.1, f, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne : i.val ≠ j.val := fun h => G.loopless.irrefl _ (by rwa [Fin.ext h] at hadj)
      by_cases hi : 0 < i.val ∧ i.val + 1 < C.supp.ncard
      · rcases hmid_adj i j hi.1 hi.2 hadj with h1 | h2
        · right; rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        · left; rw [h2, Nat.mod_eq_of_lt hi.2]
      · by_cases hj : 0 < j.val ∧ j.val + 1 < C.supp.ncard
        · rcases hmid_adj j i hj.1 hj.2 hadj.symm with h1 | h2
          · left; rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          · right; rw [h2, Nat.mod_eq_of_lt hj.2]
        · have hi' : i.val = 0 ∨ i.val = C.supp.ncard - 1 := by omega
          have hj' : j.val = 0 ∨ j.val = C.supp.ncard - 1 := by omega
          rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2
          · omega
          · right; rw [h1, h2, show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          · left; rw [h1, h2, show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          · omega
    · intro h
      rcases h with h1 | h2
      · by_cases hi : i.val + 1 < C.supp.ncard
        · rw [Nat.mod_eq_of_lt hi] at h1
          have := hp.2.2.2 i.val (by omega)
          change G.Adj p[i.val] p[j.val]; simpa [h1] using this
        · have hi' : i.val = C.supp.ncard - 1 := by omega
          have hmod : (i.val + 1) % C.supp.ncard = 0 := by
            rw [hi', show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          rw [hmod] at h1
          have hi_eq : (f i).1 = (f ⟨C.supp.ncard - 1, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext hi')
          have hj_eq : (f j).1 = (f ⟨0, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext h1.symm)
          rw [hi_eq, hj_eq]; exact hcyc.2.symm
      · by_cases hj : j.val + 1 < C.supp.ncard
        · rw [Nat.mod_eq_of_lt hj] at h2
          have := hp.2.2.2 j.val (by omega)
          change G.Adj p[i.val] p[j.val]; simpa [h2] using this.symm
        · have hj' : j.val = C.supp.ncard - 1 := by omega
          have hmod : (j.val + 1) % C.supp.ncard = 0 := by
            rw [hj', show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          rw [hmod] at h2
          have hj_eq : (f j).1 = (f ⟨C.supp.ncard - 1, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext hj')
          have hi_eq : (f i).1 = (f ⟨0, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext h2.symm)
          rw [hi_eq, hj_eq]; exact hcyc.2
  · left
    refine ⟨f, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne : i.val ≠ j.val := fun h => G.loopless.irrefl _ (by rwa [Fin.ext h] at hadj)
      by_cases hi : 0 < i.val ∧ i.val + 1 < C.supp.ncard
      · rcases hmid_adj i j hi.1 hi.2 hadj with h1 | h2
        · right; omega
        · left; omega
      · by_cases hj : 0 < j.val ∧ j.val + 1 < C.supp.ncard
        · rcases hmid_adj j i hj.1 hj.2 hadj.symm with h1 | h2
          · left; omega
          · right; omega
        · have hi' : i.val = 0 ∨ i.val = C.supp.ncard - 1 := by omega
          have hj' : j.val = 0 ∨ j.val = C.supp.ncard - 1 := by omega
          by_cases hk3 : 3 ≤ C.supp.ncard
          · exfalso; apply hcyc; refine ⟨hk3, ?_⟩
            rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2
            · omega
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h1
              have hj_eq : j = ⟨C.supp.ncard - 1, by omega⟩ := Fin.ext h2
              rwa [hi_eq, hj_eq] at hadj
            · have hi_eq : i = ⟨C.supp.ncard - 1, by omega⟩ := Fin.ext h1
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h2
              rw [hi_eq, hj_eq] at hadj; exact hadj.symm
            · omega
          · omega
    · intro h
      rcases h with h1 | h2
      · have := hp.2.2.2 i.val (by omega); change G.Adj p[i.val] p[j.val]; simpa [h1] using this
      · have := hp.2.2.2 j.val (by omega); change G.Adj p[i.val] p[j.val]; simpa [h2] using this.symm

/-- Exact edge count of a path component `C`: `e(C) = |C| - 1`. -/
lemma compEdgeFinset_card_of_path {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hP : IsPathComp G C) :
    (compEdgeFinset G C).card = C.supp.ncard - 1 := by
  obtain ⟨f, hf⟩ := hP
  let k := C.supp.ncard
  let edgeOf : Fin (k - 1) → Sym2 (Fin N) := fun i => s((f ⟨i.val, by omega⟩).1, (f ⟨i.val + 1, by omega⟩).1)
  have hinj : Function.Injective edgeOf := by
    intro i j h; simp only [edgeOf, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (f.injective (Subtype.ext h1)); exact Fin.ext (by simpa using this)
    · have h1' := congrArg Fin.val (f.injective (Subtype.ext h1))
      have h2' := congrArg Fin.val (f.injective (Subtype.ext h2))
      simp at h1' h2'; omega
  have him : (Finset.univ : Finset (Fin (k - 1))).image edgeOf = compEdgeFinset G C := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and, compEdgeFinset, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨i, heq⟩
      have hadj : G.Adj (f ⟨i.val, by omega⟩).1 (f ⟨i.val + 1, by omega⟩).1 := (hf _ _).mpr (Or.inl rfl)
      simp only [edgeOf, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, _, (f _).2, Sym2.mem_mk_left _ _⟩
      · exact ⟨hadj.symm, _, (f _).2, Sym2.mem_mk_right _ _⟩
    · rintro ⟨hadj, w, hwC, hwmem⟩
      rw [Sym2.mem_iff] at hwmem
      have ⟨huC, hvC⟩ : u ∈ C.supp ∧ v ∈ C.supp := by
        rcases hwmem with rfl | rfl
        · exact ⟨hwC, by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hwC⟩
        · exact ⟨by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hadj.reachable).trans hwC, hwC⟩
      let i := f.symm ⟨u, huC⟩; let j := f.symm ⟨v, hvC⟩
      have hadj' : G.Adj (f i).1 (f j).1 := by simp [i, j, hadj]
      rcases (hf i j).mp hadj' with h1 | h2
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [edgeOf, Sym2.eq_iff]; left
        have hi : (f ⟨i.val, by omega⟩).1 = u := by simp [i]
        have hj : (f ⟨i.val + 1, by omega⟩).1 = v := by
          have : (⟨i.val + 1, by omega⟩ : Fin k) = j := Fin.ext h1
          rw [this]; simp [j]
        exact ⟨hi, hj⟩
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [edgeOf, Sym2.eq_iff]; right
        have hj : (f ⟨j.val, by omega⟩).1 = v := by simp [j]
        have hi : (f ⟨j.val + 1, by omega⟩).1 = u := by
          have : (⟨j.val + 1, by omega⟩ : Fin k) = i := Fin.ext h2
          rw [this]; simp [i]
        exact ⟨hj, hi⟩
  rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Exact edge count of a cycle component `C`: `e(C) = |C|`. -/
lemma compEdgeFinset_card_of_cycle {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hC : IsCycleComp G C) :
    (compEdgeFinset G C).card = C.supp.ncard := by
  obtain ⟨hk3, f, hf⟩ := hC
  let k := C.supp.ncard
  let edgeOf : Fin k → Sym2 (Fin N) := fun i => s((f i).1, (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1)
  have hinj : Function.Injective edgeOf := by
    intro i j h; simp only [edgeOf, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact f.injective (Subtype.ext h1)
    · have h1' := congrArg Fin.val (f.injective (Subtype.ext h1))
      have h2' := congrArg Fin.val (f.injective (Subtype.ext h2))
      simp at h1' h2'
      have : (i.val + 2) % k = i.val := by
        calc (i.val + 2) % k = ((i.val + 1) % k + 1) % k := by rw [Nat.mod_add_mod]
          _ = (j.val + 1) % k := by rw [← h2']
          _ = i.val := h1'.symm
      by_cases hi : i.val + 2 < k
      · rw [Nat.mod_eq_of_lt hi] at this; omega
      · have : (i.val + 2) % k = i.val + 2 - k := by
          have h1'' : i.val + 2 - k < k := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1'']
        omega
  have him : (Finset.univ : Finset (Fin k)).image edgeOf = compEdgeFinset G C := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and, compEdgeFinset, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨i, heq⟩
      have hadj : G.Adj (f i).1 (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := (hf _ _).mpr (Or.inl rfl)
      simp only [edgeOf, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, _, (f _).2, Sym2.mem_mk_left _ _⟩
      · exact ⟨hadj.symm, _, (f _).2, Sym2.mem_mk_right _ _⟩
    · rintro ⟨hadj, w, hwC, hwmem⟩
      rw [Sym2.mem_iff] at hwmem
      have ⟨huC, hvC⟩ : u ∈ C.supp ∧ v ∈ C.supp := by
        rcases hwmem with rfl | rfl
        · exact ⟨hwC, by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hwC⟩
        · exact ⟨by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hadj.reachable).trans hwC, hwC⟩
      let i := f.symm ⟨u, huC⟩; let j := f.symm ⟨v, hvC⟩
      have hadj' : G.Adj (f i).1 (f j).1 := by simp [i, j, hadj]
      rcases (hf i j).mp hadj' with h1 | h2
      · refine ⟨i, ?_⟩
        simp only [edgeOf, Sym2.eq_iff]; left
        have hi : (f i).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huC⟩)
        have hj : (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 = v := by
          have : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext h1
          rw [this]; exact congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        exact ⟨hi, hj⟩
      · refine ⟨j, ?_⟩
        simp only [edgeOf, Sym2.eq_iff]; right
        have hj : (f j).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        have hi : (f ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 = u := by
          have : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext h2
          rw [this]; exact congrArg Subtype.val (f.apply_symm_apply ⟨u, huC⟩)
        exact ⟨hj, hi⟩
  rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A path and a cycle are mutually exclusive (`e(C) = k - 1` vs `e(C) = k` with `k ≥ 3`). -/
lemma not_path_and_cycle {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hP : IsPathComp G C) (hC : IsCycleComp G C) : False := by
  have h1 := compEdgeFinset_card_of_path G C hP
  have h2 := compEdgeFinset_card_of_cycle G C hC
  have := hC.1; omega

/-- A cycle component has every vertex of degree 2. -/
lemma cycle_comp_deg_two {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hC : IsCycleComp G C) :
    ∀ v ∈ C.supp, G.degree v = 2 := by
  obtain ⟨hk3, f, hf⟩ := hC
  let k := C.supp.ncard
  intro v hv
  let i := f.symm ⟨v, hv⟩
  have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hv⟩)
  let j1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let j2 : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hj2_next : (j2.val + 1) % k = i.val := by
    dsimp [j2]; rw [Nat.mod_add_mod]
    have h1 : i.val + k - 1 + 1 = i.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hne : (f j1).1 ≠ (f j2).1 := fun h => by
    have h1 := congrArg Fin.val (f.injective (Subtype.ext h))
    have h2 : (j1.val + 1) % k = (j2.val + 1) % k := by rw [h1]
    rw [hj2_next] at h2; dsimp [j1] at h2; rw [Nat.mod_add_mod] at h2
    by_cases hi : i.val + 2 < k
    · rw [Nat.mod_eq_of_lt hi] at h2; omega
    · have hmod : (i.val + 2) % k = i.val + 2 - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h2; have := i.isLt; omega
  have hnb : G.neighborFinset v = {(f j1).1, (f j2).1} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      have hwC : w ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hv ⊢
        exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hv
      let j := f.symm ⟨w, hwC⟩
      have hwj : (f j).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwC⟩)
      rw [← hvi, ← hwj] at hadj
      rcases (hf i j).mp hadj with h1 | h2
      · left; rw [← hwj]; congr 1; exact congrArg f (Fin.ext h1.symm)
      · right; rw [← hwj]; congr 1; apply congrArg f; apply Fin.ext
        dsimp [j2]
        by_cases hj0 : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hj0] at h2
          have : i.val + k - 1 = j.val + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · have hj' : j.val = k - 1 := by omega
          have hmod : (j.val + 1) % k = 0 := by rw [hj', show k - 1 + 1 = k by omega, Nat.mod_self]
          rw [hmod] at h2; rw [← h2, zero_add, Nat.mod_eq_of_lt (by omega), hj']
    · rintro (rfl | rfl)
      · rw [← hvi]; exact (hf i j1).mpr (Or.inl rfl)
      · rw [← hvi]; exact (hf i j2).mpr (Or.inr hj2_next)
  rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]

/-- Characterization: `IsOddDRegComp G 2 C ↔ IsCycleComp G C ∧ Odd C.supp.ncard`. -/
lemma isOddDRegComp_two_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    IsOddDRegComp G 2 C ↔ IsCycleComp G C ∧ Odd C.supp.ncard := by
  constructor
  · intro hC
    rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
    · exfalso
      have h2e := compEdgeFinset_twice_card_of_oddDRegComp G 2 C hC
      have he := compEdgeFinset_card_of_path G C hP
      have hge := oddDRegComp_card_ge G 2 C hC
      omega
    · exact ⟨hCyc, hC.1⟩
  · rintro ⟨hCyc, hodd⟩
    exact ⟨hodd, cycle_comp_deg_two G C hCyc⟩

/-- Exact edge-matching identity for EVERY component of a `Δ(G) ≤ 2` graph:
`e(C) + 1_{OddPath}(C) = 2 * (|C| / 2) + 1_{OddCycle}(C)`,
where `OddPath(C)` means `IsPathComp G C ∧ Even C.supp.ncard` (odd number of edges `|C| - 1`!). -/
lemma comp_edge_nu_identity {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    (compEdgeFinset G C).card + (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) =
      2 * (C.supp.ncard / 2) + (if IsCycleComp G C ∧ Odd C.supp.ncard then 1 else 0) := by
  have hpos : 1 ≤ C.supp.ncard := by
    obtain ⟨v, hv⟩ := C.exists_rep
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hvC⟩
  rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
  · have hnotC : ¬ IsCycleComp G C := fun h => not_path_and_cycle G C hP h
    have he := compEdgeFinset_card_of_path G C hP
    simp only [hP, hnotC, true_and, false_and, ↓reduceIte, add_zero]
    by_cases hev : Even C.supp.ncard
    · rw [if_pos hev]; rcases hev with ⟨m, hm⟩; omega
    · rw [if_neg hev]; rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩; omega
  · have hnotP : ¬ IsPathComp G C := fun h => not_path_and_cycle G C h hCyc
    have he := compEdgeFinset_card_of_cycle G C hCyc
    simp only [hCyc, hnotP, true_and, false_and, ↓reduceIte, add_zero]
    by_cases hodd : Odd C.supp.ncard
    · rw [if_pos hodd]; rcases hodd with ⟨m, hm⟩; omega
    · rw [if_neg hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩; omega

/-! ### Part 3: The Three Universal `Δ(G) ≤ 2` Bounds -/

/-- **Bound 1 (Odd-Cycle Lower Bound via 1-Vertex-Peel)**:
Any `Δ(G) ≤ 2` graph arrowing `F(s, n)` vs `F(t, m)` (`n 0 = m 0 = 2`) has at least
`p + q - 1` odd cycles. -/
theorem deg_le_two_oddCycles_ge {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N))
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    (Finset.univ.filter (fun i : Fin s => n i = 2)).card +
      (Finset.univ.filter (fun j : Fin t => m j = 2)).card - 1 ≤
      (Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C)).card := by
  let IsoC := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C)
  let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
  let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
  by_contra hlt; push Not at hlt
  have hHcol : HasABColoring (compSubgraph G (Finset.univ \ IsoC)) 1 1 := by
    rcases even_D_peel_decomposition G 1 1 (by decide) (by decide) ⟨0, rfl⟩ ⟨0, rfl⟩ hdeg with hcol | ⟨hne, _⟩
    · exact hcol
    · exact absurd rfl hne
  have hk_le : min IsoC.card (p - 1) ≤ IsoC.card := min_le_left _ _
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hk_le
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hpeel : ∀ C ∈ IsoC, ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = 1 ∧
      HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) 1 1 := fun C hC =>
    exists_peel_coloring_of_oddDRegComp G 1 1 1 (by decide) (by decide) ⟨0, rfl⟩ ⟨0, rfl⟩
      C (Finset.mem_filter.mp hC).2 (by decide)
      (le_trans (by decide : 1 ≤ 3) (oddDRegComp_card_ge G 2 C (Finset.mem_filter.mp hC).2)) (Or.inl rfl)
  have hn0' : n ⟨0, hs⟩ - 1 = 1 := by omega
  have hm0' : m ⟨0, ht⟩ - 1 = 1 := by omega
  have hHcol' : HasABColoring (compSubgraph G (Finset.univ \ IsoC)) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) := by
    rw [hn0', hm0']; exact hHcol
  have hpeel' : ∀ C ∈ IsoC, ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = 1 ∧
      HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) := fun C hC => by
    rw [hn0', hm0']; exact hpeel C hC
  have hnoArr := even_D_peel_strategy1_contradiction hs ht G n m (by omega) (by omega)
    IsoC I hI_sub hHcol' (fun _ => 1) (fun _ => 1)
    (fun C hCI => Or.inr (hpeel' C (hI_sub hCI)))
    (fun C hCJ => Or.inr (hpeel' C (Finset.mem_sdiff.mp hCJ).1))
    (by simp only [Finset.sum_const, smul_eq_mul, mul_one, hn0, hI_card]; change min IsoC.card (p - 1) < p; omega)
    (by simp only [Finset.sum_const, smul_eq_mul, mul_one, hm0]
        have hsd := Finset.card_sdiff_add_card_eq_card hI_sub
        rw [hI_card] at hsd; change IsoC.card < p + q - 1 at hlt; change (IsoC \ I).card < q; omega)
  exact hnoArr hArr

/-- Helper: in a `Δ ≤ 2` graph, a single component of size `k` colored with `P_5`-Blue mode
(`C` an odd cycle of size `k ≥ 3`): Blue has at most 1 `K_{1,2}` (at most 5 vertices of Blue deg ≥ 1
in its only non-matching piece), Red has `Δ(R) ≤ 1` and at most `k - 3` non-isolated vertices! -/
private lemma oddCycle_p5_blue_coloring {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hC : IsCycleComp G C) (hodd : Odd C.supp.ncard) :
    ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
      (∀ v : Fin N, R_C.degree v ≤ 1) ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ C.supp.ncard - 3 ∧
      ∀ (t : ℕ) (m : Fin t → ℕ), (starForest t m).Copy (compSubgraph G {C} \ R_C) →
        (Finset.univ.filter (fun j : Fin t => m j = 2)).card ≤ 1 := by
  obtain ⟨hk3, f, hf⟩ := hC
  let k := C.supp.ncard
  -- Color edge `(i, i+1)` Red iff `3 ≤ i ∧ i + 1 < k ∧ Odd i` (that's `(k - 3) / 2` disjoint edges on `{3, ..., k - 2}`!)
  let R_C : SimpleGraph (Fin N) :=
    { Adj := fun u v => ∃ (i : ℕ) (hi : i + 1 < k), 3 ≤ i ∧ Odd i ∧
        ((u = (f ⟨i, by omega⟩).1 ∧ v = (f ⟨i + 1, hi⟩).1) ∨ (v = (f ⟨i, by omega⟩).1 ∧ u = (f ⟨i + 1, hi⟩).1))
      symm := ⟨fun _ _ ⟨i, hi, h3, hodd_i, h⟩ => ⟨i, hi, h3, hodd_i, h.symm⟩⟩
      loopless := ⟨fun x ⟨i, hi, _, _, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
        · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this⟩ }
  have hRC_le : R_C ≤ compSubgraph G {C} := by
    intro u v ⟨i, hi, _, _, h⟩
    have hadj : G.Adj (f ⟨i, by omega⟩).1 (f ⟨i + 1, hi⟩).1 :=
      (hf _ _).mpr (Or.inl (Nat.mod_eq_of_lt hi))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
  have hRC_deg : ∀ v : Fin N, R_C.degree v ≤ 1 := by
    intro v
    rw [← R_C.card_neighborFinset_eq_degree]
    by_contra hgt; push Not at hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨i₁, hi₁, _, hodd₁, h1⟩ := (mem_neighborFinset _ _ _).mp hw₁
    obtain ⟨i₂, hi₂, _, hodd₂, h2⟩ := (mem_neighborFinset _ _ _).mp hw₂
    have heq : i₁ = i₂ := by
      rcases h1 with ⟨ha, _⟩ | ⟨_, ha⟩ <;> rcases h2 with ⟨hb, _⟩ | ⟨_, hb⟩
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simpa using this
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this
        rcases hodd₁ with ⟨a, rfl⟩; rcases hodd₂ with ⟨b, rfl⟩; omega
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this
        rcases hodd₁ with ⟨a, rfl⟩; rcases hodd₂ with ⟨b, rfl⟩; omega
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this; omega
    subst heq
    rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hd, hc⟩
    · exact hne (hb.trans hd.symm)
    · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at this
    · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at this
    · exact hne (hb.trans hd.symm)
  have hRC_noniso : (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ k - 3 := by
    -- Every non-isolated vertex of `R_C` is `f j` with `3 ≤ j < k` (at most `k - 3` vertices!)
    have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
        (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).image (fun j => (f j).1) := by
      intro v hv; have hpos := (Finset.mem_filter.mp hv).2
      rw [← R_C.card_neighborFinset_eq_degree] at hpos
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨i, hi, h3, _, h⟩ := (mem_neighborFinset _ _ _).mp hw
      rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).image (fun j => (f j).1)).card ≤
        (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).card := Finset.card_image_le
    have h3 : (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).card = k - 3 := by
      have him : (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).image Fin.val = Finset.Ico 3 k := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨j, hj, hjeq⟩ => ⟨hjeq ▸ hj, hjeq ▸ j.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h2⟩, h1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
    omega
  refine ⟨R_C, hRC_le, hRC_deg, hRC_noniso, ?_⟩
  -- Blue = `compSubgraph G {C} \ R_C`: every vertex `f j` with `3 ≤ j ≤ k - 2` has a Red incident edge,
  -- hence has Blue degree ≤ 2 - 1 = 1! So ONLY `f 0, f 1, f 2, f (k - 1)` can have Blue degree ≥ 2!
  -- Wait: `f 0, f 1, f 2, f (k - 1)` is ONLY 4 vertices, and any two `K_{1,2}`'s in Blue need 6 vertices;
  -- even simpler: any `K_{1,2}` centered at `f 0, f 1, f 2, f (k-1)` uses a subset of `{f 0, f 1, f 2, f 3, f (k-1)}` (5 vertices)!
  intro t m c
  let Top := Finset.univ.filter (fun j : Fin t => m j = 2)
  let B := compSubgraph G {C} \ R_C
  -- Every vertex `f idx` with `3 ≤ idx ≤ k - 2` has `R_C.degree (f idx) ≥ 1`, hence `B.degree (f idx) ≤ 1`!
  have hB_deg_mid : ∀ idx : Fin k, 3 ≤ idx.val → idx.val + 1 < k → B.degree (f idx).1 ≤ 1 := by
    intro idx h3 hlt
    have hR1 : 1 ≤ R_C.degree (f idx).1 := by
      rw [← R_C.card_neighborFinset_eq_degree]
      by_cases hodd_i : Odd idx.val
      · exact Finset.card_pos.mpr ⟨(f ⟨idx.val + 1, hlt⟩).1,
          (mem_neighborFinset _ _ _).mpr ⟨idx.val, hlt, h3, hodd_i, Or.inl ⟨rfl, rfl⟩⟩⟩
      · have hodd_prev : Odd (idx.val - 1) := by rcases Nat.not_odd_iff_even.mp hodd_i with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
        have h3' : 3 ≤ idx.val - 1 := by
          rcases Nat.not_odd_iff_even.mp hodd_i with ⟨a, ha⟩; omega
        exact Finset.card_pos.mpr ⟨(f ⟨idx.val - 1, by omega⟩).1,
          (mem_neighborFinset _ _ _).mpr ⟨idx.val - 1, by omega, h3', hodd_prev, Or.inr ⟨rfl, congrArg (fun x => (f x).1) (Fin.ext (by dsimp; omega))⟩⟩⟩
    have hG2 : G.degree (f idx).1 = 2 := cycle_comp_deg_two G C ⟨hk3, f, hf⟩ (f idx).1 (f idx).2
    have hdisj : Disjoint (B.neighborFinset (f idx).1) (R_C.neighborFinset (f idx).1) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact ((mem_neighborFinset _ _ _).mp h1).2 ((mem_neighborFinset _ _ _).mp h2)
    have hsub : B.neighborFinset (f idx).1 ∪ R_C.neighborFinset (f idx).1 ⊆ G.neighborFinset (f idx).1 := by
      intro w hw; rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact ((mem_neighborFinset _ _ _).mp h1).1.1
      · exact (hRC_le ((mem_neighborFinset _ _ _).mp h2)).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, B.card_neighborFinset_eq_degree,
        R_C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hG2] at hcard
    omega
  -- Therefore every `j ∈ Top` has its center `c ⟨j, 0⟩` in `{f 0, f 1, f 2, f (k - 1)}`,
  -- and ALL 3 vertices of star `j` lie in `{f 0, f 1, f 2, f 3, f (k - 1)}` (at most 5 vertices)!
  let GoodIdx : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => x.val ≤ 3 ∨ x.val = k - 1)
  have hGood_card : GoodIdx.card ≤ 5 := by
    have hsub : GoodIdx.image Fin.val ⊆ {0, 1, 2, 3, k - 1} := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc GoodIdx.card = (GoodIdx.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({0, 1, 2, 3, k - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 5 := by
        calc ({0, 1, 2, 3, k - 1} : Finset ℕ).card ≤ ({1, 2, 3, k - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({2, 3, k - 1} : Finset ℕ).card + 1 + 1 := by have := Finset.card_insert_le 1 {2, 3, k - 1}; omega
          _ ≤ ({3, k - 1} : Finset ℕ).card + 1 + 1 + 1 := by have := Finset.card_insert_le 2 {3, k - 1}; omega
          _ ≤ ({k - 1} : Finset ℕ).card + 1 + 1 + 1 + 1 := by have := Finset.card_insert_le 3 {k - 1}; omega
          _ = 5 := by simp
  let Dom : Finset (Σ j : Fin t, Fin (m j + 1)) := Top.sigma (fun _ => Finset.univ)
  have hDom_sub : Dom.image c ⊆ GoodIdx.image (fun x => (f x).1) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨j, l⟩, hx, rfl⟩
    have hjTop : j ∈ Top := (Finset.mem_sigma.mp hx).1
    have hmj : m j = 2 := (Finset.mem_filter.mp hjTop).2
    -- First show `c ⟨j, 0⟩ ∈ C.supp` and its index `i0` has `i0.val ≤ 2 ∨ i0.val = k - 1`
    have hdeg_c0 : 2 ≤ B.degree (c ⟨j, 0⟩) := by
      have hsub : (Finset.univ : Finset (Fin (m j))).image (fun a => c ⟨j, a.succ⟩) ⊆ B.neighborFinset (c ⟨j, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr (c.toHom.map_rel (starForest_adj_center_leaf j a))
      have h1 := Finset.card_le_card hsub
      have hinj_a : Function.Injective (fun a : Fin (m j) => c ⟨j, a.succ⟩) := fun a₁ a₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      rw [Finset.card_image_of_injective _ hinj_a,
          Finset.card_univ, Fintype.card_fin, B.card_neighborFinset_eq_degree] at h1
      omega
    have hc0_in : c ⟨j, 0⟩ ∈ C.supp := by
      have hB_adj := c.toHom.map_rel (starForest_adj_center_leaf j ⟨0, by omega⟩)
      exact (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hB_adj.1.2)
    let i0 := f.symm ⟨c ⟨j, 0⟩, hc0_in⟩
    have hi0_eq : (f i0).1 = c ⟨j, 0⟩ := congrArg Subtype.val (f.apply_symm_apply ⟨c ⟨j, 0⟩, hc0_in⟩)
    have hi0_good : i0.val ≤ 2 ∨ i0.val = k - 1 := by
      by_contra hbad; push Not at hbad
      have := hB_deg_mid i0 (by omega) (by omega); rw [hi0_eq] at this; omega
    by_cases hl0 : l.val = 0
    · have hl_eq : l = 0 := Fin.ext hl0; subst hl_eq
      exact Finset.mem_image.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hi0_eq⟩
    · have hB_adj := c.toHom.map_rel (starForest_adj_center_leaf j ⟨l.val - 1, by have := l.isLt; omega⟩)
      have hsucc : (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin (m j)).succ = l := Fin.ext (by dsimp; omega)
      rw [hsucc] at hB_adj
      have hcl_in : c ⟨j, l⟩ ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hc0_in ⊢
        exact (ConnectedComponent.eq.mpr hB_adj.1.1.reachable.symm).trans hc0_in
      let il := f.symm ⟨c ⟨j, l⟩, hcl_in⟩
      have hil_eq : (f il).1 = c ⟨j, l⟩ := congrArg Subtype.val (f.apply_symm_apply ⟨c ⟨j, l⟩, hcl_in⟩)
      have hG_adj : G.Adj (f i0).1 (f il).1 := by rw [hi0_eq, hil_eq]; exact hB_adj.1.1
      have hil_good : il.val ≤ 3 ∨ il.val = k - 1 := by
        rcases (hf i0 il).mp hG_adj with h1 | h2
        · -- `(i0 + 1) % k = il`
          rcases hi0_good with hle2 | heqk
          · by_cases hlt : i0.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · omega
          · have hmod : (i0.val + 1) % k = 0 := by rw [heqk, show k - 1 + 1 = k by omega, Nat.mod_self]
            rw [hmod] at h1; omega
        · -- `(il + 1) % k = i0`
          by_cases hlt : il.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at h2
            rcases hi0_good with hle2 | heqk
            · omega
            · by_cases hk5 : k ≤ 5
              · left; omega
              · exfalso
                have hnotR : ¬ R_C.Adj (f i0).1 (f il).1 := by rw [hi0_eq, hil_eq]; exact hB_adj.2
                apply hnotR
                have hodd_il : Odd il.val := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
                exact ⟨il.val, by omega, by omega, hodd_il, Or.inr ⟨rfl, congrArg (fun x => (f x).1) (Fin.ext (by dsimp; omega))⟩⟩
          · omega
      exact Finset.mem_image.mpr ⟨il, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil_good⟩, hil_eq⟩
  have h1 := Finset.card_le_card hDom_sub
  have hinj : Function.Injective (fun x : Σ j : Fin t, Fin (m j + 1) => c x) := fun x y h => c.injective h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma] at h1
  have hsum : ∑ j ∈ Top, (Finset.univ : Finset (Fin (m j + 1))).card = Top.card * 3 := by
    calc ∑ j ∈ Top, (Finset.univ : Finset (Fin (m j + 1))).card
        = ∑ j ∈ Top, (m j + 1) := by simp
      _ = ∑ _j ∈ Top, 3 := Finset.sum_congr rfl (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
      _ = Top.card * 3 := by simp
  have h2 : (GoodIdx.image (fun x => (f x).1)).card ≤ GoodIdx.card := Finset.card_image_le
  rw [hsum] at h1; change Top.card ≤ 1; omega

/-- Helper: alternating coloring of any bipartite component (`IsPathComp` or even `IsCycleComp`):
`Δ(R) ≤ 1`, `Δ(B) ≤ 1`, and `noniso(R) ≤ e(C) - 1_{OddPath}(C)`! -/
private lemma bip_comp_alt_coloring {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent)
    (hnotOddCyc : ¬ (IsCycleComp G C ∧ Odd C.supp.ncard)) :
    ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
      (∀ v : Fin N, R_C.degree v ≤ 1) ∧
      (∀ v : Fin N, (compSubgraph G {C} \ R_C).degree v ≤ 1) ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card +
        (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) ≤ (compEdgeFinset G C).card := by
  let k := C.supp.ncard
  rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
  · obtain ⟨f, hf⟩ := hP
    -- Color edge `(i, i + 1)` Red iff `Odd i` (gives `(k - 1) / 2` disjoint edges, so `≤ 2 * ((k - 1) / 2)` vertices!)
    let R_C : SimpleGraph (Fin N) :=
      { Adj := fun u v => ∃ (i : ℕ) (hi : i + 1 < k), Odd i ∧
          ((u = (f ⟨i, by omega⟩).1 ∧ v = (f ⟨i + 1, hi⟩).1) ∨ (v = (f ⟨i, by omega⟩).1 ∧ u = (f ⟨i + 1, hi⟩).1))
        symm := ⟨fun _ _ ⟨i, hi, ho, h⟩ => ⟨i, hi, ho, h.symm⟩⟩
        loopless := ⟨fun x ⟨i, hi, _, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
          · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this⟩ }
    have hRC_le : R_C ≤ compSubgraph G {C} := by
      intro u v ⟨i, hi, _, h⟩
      have hadj : G.Adj (f ⟨i, by omega⟩).1 (f ⟨i + 1, hi⟩).1 := (hf _ _).mpr (Or.inl rfl)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
      · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    have hRC_deg : ∀ v : Fin N, R_C.degree v ≤ 1 := by
      intro v; rw [← R_C.card_neighborFinset_eq_degree]; by_contra hgt; push Not at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨i₁, hi₁, hodd₁, h1⟩ := (mem_neighborFinset _ _ _).mp hw₁
      obtain ⟨i₂, hi₂, hodd₂, h2⟩ := (mem_neighborFinset _ _ _).mp hw₂
      have heq : i₁ = i₂ := by
        rcases h1 with ⟨ha, _⟩ | ⟨_, ha⟩ <;> rcases h2 with ⟨hb, _⟩ | ⟨_, hb⟩
        · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simpa using this
        · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this
          rcases hodd₁ with ⟨a, rfl⟩; rcases hodd₂ with ⟨b, rfl⟩; omega
        · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this
          rcases hodd₁ with ⟨a, rfl⟩; rcases hodd₂ with ⟨b, rfl⟩; omega
        · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this; omega
      subst heq
      rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hd, hc⟩
      · exact hne (hb.trans hd.symm)
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at this
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at this
      · exact hne (hb.trans hd.symm)
    have hBC_deg : ∀ v : Fin N, (compSubgraph G {C} \ R_C).degree v ≤ 1 := by
      intro v; rw [← (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree]; by_contra hgt; push Not at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
      have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp ((mem_neighborFinset _ _ _).mp hw₁).1.2)
      let i := f.symm ⟨v, hvC⟩
      have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
      have hB_adj : ∀ w, (compSubgraph G {C} \ R_C).Adj v w →
          ∃ j : Fin k, (f j).1 = w ∧ ((Even i.val ∧ j.val = i.val + 1) ∨ (Odd i.val ∧ i.val = j.val + 1)) := by
        intro w hw
        have hwC : w ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.eq.mpr hw.1.1.reachable.symm).trans hvC
        let j := f.symm ⟨w, hwC⟩
        have hwj : (f j).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwC⟩)
        have hG' : G.Adj (f i).1 (f j).1 := by rw [hvi, hwj]; exact hw.1.1
        rcases (hf i j).mp hG' with h1 | h2
        · by_cases ho : Odd i.val
          · exfalso; exact hw.2 ⟨i.val, by omega, ho, Or.inl ⟨hvi.symm, hwj.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h1.symm))⟩⟩
          · exact ⟨j, hwj, Or.inl ⟨Nat.not_odd_iff_even.mp ho, h1.symm⟩⟩
        · by_cases ho : Odd j.val
          · exfalso; exact hw.2 ⟨j.val, by omega, ho, Or.inr ⟨hwj.symm, hvi.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h2.symm))⟩⟩
          · exact ⟨j, hwj, Or.inr ⟨by rcases Nat.not_odd_iff_even.mp ho with ⟨a, ha⟩; exact ⟨a, by omega⟩, h2.symm⟩⟩
      obtain ⟨j₁, rfl, hj₁⟩ := hB_adj w₁ ((mem_neighborFinset _ _ _).mp hw₁)
      obtain ⟨j₂, rfl, hj₂⟩ := hB_adj w₂ ((mem_neighborFinset _ _ _).mp hw₂)
      have : j₁ = j₂ := Fin.ext (by
        rcases hj₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · omega
        · exact absurd h3 (Nat.not_odd_iff_even.mpr h1)
        · exact absurd h1 (Nat.not_odd_iff_even.mpr h3)
        · omega)
      exact hne (congrArg (fun x : Fin k => (f x).1) this)
    have hnoniso : (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card +
        (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) ≤ (compEdgeFinset G C).card := by
      have he := compEdgeFinset_card_of_path G C ⟨f, hf⟩
      -- Every non-isolated vertex of `R_C` is `f j` with `1 ≤ j` and (if `Even k`, `j < k - 1`)!
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ (Even k → j.val + 1 < k))).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R_C.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨i, hi, ho, h⟩ := (mem_neighborFinset _ _ _).mp hw
        rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp; rcases ho with ⟨a, rfl⟩; omega, fun _ => by dsimp; omega⟩⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp; omega, fun hev => by dsimp; rcases ho with ⟨a, rfl⟩; rcases hev with ⟨b, hb⟩; omega⟩⟩, rfl⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      by_cases hev : Even k
      · rw [if_pos ⟨⟨f, hf⟩, hev⟩]
        have h3 : (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ (Even k → j.val + 1 < k))).card ≤ k - 2 := by
          have him : (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ (Even k → j.val + 1 < k))).image Fin.val ⊆ Finset.Ico 1 (k - 1) := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
            have h := (Finset.mem_filter.mp hj).2; rw [Finset.mem_Ico]; exact ⟨h.1, by have := h.2 hev; omega⟩
          have hc := Finset.card_le_card him
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc; omega
        have hk2 : 2 ≤ k := by
          obtain ⟨v0, hv0⟩ := C.exists_rep
          have hpos : 1 ≤ k := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v0, (ConnectedComponent.mem_supp_iff _ _).mpr hv0⟩
          rcases hev with ⟨m, hm⟩; omega
        omega
      · rw [if_neg (fun h => hev h.2)]
        have h3 : (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ (Even k → j.val + 1 < k))).card ≤ k - 1 := by
          have him : (Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ (Even k → j.val + 1 < k))).image Fin.val ⊆ Finset.Ico 1 k := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
            have h := (Finset.mem_filter.mp hj).2; rw [Finset.mem_Ico]; exact ⟨h.1, j.isLt⟩
          have hc := Finset.card_le_card him
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc; omega
        omega
    exact ⟨R_C, hRC_le, hRC_deg, hBC_deg, hnoniso⟩
  · -- Even cycle `C_k` (`k ≥ 4` even): color `(i, (i+1)%k)` Red iff `Odd i`!
    have hev : Even k := Nat.not_odd_iff_even.mp (fun h => hnotOddCyc ⟨hCyc, h⟩)
    obtain ⟨hk3, f, hf⟩ := hCyc
    let R_C : SimpleGraph (Fin N) :=
      { Adj := fun u v => ∃ (i : Fin k), Odd i.val ∧
          ((u = (f i).1 ∧ v = (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1) ∨
           (v = (f i).1 ∧ u = (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1))
        symm := ⟨fun _ _ ⟨i, ho, h⟩ => ⟨i, ho, h.symm⟩⟩
        loopless := ⟨fun x ⟨i, _, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
            by_cases hi : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hi] at this; omega
            · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
              rw [hmod] at this; omega
          · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this
            by_cases hi : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hi] at this; omega
            · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
              rw [hmod] at this; omega⟩ }
    have hRC_le : R_C ≤ compSubgraph G {C} := by
      intro u v ⟨i, _, h⟩
      have hadj : G.Adj (f i).1 (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := (hf _ _).mpr (Or.inl rfl)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
      · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    have hRC_deg : ∀ v : Fin N, R_C.degree v ≤ 1 := by
      intro v; rw [← R_C.card_neighborFinset_eq_degree]; by_contra hgt; push Not at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨i₁, hodd₁, h1⟩ := (mem_neighborFinset _ _ _).mp hw₁
      obtain ⟨i₂, hodd₂, h2⟩ := (mem_neighborFinset _ _ _).mp hw₂
      have hmod_ev : ∀ i : Fin k, Odd i.val → Even ((i.val + 1) % k) := by
        intro i ho; rcases hev with ⟨m, hm⟩; rcases ho with ⟨a, ha⟩
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]; exact ⟨a + 1, by omega⟩
        · rw [show i.val + 1 = k by omega, Nat.mod_self]; exact ⟨0, rfl⟩
      have heq : i₁ = i₂ := by
        rcases h1 with ⟨ha, _⟩ | ⟨_, ha⟩ <;> rcases h2 with ⟨hb, _⟩ | ⟨_, hb⟩
        · exact f.injective (Subtype.ext (ha.symm.trans hb))
        · have hv := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at hv
          exact absurd (hv ▸ hodd₁) (Nat.not_odd_iff_even.mpr (hmod_ev i₂ hodd₂))
        · have hv := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at hv
          exact absurd (hv.symm ▸ hodd₂) (Nat.not_odd_iff_even.mpr (hmod_ev i₁ hodd₁))
        · have hv := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at hv
          apply Fin.ext
          by_cases hlt1 : i₁.val + 1 < k <;> by_cases hlt2 : i₂.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
          · rw [Nat.mod_eq_of_lt hlt1] at hv
            have hmod : (i₂.val + 1) % k = 0 := by rw [show i₂.val + 1 = k by omega, Nat.mod_self]
            rw [hmod] at hv; omega
          · rw [Nat.mod_eq_of_lt hlt2] at hv
            have hmod : (i₁.val + 1) % k = 0 := by rw [show i₁.val + 1 = k by omega, Nat.mod_self]
            rw [hmod] at hv; omega
          · omega
      subst heq
      rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hd, hc⟩
      · exact hne (hb.trans hd.symm)
      · have hv := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at hv
        exact absurd (hv ▸ hodd₁) (Nat.not_odd_iff_even.mpr (hmod_ev i₁ hodd₁))
      · have hv := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at hv
        exact absurd hodd₁ (Nat.not_odd_iff_even.mpr (hv ▸ hmod_ev i₁ hodd₁))
      · exact hne (hb.trans hd.symm)
    have hBC_deg : ∀ v : Fin N, (compSubgraph G {C} \ R_C).degree v ≤ 1 := by
      intro v
      by_cases hvC : v ∈ C.supp
      · let i := f.symm ⟨v, hvC⟩
        have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        have hR1 : 1 ≤ R_C.degree v := by
          rw [← R_C.card_neighborFinset_eq_degree]
          by_cases ho : Odd i.val
          · exact Finset.card_pos.mpr ⟨(f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1,
              (mem_neighborFinset _ _ _).mpr ⟨i, ho, Or.inl ⟨hvi.symm, rfl⟩⟩⟩
          · let j : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
            have hj_odd : Odd j.val := by
              rcases Nat.not_odd_iff_even.mp ho with ⟨a, ha⟩; rcases hev with ⟨m, hm⟩
              by_cases hi0 : i.val = 0
              · dsimp [j]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; exact ⟨m - 1, by omega⟩
              · dsimp [j]; have : i.val + k - 1 = (i.val - 1) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact ⟨a - 1, by omega⟩
            have hj_next : (j.val + 1) % k = i.val := by
              dsimp [j]; rw [Nat.mod_add_mod]; have : i.val + k - 1 + 1 = i.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            exact Finset.card_pos.mpr ⟨(f j).1, (mem_neighborFinset _ _ _).mpr
              ⟨j, hj_odd, Or.inr ⟨rfl, by rw [← hvi]; congr 1; exact congrArg f (Fin.ext hj_next.symm)⟩⟩⟩
        have hG2 : G.degree v = 2 := cycle_comp_deg_two G C ⟨hk3, f, hf⟩ v hvC
        have hdisj : Disjoint ((compSubgraph G {C} \ R_C).neighborFinset v) (R_C.neighborFinset v) := by
          rw [Finset.disjoint_left]; intro w h1 h2; exact ((mem_neighborFinset _ _ _).mp h1).2 ((mem_neighborFinset _ _ _).mp h2)
        have hsub : (compSubgraph G {C} \ R_C).neighborFinset v ∪ R_C.neighborFinset v ⊆ G.neighborFinset v := by
          intro w hw; rw [mem_neighborFinset]
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact ((mem_neighborFinset _ _ _).mp h1).1.1
          · exact (hRC_le ((mem_neighborFinset _ _ _).mp h2)).1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree,
            R_C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hG2] at hcard
        omega
      · have h0 : (compSubgraph G {C} \ R_C).degree v = 0 := by
          rw [← (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
          exact fun h => hvC ((ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp h.1.2))
        omega
    have hnoniso : (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card +
        (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) ≤ (compEdgeFinset G C).card := by
      rw [if_neg (fun h => not_path_and_cycle G C h.1 ⟨hk3, f, hf⟩), add_zero,
          compEdgeFinset_card_of_cycle G C ⟨hk3, f, hf⟩]
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆ C.supp.toFinset := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R_C.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr
          (Finset.mem_singleton.mp (hRC_le ((mem_neighborFinset _ _ _).mp hw)).2))
      have h1 := Finset.card_le_card hsub
      rwa [← Set.ncard_eq_toFinset_card'] at h1
    refine ⟨R_C, hRC_le, fun v => by convert hRC_deg v, fun v => by convert hBC_deg v, by convert hnoniso⟩

/-- **Bound 2 ($P_5$-Blue Alternating Coloring Bound)**:
For any `Δ(G) ≤ 2` graph arrowing `F(s, n)` vs `F(t, m)` (`n 0 = m 0 = 2`),
`2 * s + p + 3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard`. -/
theorem deg_le_two_p5_blue_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
    let OddPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Even C.supp.ncard)
    2 * s + p + 3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard := by
  intro p q OddPaths
  let OddCyc := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C)
  have hOddCyc_ge : p + q - 1 ≤ OddCyc.card := by
    convert deg_le_two_oddCycles_ge hs ht G n m hn0 hm0 (fun v => by convert hdeg v) hArr
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hT_le : q - 1 ≤ OddCyc.card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hT_le
  -- Color each component `C`:
  -- - `C ∈ T`: `oddCycle_p5_blue_coloring`
  -- - `C ∈ OddCyc \ T`: all Red (`compSubgraph G {C}`)
  -- - `C ∉ OddCyc`: `bip_comp_alt_coloring`
  have hcomp_col : ∀ C : G.ConnectedComponent,
      ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
        (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card +
          (if C ∈ T then 3 else 0) + (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) ≤
            (compEdgeFinset G C).card ∧
        ∀ (r : ℕ) (c : (starForest r (fun _ => 2)).Copy (compSubgraph G {C} \ R_C)),
          r ≤ (if C ∈ T then 1 else 0) := by
    intro C
    by_cases hCT : C ∈ T
    · have hCodd := (isOddDRegComp_two_iff G hdeg C).mp (Finset.mem_filter.mp (hT_sub hCT)).2
      obtain ⟨R_C, hle, _, hni, hB1⟩ := oddCycle_p5_blue_coloring G C hCodd.1 hCodd.2
      refine ⟨R_C, hle, ?_, fun r c => by
        rw [if_pos hCT]; have h := hB1 r (fun _ => 2) c; simpa using h⟩
      rw [if_pos hCT, if_neg (fun h => not_path_and_cycle G C h.1 hCodd.1), add_zero,
          compEdgeFinset_card_of_cycle G C hCodd.1]
      have := hCodd.1.1; omega
    · by_cases hCO : C ∈ OddCyc
      · have hCodd := (isOddDRegComp_two_iff G hdeg C).mp (Finset.mem_filter.mp hCO).2
        refine ⟨compSubgraph G {C}, le_rfl, ?_, fun r c => ?_⟩
        · rw [if_neg hCT, add_zero, if_neg (fun h => not_path_and_cycle G C h.1 hCodd.1), add_zero,
              compEdgeFinset_card_of_cycle G C hCodd.1]
          have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C}).degree v) ⊆ C.supp.toFinset := by
            intro v hv; have hpos := (Finset.mem_filter.mp hv).2
            rw [← (compSubgraph G {C}).card_neighborFinset_eq_degree] at hpos
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            exact Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp ((mem_neighborFinset _ _ _).mp hw).2))
          have h1 := Finset.card_le_card hsub; rwa [← Set.ncard_eq_toFinset_card'] at h1
        · rw [if_neg hCT]
          by_cases hr : 1 ≤ r
          · have h0 : ∀ v : Fin N, (compSubgraph G {C} \ compSubgraph G {C}).degree v ≤ 1 := fun v => by
              rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr (by ext w; simp)]
              omega
            exact absurd ⟨c⟩ (not_isContained_starForest_of_degree_le hr h0 (by decide))
          · omega
      · have hnot : ¬ (IsCycleComp G C ∧ Odd C.supp.ncard) := fun h =>
          hCO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isOddDRegComp_two_iff G hdeg C).mpr h⟩)
        obtain ⟨R_C, hle, _, hBdeg, hni⟩ := bip_comp_alt_coloring G hdeg C hnot
        refine ⟨R_C, hle, by rw [if_neg hCT, add_zero]; exact hni, fun r c => ?_⟩
        rw [if_neg hCT]
        by_cases hr : 1 ≤ r
        · exact absurd ⟨c⟩ (not_isContained_starForest_of_degree_le hr hBdeg (by decide))
        · omega
  choose RC hRC_le hRC_ni hRC_B using hcomp_col
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => (RC (G.connectedComponentMk x)).Adj x y
      symm := ⟨fun x y h => by
        have hG : G.Adj x y := (hRC_le _ h).1
        have hcomp : G.connectedComponentMk y = G.connectedComponentMk x := ConnectedComponent.eq.mpr hG.reachable.symm
        rw [hcomp]; exact (RC _).adj_symm h⟩
      loopless := ⟨fun x h => (RC _).loopless.irrefl x h⟩ }
  have hRle : R ≤ G := fun x y h => (hRC_le _ h).1
  rcases hArr R hRle with hred | hblue
  · -- Red contains `starForest s n`, which has `∑ (n i + 1) = 2 * s + p` non-isolated vertices!
    have h1 := starForest_noniso_card_le hn1 hred
    have hsum_n : ∑ i : Fin s, (n i + 1) = 2 * s + p := by
      have hn2 : ∀ i, n i ≤ 2 := fun i => le_trans (hn (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)) (le_of_eq hn0)
      have hterm : ∀ i : Fin s, n i + 1 = 2 + (if n i = 2 then 1 else 0) := fun i => by
        have := hn1 i; have := hn2 i; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_boole]
      simp [p, mul_comm]
    have hni_sum : (Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v)).card ≤
        ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)).card := by
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v) ⊆
          Finset.univ.biUnion (fun C : G.ConnectedComponent => Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        refine Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← (RC (G.connectedComponentMk v)).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw)⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have htot_sum : (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)).card) +
        3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard := by
      have hG_edges : G.edgeSet.ncard = ∑ C : G.ConnectedComponent, (compEdgeFinset G C).card := by
        have hEq : (compSubgraph G Finset.univ).edgeSet = G.edgeSet := by
          ext e; induction e using Sym2.ind with | _ u v => simp [compSubgraph]
        rw [← hEq, compSubgraph_edgeSet_ncard]
      rw [hG_edges]
      have hT_sum : ∑ C : G.ConnectedComponent, (if C ∈ T then 3 else 0) = 3 * (q - 1) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
        have : Finset.univ.filter (fun C => C ∈ T) = T := by ext C; simp
        rw [this, hT_card, mul_comm]
      have hO_sum : ∑ C : G.ConnectedComponent, (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) = OddPaths.card := by
        simp [OddPaths]
      rw [← hT_sum, ← hO_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun C _ => hRC_ni C)
    omega
  · -- Blue contains `starForest t m`: each `C ∈ T` holds ≤ 1 Blue `K_{1,2}` and each `C ∉ T` holds 0 -> `q ≤ q - 1`!
    exfalso
    obtain ⟨c⟩ := hblue
    let Top := Finset.univ.filter (fun j : Fin t => m j = 2)
    let compOf : Fin t → G.ConnectedComponent := fun j => G.connectedComponentMk (c ⟨j, 0⟩)
    -- Every `j ∈ Top` must have `compOf j ∈ T` and for each `C ∈ T`, at most 1 `j ∈ Top` has `compOf j = C`!
    have hcapC : ∀ C : G.ConnectedComponent, (Top.filter (fun j => compOf j = C)).card ≤ (if C ∈ T then 1 else 0) := by
      intro C
      let S_C := Top.filter (fun j => compOf j = C)
      by_cases hne : S_C.Nonempty
      · let e : Fin S_C.card ≃ S_C := (Fintype.equivFinOfCardEq (Fintype.card_coe S_C)).symm
        have hm2 : ∀ a : Fin S_C.card, m (e a).1 = 2 := fun a =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (e a).2).1).2
        have hcomp_eq : ∀ a : Fin S_C.card, G.connectedComponentMk (c ⟨(e a).1, 0⟩) = C := fun a =>
          (Finset.mem_filter.mp (e a).2).2
        let c' : (starForest S_C.card (fun _ => 2)).Copy (compSubgraph G {C} \ RC C) :=
          { toHom :=
              { toFun := fun p => c ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩
                map_rel' := fun {p q} hpq => by
                  have hpq_c : (starForest t m).Adj ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩
                      ⟨(e q.1).1, ⟨q.2.val, by rw [hm2 q.1]; exact q.2.isLt⟩⟩ := by
                    rcases hpq with ⟨hne, ⟨hfst, h0⟩ | ⟨hfst, h0⟩⟩
                    · refine ⟨fun h => hne (Sigma.ext (e.injective (Subtype.ext (congrArg Sigma.fst h)))
                        (heq_of_eq (Fin.ext (by simpa using congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h)))),
                        Or.inl ⟨congrArg (fun a => (e a).1) hfst, h0⟩⟩
                    · refine ⟨fun h => hne (Sigma.ext (e.injective (Subtype.ext (congrArg Sigma.fst h)))
                        (heq_of_eq (Fin.ext (by simpa using congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h)))),
                        Or.inr ⟨congrArg (fun a => (e a).1) hfst, h0⟩⟩
                  have hadj := c.toHom.map_rel hpq_c
                  have hcomp_p : G.connectedComponentMk (c ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩) = C := by
                    by_cases hp0 : p.2.val = 0
                    · have hpeq : (⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩ : Fin (m (e p.1).1 + 1)) = 0 := Fin.ext hp0
                      rw [hpeq]; exact hcomp_eq p.1
                    · have hadj0 : G.Adj (c ⟨(e p.1).1, 0⟩) (c ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩) := by
                        have hsf : (starForest t m).Adj ⟨(e p.1).1, 0⟩ ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩ :=
                          ⟨fun h => hp0 (by simpa using (congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h).symm), Or.inl ⟨rfl, Or.inl rfl⟩⟩
                        exact (c.toHom.map_rel hsf).1
                      exact (ConnectedComponent.eq.mpr hadj0.reachable.symm).trans (hcomp_eq p.1)
                  refine ⟨⟨hadj.1, Finset.mem_singleton.mpr hcomp_p⟩, fun hRC => hadj.2 ?_⟩
                  dsimp [R]; rwa [hcomp_p] }
            injective' := fun p q h => by
              have h1 := c.injective h
              have hfst : (e p.1).1 = (e q.1).1 := congrArg Sigma.fst h1
              have hp1 : p.1 = q.1 := e.injective (Subtype.ext hfst)
              have hval : p.2.val = q.2.val := congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h1
              exact Sigma.ext hp1 (heq_of_eq (Fin.ext hval)) }
        exact hRC_B C S_C.card c'
      · change S_C.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hpart : Top.card = ∑ C : G.ConnectedComponent, (Top.filter (fun j => compOf j = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hj => ⟨compOf j, hj, rfl⟩, fun ⟨_, hj, _⟩ => hj⟩
      · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_le : Top.card ≤ T.card := by
      rw [hpart]
      calc ∑ C : G.ConnectedComponent, (Top.filter (fun j => compOf j = C)).card
          ≤ ∑ C : G.ConnectedComponent, (if C ∈ T then 1 else 0) := Finset.sum_le_sum (fun C _ => hcapC C)
        _ = T.card := by simp
    change q ≤ T.card at hsum_le; omega

/-! ### Part 4: Unified Greedy Component-Split Bound on `Δ(G) ≤ 2` -/

/-- Unified split of a single `Δ(G) ≤ 2` component `C` at parameter `a` (`0 ≤ a ≤ |C| / 2`):
- Red gets at most `2 * a + 1` non-isolated vertices (so at most `a` vertex-disjoint stars!).
- Blue gets at most `|C| - 2 * a + (if IsCycleComp G C then 1 else 0)` non-isolated vertices
  (so for any bipartite component, Blue gets at most `|C| / 2 - a` stars — ZERO loss;
   for an odd cycle, Blue gets `2 * (|C| / 2 - a) + 2` vertices!). -/
private lemma comp_unified_split {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent)
    (a : ℕ) (ha : a ≤ C.supp.ncard / 2) :
    ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ 2 * a + 1 ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v)).card ≤
        C.supp.ncard - 2 * a + (if IsCycleComp G C then 1 else 0) := by
  let k := C.supp.ncard
  rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
  · obtain ⟨f, hf⟩ := hP
    -- Color edge `(i, i + 1)` Red iff `i < 2 * a`!
    let R_C : SimpleGraph (Fin N) :=
      { Adj := fun u v => ∃ (i : ℕ) (hi : i + 1 < k), i < 2 * a ∧
          ((u = (f ⟨i, by omega⟩).1 ∧ v = (f ⟨i + 1, hi⟩).1) ∨ (v = (f ⟨i, by omega⟩).1 ∧ u = (f ⟨i + 1, hi⟩).1))
        symm := ⟨fun _ _ ⟨i, hi, hlt, h⟩ => ⟨i, hi, hlt, h.symm⟩⟩
        loopless := ⟨fun x ⟨i, hi, _, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
          · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this⟩ }
    have hRC_le : R_C ≤ compSubgraph G {C} := by
      intro u v ⟨i, hi, _, h⟩
      have hadj : G.Adj (f ⟨i, by omega⟩).1 (f ⟨i + 1, hi⟩).1 := (hf _ _).mpr (Or.inl rfl)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
      · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    refine ⟨R_C, hRC_le, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R_C.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨i, hi, hlt, h⟩ := (mem_neighborFinset _ _ _).mp hw
        rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).card ≤ 2 * a + 1 := by
        have him : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image Fin.val ⊆ Finset.range (2 * a + 1) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]; have := (Finset.mem_filter.mp hj).2; omega
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc; exact hc
      omega
    · rw [if_neg (fun h => not_path_and_cycle G C ⟨f, hf⟩ h), add_zero]
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hadj.1.2)
        have hwC : w ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.eq.mpr hadj.1.1.reachable.symm).trans hvC
        let i := f.symm ⟨v, hvC⟩; let j := f.symm ⟨w, hwC⟩
        have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        have hwj : (f j).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwC⟩)
        have hG' : G.Adj (f i).1 (f j).1 := by rw [hvi, hwj]; exact hadj.1.1
        have hi_ge : 2 * a ≤ i.val := by
          rcases (hf i j).mp hG' with h1 | h2
          · by_contra hlt; exact hadj.2 ⟨i.val, by omega, by omega, Or.inl ⟨hvi.symm, hwj.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h1.symm))⟩⟩
          · by_contra hlt; exact hadj.2 ⟨j.val, by omega, by omega, Or.inr ⟨hwj.symm, hvi.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h2.symm))⟩⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ge⟩, hvi⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val)).card ≤ k - 2 * a := by
        have him : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val)).image Fin.val ⊆ Finset.Ico (2 * a) k := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc; exact hc
      omega
  · -- Cycle `C_k` (`k ≥ 3`): color `(i, (i+1)%k)` Red iff `i < 2 * a`!
    obtain ⟨hk3, f, hf⟩ := hCyc
    let R_C : SimpleGraph (Fin N) :=
      { Adj := fun u v => ∃ (i : Fin k), i.val < 2 * a ∧
          ((u = (f i).1 ∧ v = (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1) ∨
           (v = (f i).1 ∧ u = (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1))
        symm := ⟨fun _ _ ⟨i, hlt, h⟩ => ⟨i, hlt, h.symm⟩⟩
        loopless := ⟨fun x ⟨i, _, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
            by_cases hi : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hi] at this; omega
            · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
              omega
          · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this
            by_cases hi : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hi] at this; omega
            · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
              omega⟩ }
    have hRC_le : R_C ≤ compSubgraph G {C} := by
      intro u v ⟨i, _, h⟩
      have hadj : G.Adj (f i).1 (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := (hf _ _).mpr (Or.inl rfl)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
      · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    refine ⟨R_C, hRC_le, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R_C.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨i, hlt, h⟩ := (mem_neighborFinset _ _ _).mp hw
        rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        · refine Finset.mem_image.mpr ⟨⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          show (i.val + 1) % k ≤ 2 * a
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1]; omega
          · rw [show i.val + 1 = k by omega, Nat.mod_self]; omega
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).card ≤ 2 * a + 1 := by
        have him : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image Fin.val ⊆ Finset.range (2 * a + 1) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]; have := (Finset.mem_filter.mp hj).2; omega
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc; exact hc
      have h3 := le_trans h1 h2
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) h3
      ext v; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))
    · rw [if_pos ⟨hk3, f, hf⟩]
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val ∨ j.val = 0)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hadj.1.2)
        have hwC : w ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.eq.mpr hadj.1.1.reachable.symm).trans hvC
        let i := f.symm ⟨v, hvC⟩; let j := f.symm ⟨w, hwC⟩
        have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        have hwj : (f j).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwC⟩)
        have hG' : G.Adj (f i).1 (f j).1 := by rw [hvi, hwj]; exact hadj.1.1
        have hi_good : 2 * a ≤ i.val ∨ i.val = 0 := by
          by_contra hbad; push Not at hbad
          rcases (hf i j).mp hG' with h1 | h2
          · exact hadj.2 ⟨i, hbad.1, Or.inl ⟨hvi.symm, hwj.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h1.symm))⟩⟩
          · by_cases hlt : j.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at h2
              exact hadj.2 ⟨j, by omega, Or.inr ⟨hwj.symm, hvi.symm.trans (congrArg (fun x => (f x).1) (Fin.ext (by show i.val = (j.val + 1) % k; rw [Nat.mod_eq_of_lt hlt]; exact h2.symm)))⟩⟩
            · have hmod : (j.val + 1) % k = 0 := by rw [show j.val + 1 = k by omega, Nat.mod_self]
              rw [hmod] at h2; omega
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_good⟩, hvi⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val ∨ j.val = 0)).card ≤ k - 2 * a + 1 := by
        have him : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val ∨ j.val = 0)).image Fin.val ⊆
            insert 0 (Finset.Ico (2 * a) k) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rcases (Finset.mem_filter.mp hj).2 with hge | h0
          · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hge, j.isLt⟩)
          · exact Finset.mem_insert.mpr (Or.inl h0)
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
        have hi := Finset.card_insert_le 0 (Finset.Ico (2 * a) k)
        rw [Nat.card_Ico] at hi; omega
      have h3 := le_trans h1 h2
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) h3
      ext v; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))

/-- Helper: if a graph `F` is a disjoint union of `Comp_i ≤ compSubgraph G {C_i}` with
`noniso(Comp_i) ≤ v_i`, then `starForest s n ⊑ F` implies `s ≤ ∑ i, v_i / 2`! -/
private lemma starForest_stars_le_sum_half_noniso {N s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (F : SimpleGraph (Fin N)) (hFle : F ≤ G)
    (n : Fin s → ℕ) (hn1 : ∀ i, 1 ≤ n i)
    (hcont : (starForest s n).IsContained F) :
    s ≤ ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ F.degree v)).card / 2 := by
  obtain ⟨c⟩ := hcont
  let compOf : Fin s → G.ConnectedComponent := fun i => G.connectedComponentMk (c ⟨i, 0⟩)
  have hcap : ∀ C : G.ConnectedComponent,
      (Finset.univ.filter (fun i : Fin s => compOf i = C)).card ≤
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ F.degree v)).card / 2 := by
    intro C
    let S_C := Finset.univ.filter (fun i : Fin s => compOf i = C)
    -- Each star `i ∈ S_C` contributes 2 distinct vertices `c ⟨i, 0⟩` and `c ⟨i, ⟨1, _⟩⟩` in `C.supp` with `F.degree ≥ 1`!
    let Dom : Finset (Fin s × Fin 2) := S_C ×ˢ (Finset.univ : Finset (Fin 2))
    let φ : Fin s × Fin 2 → Fin N := fun p =>
      if p.2.val = 0 then c ⟨p.1, 0⟩ else c ⟨p.1, ⟨1, by have := hn1 p.1; omega⟩⟩
    have hinj : Function.Injective φ := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      dsimp only [φ] at h
      by_cases hb1 : b₁.val = 0 <;> by_cases hb2 : b₂.val = 0
      · simp only [hb1, hb2, ↓reduceIte] at h
        have hc := c.injective h; have hi : i₁ = i₂ := congrArg Sigma.fst hc
        exact Prod.ext hi (Fin.ext (hb1.trans hb2.symm))
      · simp only [hb1, hb2, ↓reduceIte] at h
        have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective h); simp at this
      · simp only [hb1, hb2, ↓reduceIte] at h
        have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective h); simp at this
      · simp only [hb1, hb2, ↓reduceIte] at h
        have hc := c.injective h; have hi : i₁ = i₂ := congrArg Sigma.fst hc
        have h1 : b₁.val = 1 := by have := b₁.isLt; omega
        have h2 : b₂.val = 1 := by have := b₂.isLt; omega
        exact Prod.ext hi (Fin.ext (h1.trans h2.symm))
    have hsub : Dom.image φ ⊆ Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ F.degree v) := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨i, b⟩, hx, rfl⟩
      have hiC : compOf i = C := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hadj : F.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf i ⟨0, hn1 i⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hb : b.val = 0
        · have hv : φ (i, b) = c ⟨i, 0⟩ := by dsimp [φ]; rw [if_pos hb]
          rw [hv]; exact (ConnectedComponent.mem_supp_iff _ _).mpr hiC
        · have hv : φ (i, b) = c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩ := by dsimp [φ]; rw [if_neg hb]
          rw [hv, ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr (hFle hadj).reachable.symm).trans hiC
      · by_cases hb : b.val = 0
        · have hv : φ (i, b) = c ⟨i, 0⟩ := by dsimp [φ]; rw [if_pos hb]
          rw [hv, ← F.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩, (mem_neighborFinset _ _ _).mpr hadj⟩
        · have hv : φ (i, b) = c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩ := by dsimp [φ]; rw [if_neg hb]
          rw [hv, ← F.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨c ⟨i, 0⟩, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at h1
    dsimp only [Dom] at h1
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact (Nat.le_div_iff_mul_le (by decide)).mpr h1
  have hpart : s = ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun i : Fin s => compOf i = C)).card := by
    rw [← Finset.card_biUnion]
    · have : Finset.univ.biUnion (fun C : G.ConnectedComponent => Finset.univ.filter (fun i : Fin s => compOf i = C)) = Finset.univ := by
        ext i; simp
      rw [this, Finset.card_univ, Fintype.card_fin]
    · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]; exact Finset.sum_le_sum (fun C _ => hcap C)

set_option maxHeartbeats 800000 in
/-- **Unified Greedy Split Bound (`deg_le_two_nu_bound`)**:
In any `Δ(G) ≤ 2` graph arrowing `F(s, n)` vs `F(t, m)` (`n 0 = m 0 = 2`, `1 ≤ n i, m j ≤ 2`),
setting `nuTot := ∑ C, C.supp.ncard / 2` and `OddPaths := {C | IsPathComp G C ∧ Even C.supp.ncard}`:
- `s + t - 2 ≤ nuTot`, AND
- If `nuTot = s + t - 2`, then `s + q ≤ ∑ C ∈ EvenPaths ∪ OddCycles, C.supp.ncard / 2`!
(In particular, since `OddPaths` has `≥ OddPaths.card` matching edges, `OddPaths.card ≤ t - q - 2`
is impossible — contradicting `OddPaths.card = t - q - 1`!) -/
theorem deg_le_two_nu_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let nuTot := ∑ C : G.ConnectedComponent, C.supp.ncard / 2
    let OddCyc := Finset.univ.filter (fun C : G.ConnectedComponent => IsCycleComp G C ∧ Odd C.supp.ncard)
    let EvenPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Odd C.supp.ncard)
    let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
    s + t - 2 ≤ nuTot ∧
      (nuTot = s + t - 2 → s + q ≤ ∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2) := by
  intro nuTot OddCyc EvenPaths q
  -- Order all components as `L = EvenPaths.toList ++ OddCyc.toList ++ Rest.toList`!
  let Rest := Finset.univ \ (EvenPaths ∪ OddCyc)
  have hdisj_EO : Disjoint EvenPaths OddCyc := by
    rw [Finset.disjoint_left]; intro C h1 h2
    exact not_path_and_cycle G C (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  let L : List G.ConnectedComponent := EvenPaths.toList ++ OddCyc.toList ++ Rest.toList
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, Finset.nodup_toList _, fun C hC1 C' hC2 heq => ?_⟩
    · rw [List.nodup_append]; refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun C hC1 C' hC2 heq => ?_⟩
      subst heq; exact Finset.disjoint_left.mp hdisj_EO (Finset.mem_toList.mp hC1) (Finset.mem_toList.mp hC2)
    · subst heq
      have h1 : C ∈ EvenPaths ∪ OddCyc := by
        rcases List.mem_append.mp hC1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_toList.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_toList.mp h)
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hC2)).2 h1
  have hL_mem : ∀ C : G.ConnectedComponent, C ∈ L := fun C => by
    by_cases h1 : C ∈ EvenPaths
    · exact List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.mpr h1))
    · by_cases h2 : C ∈ OddCyc
      · exact List.mem_append_left _ (List.mem_append_right _ (Finset.mem_toList.mpr h2))
      · exact List.mem_append_right _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_union.mp h).elim h1 h2⟩))
  have hlist_sum_eq : ∀ (xs : List G.ConnectedComponent) (g : G.ConnectedComponent → ℕ), xs.Nodup →
      ∑ C ∈ xs.toFinset, g C = (xs.map g).sum := by
    intro xs g hnd; induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have hxnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hnd.1
      rw [List.toFinset_cons, Finset.sum_insert hxnot, List.map_cons, List.sum_cons, ih hnd.2]
  have hlist_map_le : ∀ (xs : List G.ConnectedComponent) (f g : G.ConnectedComponent → ℕ),
      (∀ C ∈ xs, f C ≤ g C) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro xs f g hle; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle x List.mem_cons_self
      have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)); omega
  have hL_sum : (L.map (fun C => C.supp.ncard / 2)).sum = nuTot := by
    have htoF : L.toFinset = Finset.univ := by ext C; simp [hL_mem C]
    rw [← hlist_sum_eq L _ hL_nodup, htoF]
  -- Helper: given a prefix length `k ≤ L.length` and split parameter `a` on `L[k]` (if `k < L.length`),
  -- color `L[0..k-1]` all Red, `L[k]` split at `a`, `L[k+1..]` all Blue!
  have hsplit_color : ∀ (k : ℕ) (hk : k ≤ L.length) (a : ℕ)
      (ha : ∀ hlt : k < L.length, a ≤ L[k].supp.ncard / 2),
      ∃ R : SimpleGraph (Fin N), R ≤ G ∧
        (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card / 2) ≤
          ((L.take k).map (fun C => C.supp.ncard / 2)).sum + a ∧
        (∀ hlt : k < L.length, ¬ (IsCycleComp G L[k] ∧ Odd L[k].supp.ncard) →
          (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2) ≤
            nuTot - (((L.take k).map (fun C => C.supp.ncard / 2)).sum + a)) ∧
        (∀ hlt : k < L.length,
          (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2) ≤
            nuTot - (((L.take k).map (fun C => C.supp.ncard / 2)).sum + a) + 1) ∧
        (∀ hlt : k < L.length,
          (Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v)).card ≤
            2 * (nuTot - (((L.take k).map (fun C => C.supp.ncard / 2)).sum + a)) + 2 +
              ((L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc)).length) := by
    intro k hk a ha
    have hcomp_R : ∀ C : G.ConnectedComponent,
        ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
          (C ∈ L.take k → R_C = compSubgraph G {C}) ∧
          (∀ hlt : k < L.length, C = L[k] →
            (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ 2 * a + 1 ∧
            (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v)).card ≤
              C.supp.ncard - 2 * a + (if IsCycleComp G C then 1 else 0)) ∧
          (C ∈ L.drop (k + 1) → R_C = ⊥) := by
      intro C
      by_cases h1 : C ∈ L.take k
      · refine ⟨compSubgraph G {C}, le_rfl, fun _ => rfl, ?_, ?_⟩
        · intro hlt heq; exfalso
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h1
          have h1' : L[i]'(by simp at hi; omega) = L[k] := by simpa [List.getElem_take] using hi_eq.trans heq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, by simp at hi; omega⟩) (a₂ := ⟨k, hlt⟩) h1')
          simp at hi this; omega
        · intro h2; exfalso
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h1
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h2
          simp only [List.length_take, List.getElem_take] at hi hi_eq
          simp only [List.length_drop, List.getElem_drop] at hj hj_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k + 1 + j, by omega⟩) (hi_eq.trans hj_eq.symm))
          simp at this; omega
      · by_cases h2 : ∃ hlt : k < L.length, C = L[k]
        · obtain ⟨hlt, rfl⟩ := h2
          obtain ⟨R_C, hle, hRni, hBni⟩ := comp_unified_split G hdeg L[k] a (ha hlt)
          refine ⟨R_C, hle, fun h => absurd h h1, fun _ _ => ⟨hRni, hBni⟩, fun h3 => ?_⟩
          exfalso; obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h3
          simp only [List.length_drop, List.getElem_drop] at hj hj_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨k + 1 + j, by omega⟩) (a₂ := ⟨k, hlt⟩) hj_eq)
          simp at this; omega
        · refine ⟨⊥, bot_le, fun h => absurd h h1, fun hlt heq => absurd ⟨hlt, heq⟩ h2, fun _ => rfl⟩
    choose RC hRC_le hRC_pre hRC_mid hRC_post using hcomp_R
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => (RC (G.connectedComponentMk x)).Adj x y
        symm := ⟨fun x y h => by
          have hG : G.Adj x y := (hRC_le _ h).1
          have hcomp : G.connectedComponentMk y = G.connectedComponentMk x := ConnectedComponent.eq.mpr hG.reachable.symm
          rw [hcomp]; exact (RC _).adj_symm h⟩
        loopless := ⟨fun x h => (RC _).loopless.irrefl x h⟩ }
    have hRle : R ≤ G := fun x y h => (hRC_le _ h).1
    -- Component-wise non-isolated vertex count equals `(RC C)` / `(compSubgraph G {C} \ RC C)`!
    have hR_comp : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card =
          (Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)).card := by
      intro C; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvC, hpos⟩
        rw [← R.card_neighborFinset_eq_degree] at hpos; rw [← (RC C).card_neighborFinset_eq_degree]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hw' : (RC C).Adj v w := by
          have := (mem_neighborFinset _ _ _).mp hw
          dsimp [R] at this; rwa [(ConnectedComponent.mem_supp_iff _ _).mp hvC] at this
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hw'⟩
      · intro hpos
        rw [← (RC C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp (hRC_le C hadj).2)
        refine ⟨hvC, ?_⟩
        rw [← R.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr (by dsimp [R]; rwa [(ConnectedComponent.mem_supp_iff _ _).mp hvC])⟩
    have hB_comp : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card =
          (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ RC C).degree v)).card := by
      intro C; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvC, hpos⟩
        rw [← (G \ R).card_neighborFinset_eq_degree] at hpos; rw [← (compSubgraph G {C} \ RC C).card_neighborFinset_eq_degree]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC' := (ConnectedComponent.mem_supp_iff _ _).mp hvC
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr
          ⟨⟨hadj.1, Finset.mem_singleton.mpr hvC'⟩, fun h => hadj.2 (by dsimp [R]; rwa [hvC'])⟩⟩
      · intro hpos
        rw [← (compSubgraph G {C} \ RC C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC' : G.connectedComponentMk v = C := Finset.mem_singleton.mp hadj.1.2
        refine ⟨(ConnectedComponent.mem_supp_iff _ _).mpr hvC', ?_⟩
        rw [← (G \ R).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨hadj.1.1, fun h => hadj.2 (by dsimp [R] at h; rwa [hvC'] at h)⟩⟩
    have hsum_L : ∀ (g : G.ConnectedComponent → ℕ), ∑ C : G.ConnectedComponent, g C = (L.map g).sum := by
      intro g; have htoF : L.toFinset = Finset.univ := by ext C; simp [hL_mem C]
      rw [← htoF, hlist_sum_eq L g hL_nodup]
    have hni_le_card : ∀ (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (C : G.ConnectedComponent), F ≤ compSubgraph G {C} →
        (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card ≤ C.supp.ncard := by
      intro F _ C hFle
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v) ⊆ C.supp.toFinset := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← F.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr
          (Finset.mem_singleton.mp (hFle ((mem_neighborFinset _ _ _).mp hw)).2))
      have h1 := Finset.card_le_card hsub; rwa [← Set.ncard_eq_toFinset_card'] at h1
    have hR_le_nu : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card / 2 ≤ C.supp.ncard / 2 :=
      fun C => by rw [hR_comp]; exact Nat.div_le_div_right (hni_le_card _ _ (hRC_le _))
    have hB_le_nu : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2 ≤ C.supp.ncard / 2 :=
      fun C => by rw [hB_comp]; exact Nat.div_le_div_right (hni_le_card _ _ sdiff_le)
    have hB_zero_pre : ∀ C ∈ L.take k,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card = 0 := by
      intro C hC; rw [hB_comp, hRC_pre C hC, Finset.card_eq_zero]
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree,
          Finset.card_eq_zero.mpr (by ext w; simp)]; omega
    refine ⟨R, hRle, ?_, ?_, ?_, ?_⟩
    · -- Red stars bound
      rw [hsum_L]
      by_cases hlt : k < L.length
      · have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
          conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
        conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have h1 := hlist_map_le (L.take k) _ _ (fun C _ => hR_le_nu C)
        have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ R.degree v)).card / 2 ≤ a := by
          rw [hR_comp]; have := (hRC_mid L[k] hlt rfl).1; omega
        have h3 : ((L.drop (k + 1)).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card / 2)).sum = 0 := by
          refine List.sum_eq_zero (fun x hx => ?_)
          rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
          rw [hR_comp, hRC_post C hC]
          refine Nat.div_eq_of_lt ?_
          rw [Finset.card_eq_zero.mpr (by ext v; simp)]
          decide
        omega
      · have htake : L.take k = L := List.take_of_length_le (by omega)
        rw [htake]
        have h1 := hlist_map_le L _ _ (fun C _ => hR_le_nu C)
        omega
    · -- Blue stars bound (bipartite split -> ZERO loss!)
      intro hlt hnotOdd
      rw [hsum_L]
      have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
      have hnu_split : nuTot = ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2 +
          ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
        rw [← hL_sum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2)).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        rw [hB_zero_pre C hC]; rfl
      have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ (G \ R).degree v)).card / 2 ≤
          L[k].supp.ncard / 2 - a := by
        rw [hB_comp]; have hB := (hRC_mid L[k] hlt rfl).2
        by_cases hCyc : IsCycleComp G L[k]
        · have hev : Even L[k].supp.ncard := Nat.not_odd_iff_even.mp (fun ho => hnotOdd ⟨hCyc, ho⟩)
          rw [if_pos hCyc] at hB; rcases hev with ⟨m, hm⟩; have := ha hlt; omega
        · rw [if_neg hCyc, add_zero] at hB; have := ha hlt; omega
      have h3 := hlist_map_le (L.drop (k + 1)) _ _ (fun C _ => hB_le_nu C)
      have := ha hlt; omega
    · -- Blue stars bound (general -> at most +1 loss!)
      intro hlt
      rw [hsum_L]
      have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
      have hnu_split : nuTot = ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2 +
          ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
        rw [← hL_sum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2)).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        rw [hB_zero_pre C hC]; rfl
      have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ (G \ R).degree v)).card / 2 ≤
          L[k].supp.ncard / 2 - a + 1 := by
        rw [hB_comp]; have hB := (hRC_mid L[k] hlt rfl).2; have := ha hlt; split_ifs at hB <;> omega
      have h3 := hlist_map_le (L.drop (k + 1)) _ _ (fun C _ => hB_le_nu C)
      have := ha hlt; omega
    · -- Blue vertex count bound!
      intro hlt
      have hni_part : (Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v)).card ≤
          ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card := by
        have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v) ⊆
            Finset.univ.biUnion (fun C : G.ConnectedComponent => Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)) := by
          intro v hv; exact Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, (Finset.mem_filter.mp hv).2⟩⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      refine le_trans hni_part ?_
      rw [hsum_L]
      have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
      have hnu_split : nuTot = ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2 +
          ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
        rw [← hL_sum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card)).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        rw [hB_comp, hRC_pre C hC]
        have h0 : (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ compSubgraph G {C}).degree v)).card = 0 := by
          rw [Finset.card_eq_zero]; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr (by ext w; simp)]; omega
        exact h0
      have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ (G \ R).degree v)).card ≤
          2 * (L[k].supp.ncard / 2 - a) + 2 := by
        rw [hB_comp]; have hB := (hRC_mid L[k] hlt rfl).2; have := ha hlt; split_ifs at hB <;> omega
      have h3 : ((L.drop (k + 1)).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card)).sum ≤
          2 * ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum +
            ((L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc)).length := by
        have hcard_le : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 2 * (C.supp.ncard / 2) + (if C ∈ EvenPaths ∪ OddCyc then 1 else 0) := by
          intro C
          by_cases hodd : Odd C.supp.ncard
          · have hmem : C ∈ EvenPaths ∪ OddCyc := by
              rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hodd⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCyc, hodd⟩)
            rw [if_pos hmem]; omega
          · have hev := Nat.not_odd_iff_even.mp hodd; rcases hev with ⟨r, hr⟩; omega
        have hsum_step : ∀ (xs : List G.ConnectedComponent),
            (xs.map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card)).sum ≤
              2 * (xs.map (fun C => C.supp.ncard / 2)).sum + (xs.filter (fun C => decide (C ∈ EvenPaths ∪ OddCyc))).length := by
          intro xs; induction xs with
          | nil => simp
          | cons C xs ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            have hC1 : (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card ≤ C.supp.ncard := by
              rw [hB_comp]; exact hni_le_card _ _ sdiff_le
            have hC2 := hcard_le C
            by_cases hmem : C ∈ EvenPaths ∪ OddCyc
            · rw [if_pos hmem] at hC2; rw [decide_eq_true hmem]; simp only [↓reduceIte, List.length_cons]; omega
            · rw [if_neg hmem] at hC2; rw [decide_eq_false hmem]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        exact hsum_step (L.drop (k + 1))
      have := ha hlt; omega
  -- Now find the first prefix index `k` where `((L.take k).map ν).sum ≤ s - 1` and either `k = L.length` or adding `L[k]` exceeds `s - 1`!
  have hex_k : ∃ k : ℕ, k ≤ L.length ∧
      ((L.take k).map (fun C => C.supp.ncard / 2)).sum ≤ s - 1 ∧
      (∀ hlt : k < L.length, s ≤ ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2) := by
    let P_idx := (Finset.range (L.length + 1)).filter (fun k => ((L.take k).map (fun C => C.supp.ncard / 2)).sum ≤ s - 1)
    have hP_ne : P_idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    let k0 := P_idx.max' hP_ne
    have hk0_mem := Finset.max'_mem P_idx hP_ne
    have hk0_le : k0 ≤ L.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1; omega
    refine ⟨k0, hk0_le, (Finset.mem_filter.mp hk0_mem).2, fun hlt => ?_⟩
    by_contra hle; push Not at hle
    have hsucc : k0 + 1 ∈ P_idx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    have := Finset.le_max' P_idx (k0 + 1) hsucc; omega
  obtain ⟨k, hk_le, hpre_le, hpre_max⟩ := hex_k
  let preSum := ((L.take k).map (fun C => C.supp.ncard / 2)).sum
  let a := s - 1 - preSum
  have ha_le : ∀ hlt : k < L.length, a ≤ L[k].supp.ncard / 2 := fun hlt => by have := hpre_max hlt; omega
  obtain ⟨R, hRle, hR_stars, hB_bip, hB_gen, hB_verts⟩ := hsplit_color k hk_le a ha_le
  -- Note: Red NEVER contains `starForest s n` because `preSum + a = s - 1 < s`!
  have hpre_a : preSum + a = s - 1 := by dsimp [a]; omega
  have hnoRed : ¬ (starForest s n).IsContained R := fun hred => by
    have h1 := starForest_stars_le_sum_half_noniso G R hRle n hn1 hred
    change _ ≤ preSum + a at hR_stars; omega
  -- Therefore Blue MUST contain `starForest t m`!
  have hblue : (starForest t m).IsContained (G \ R) := (hArr R hRle).resolve_left hnoRed
  have hB_stars_raw := starForest_stars_le_sum_half_noniso G (G \ R) sdiff_le m hm1 hblue
  have hB_stars : t ≤ ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2 := by
    convert hB_stars_raw using 1
    refine Finset.sum_congr rfl (fun C _ => congrArg (· / 2) (by
      congr 1; ext v; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact and_congr_right fun _ => iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))))
  have hB_ni := starForest_noniso_card_le hm1 hblue
  have hsum_m : ∑ j : Fin t, (m j + 1) = 2 * t + q := by
    have hm2 : ∀ j, m j ≤ 2 := fun j => le_trans (hm (show (⟨0, ht⟩ : Fin t) ≤ j from Nat.zero_le _)) (le_of_eq hm0)
    have hterm : ∀ j : Fin t, m j + 1 = 2 + (if m j = 2 then 1 else 0) := fun j => by
      have := hm1 j; have := hm2 j; split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_boole]
    simp [q, mul_comm]
  have hk_lt : k < L.length := by
    by_contra hge
    have hk_eq : k = L.length := by omega
    have hpre_eq : preSum = nuTot := by dsimp [preSum]; rw [hk_eq, List.take_length, hL_sum]
    rcases hArr G le_rfl with hredG | hblueG
    · have h1_raw := starForest_stars_le_sum_half_noniso G G le_rfl n hn1 hredG
      have h1 : s ≤ ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ G.degree v)).card / 2 := by
        convert h1_raw using 1
        refine Finset.sum_congr rfl (fun C _ => congrArg (· / 2) (by
          congr 1; ext v; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact and_congr_right fun _ => iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))))
      have h2 : ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ G.degree v)).card / 2 ≤ nuTot := by
        refine Finset.sum_le_sum (fun C _ => Nat.div_le_div_right ?_)
        have hsub : Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ G.degree v) ⊆ C.supp.toFinset := fun v hv =>
          Set.mem_toFinset.mpr (Finset.mem_filter.mp hv).2.1
        have hc := Finset.card_le_card hsub; rwa [← Set.ncard_eq_toFinset_card'] at hc
      change preSum ≤ s - 1 at hpre_le; omega
    · have h0 : ∀ v : Fin N, (G \ G).degree v ≤ 0 := fun v => by
        rw [← (G \ G).card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr (by ext w; simp)]
      exact not_isContained_starForest_of_degree_le ht h0 (by omega) hblueG
  have hnu_ge_s : s ≤ nuTot := by
    have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk_lt]
    have hnu_split : nuTot = preSum + L[k].supp.ncard / 2 + ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
      rw [← hL_sum]; dsimp [preSum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
    have hLk := hpre_max hk_lt; change s ≤ preSum + L[k].supp.ncard / 2 at hLk; omega
  constructor
  · have hbg := hB_gen hk_lt; change _ ≤ nuTot - (preSum + a) + 1 at hbg; omega
  · intro hnu_eq
    -- Since `nuTot = s + t - 2` and `t ≤ nuTot - (s - 1) + 1 = t`, `L[k]` MUST be an odd cycle!
    have hLk_odd : IsCycleComp G L[k] ∧ Odd L[k].supp.ncard := by
      by_contra hnot; have hbb := hB_bip hk_lt hnot; change _ ≤ nuTot - (preSum + a) at hbb; omega
    have hq_le_drop : q ≤ ((L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc)).length := by
      have hbv := hB_verts hk_lt; change _ ≤ 2 * (nuTot - (preSum + a)) + 2 + _ at hbv; omega
    let EO := EvenPaths.toList ++ OddCyc.toList
    have hEO_len : EO.length = EvenPaths.toList.length + OddCyc.toList.length := List.length_append
    have hL_eq : L = EO ++ Rest.toList := rfl
    have hL_len : L.length = EO.length + Rest.toList.length := by rw [hL_eq, List.length_append]
    have hEO_sum : (EO.map (fun C => C.supp.ncard / 2)).sum = ∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2 := by
      have hEO_nd : EO.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun C h1 C' h2 heq => by subst heq; exact Finset.disjoint_left.mp hdisj_EO (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2)⟩
      have hEO_toF : EO.toFinset = EvenPaths ∪ OddCyc := by ext C; simp [EO]
      rw [← hEO_toF, hlist_sum_eq EO _ hEO_nd]
    have hk_lt_EO : k < EO.length := by
      by_contra hge
      have hmem_R : L[k] ∈ Rest.toList := by
        have : L[k] = Rest.toList[k - EO.length]'(by omega) := by
          simp only [hL_eq]; rw [List.getElem_append_right (by omega)]
        rw [this]; exact List.getElem_mem _
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hmem_R)).2
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLk_odd⟩))
    have htake_eq : L.take k = EO.take k := by
      rw [hL_eq, List.take_append_of_le_length (by omega)]
    have hdrop_filter : (L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc) = EO.drop (k + 1) := by
      rw [hL_eq, List.drop_append_of_le_length (by omega), List.filter_append]
      have h1 : (EO.drop (k + 1)).filter (fun C => decide (C ∈ EvenPaths ∪ OddCyc)) = EO.drop (k + 1) := by
        refine List.filter_eq_self.mpr (fun C hC => decide_eq_true ?_)
        rcases List.mem_append.mp (List.mem_of_mem_drop hC) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_toList.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_toList.mp h)
      have h2 : Rest.toList.filter (fun C => decide (C ∈ EvenPaths ∪ OddCyc)) = [] := by
        refine List.filter_eq_nil_iff.mpr (fun C hC => ?_)
        simp [(Finset.mem_sdiff.mp (Finset.mem_toList.mp hC)).2]
      rw [h1, h2, List.append_nil]
    have hEO_split : EO = EO.take k ++ L[k] :: EO.drop (k + 1) := by
      have hLk_eq : L[k] = EO[k]'hk_lt_EO := by simp only [hL_eq]; rw [List.getElem_append_left hk_lt_EO]
      rw [hLk_eq]; conv_lhs => rw [← List.take_append_drop k EO, List.drop_eq_getElem_cons hk_lt_EO]
    have hdrop_ge : (EO.drop (k + 1)).length ≤ ((EO.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
      have hall_odd : ∀ C ∈ EO.drop (k + 1), 1 ≤ C.supp.ncard / 2 := by
        intro C hC
        have hLk_in_O : L[k] ∈ OddCyc.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLk_odd⟩)
        have hk_ge_E : EvenPaths.toList.length ≤ k := by
          by_contra hltE
          have hmemE : L[k] ∈ EvenPaths.toList := by
            have : L[k] = EvenPaths.toList[k]'(by omega) := by
              simp only [hL_eq, EO]; rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            rw [this]; exact List.getElem_mem _
          exact Finset.disjoint_left.mp hdisj_EO (Finset.mem_toList.mp hmemE) (Finset.mem_toList.mp hLk_in_O)
        have hC_in_O : C ∈ OddCyc.toList := by
          have : EO.drop (k + 1) = OddCyc.toList.drop (k + 1 - EvenPaths.toList.length) := by
            dsimp [EO]; rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
          rw [this] at hC; exact List.mem_of_mem_drop hC
        have hCyc := (Finset.mem_filter.mp (Finset.mem_toList.mp hC_in_O)).2.1
        have := hCyc.1; omega
      have hlen : ∀ (xs : List G.ConnectedComponent), (∀ C ∈ xs, 1 ≤ C.supp.ncard / 2) →
          xs.length ≤ (xs.map (fun C => C.supp.ncard / 2)).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x xs ih => intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
                          have h1 := h x List.mem_cons_self; have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
      exact hlen _ hall_odd
    rw [← hEO_sum]; conv_rhs => rw [hEO_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hdrop_filter] at hq_le_drop
    have hpre_eq : ((EO.take k).map (fun C => C.supp.ncard / 2)).sum = preSum := by dsimp [preSum]; rw [htake_eq]
    have hLk_ge := hpre_max hk_lt
    change s ≤ preSum + L[k].supp.ncard / 2 at hLk_ge
    omega

/-! ### Part 5: Complete Unconditional Universal $D = 2$ Theorem (ALL $s, t \ge 1$) -/

/-- **Main Core Theorem for `Δ(G) ≤ 2` (ALL `s, t ≥ 1`)**:
If `n 0 = m 0 = 2`, `Δ(G) ≤ 2`, and `Arrows G (starForest s n) (starForest t m)`, then
`targetL s t n m 0 ≤ G.edgeSet.ncard`. -/
theorem erdos_561_universal_D2_deg_le_two {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    targetL s t n m 0 ≤ G.edgeSet.ncard := by
  -- WLOG `q + s ≥ p + t` (by symmetry!)
  suffices hWLOG : ∀ {s' t' : ℕ} (hs' : 1 ≤ s') (ht' : 1 ≤ t')
      (n' : Fin s' → ℕ) (m' : Fin t' → ℕ), Antitone n' → Antitone m' →
      (∀ i, 1 ≤ n' i) → (∀ j, 1 ≤ m' j) → n' ⟨0, hs'⟩ = 2 → m' ⟨0, ht'⟩ = 2 →
      (Finset.univ.filter (fun i : Fin s' => n' i = 2)).card + t' ≤
        (Finset.univ.filter (fun j : Fin t' => m' j = 2)).card + s' →
      Arrows G (starForest s' n') (starForest t' m') →
      targetL s' t' n' m' 0 ≤ G.edgeSet.ncard by
    by_cases hle : (Finset.univ.filter (fun i : Fin s => n i = 2)).card + t ≤
        (Finset.univ.filter (fun j : Fin t => m j = 2)).card + s
    · exact hWLOG hs ht n m hn hm hn1 hm1 hn0 hm0 hle hArr
    · rw [targetL_symm_gen hs ht n m]
      exact hWLOG ht hs m n hm hn hm1 hn1 hm0 hn0 (by omega) (arrows_symm hArr)
  intro s' t' hs' ht' n' m' hn' hm' hn1' hm1' hn0' hm0' hbal hArr'
  rw [targetL_D2_formula hs' ht' n' m' hn' hm' hn1' hm1' hn0' hm0']
  set p := (Finset.univ.filter (fun i : Fin s' => n' i = 2)).card
  set q := (Finset.univ.filter (fun j : Fin t' => m' j = 2)).card
  set OddCyc := Finset.univ.filter (fun C : G.ConnectedComponent => IsCycleComp G C ∧ Odd C.supp.ncard)
  set EvenPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Odd C.supp.ncard)
  set OddPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Even C.supp.ncard)
  set nuTot := ∑ C : G.ConnectedComponent, C.supp.ncard / 2
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0'⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0'⟩⟩
  have hOddCyc_eq : OddCyc = Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OddCyc]
    exact (isOddDRegComp_two_iff G hdeg C).symm
  have hr_ge : p + q - 1 ≤ OddCyc.card := by
    rw [hOddCyc_eq]; convert deg_le_two_oddCycles_ge hs' ht' G n' m' hn0' hm0' (fun v => by convert hdeg v) hArr'
  have hb2 : 2 * s' + p + 3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard :=
    deg_le_two_p5_blue_bound hs' ht' G n' m' hn' hn1' hn0' hm0' hdeg hArr'
  obtain ⟨hnu_ge, hnu_eq_cond⟩ := deg_le_two_nu_bound hs' ht' G n' m' hm' hn1' hm1' hm0' hdeg hArr'
  -- Global identity: `e(G) + OddPaths.card = 2 * nuTot + OddCyc.card`
  have hident : G.edgeSet.ncard + OddPaths.card = 2 * nuTot + OddCyc.card := by
    have hG_edges : G.edgeSet.ncard = ∑ C : G.ConnectedComponent, (compEdgeFinset G C).card := by
      have hEq : (compSubgraph G Finset.univ).edgeSet = G.edgeSet := by
        ext e; induction e using Sym2.ind with | _ u v => simp [compSubgraph]
      rw [← hEq, compSubgraph_edgeSet_ncard]
    rw [hG_edges]
    have hO : OddPaths.card = ∑ C : G.ConnectedComponent, (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) := by
      simp [OddPaths]
    have hR : OddCyc.card = ∑ C : G.ConnectedComponent, (if IsCycleComp G C ∧ Odd C.supp.ncard then 1 else 0) := by
      simp [OddCyc]
    rw [hO, hR, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun C _ => comp_edge_nu_identity G hdeg C)
  have hmax : max (p + t') (q + s') = q + s' := max_eq_right hbal
  rw [hmax]
  change s' + t' - 2 ≤ nuTot at hnu_ge
  by_cases hnu_gt : s' + t' - 1 ≤ nuTot
  · omega
  · have hnu_eq : nuTot = s' + t' - 2 := by omega
    have hEO_ge : s' + q ≤ ∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2 := hnu_eq_cond hnu_eq
    -- Disjointness of `OddPaths` from `EvenPaths ∪ OddCyc`, and each `C ∈ OddPaths` has `|C| / 2 ≥ 1`!
    have hdisj : Disjoint OddPaths (EvenPaths ∪ OddCyc) := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have hP := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hE | hO
      · exact (Nat.not_odd_iff_even.mpr hP.2) (Finset.mem_filter.mp hE).2.2
      · exact not_path_and_cycle G C hP.1 (Finset.mem_filter.mp hO).2.1
    have hO_nu : OddPaths.card ≤ ∑ C ∈ OddPaths, C.supp.ncard / 2 := by
      calc OddPaths.card = ∑ _C ∈ OddPaths, 1 := by simp
        _ ≤ ∑ C ∈ OddPaths, C.supp.ncard / 2 := Finset.sum_le_sum (fun C hC => by
            have hev := (Finset.mem_filter.mp hC).2.2
            obtain ⟨v, hv⟩ := C.exists_rep
            have hpos : 1 ≤ C.supp.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr hv⟩
            rcases hev with ⟨r, hr⟩; omega)
    have htot_le : (∑ C ∈ OddPaths, C.supp.ncard / 2) + (∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2) ≤ nuTot := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hp_le : p ≤ s' := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    have hq_le : q ≤ t' := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    omega

/-- **Complete Unconditional Universal $D = 2$ Theorem for Erdős Problem #561 (ALL $s, t \ge 1$)**:
For ALL $s, t \ge 1$ and ALL antitone positive $n : \mathrm{Fin}\, s \to \mathbb{N}$,
$m : \mathrm{Fin}\, t \to \mathbb{N}$ with $n_0 = 2$ and $m_0 = 2$,
$$\hat{R}(F(s, n),\; F(t, m)) = \sum_{k=2}^{s+t} \ell_k(n, m) = s + t + p + q + \max(p + t, q + s) - 3.$$ -/
theorem erdos_561_universal_D2 {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  suffices hInd : ∀ (S : ℕ) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
      (n : Fin s → ℕ) (m : Fin t → ℕ), s + t = S →
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      n ⟨0, hs⟩ = 2 → m ⟨0, ht⟩ = 2 →
      sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 by
    exact hInd (s + t) hs ht n m rfl hn hm hn1 hm1 hn0 hm0
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro s t hs ht n m hS hn hm hn1 hm1 hn0 hm0
    by_cases hs1 : s = 1
    · subst hs1; exact erdos_561_one_vs_stars t ht n m hm hn1 hm1
    by_cases ht1 : t = 1
    · subst ht1
      rw [sizeRamsey_symm_gen n m, targetL_symm_gen hs ht n m]
      exact erdos_561_one_vs_stars s hs m n hn hm1 hn1
    have hs2 : 2 ≤ s := by omega
    have ht2 : 2 ≤ t := by omega
    apply le_antisymm (erdos_561_upper_bound s t hs ht n m hn hm)
    apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
    intro N F hArr
    by_cases hbig : ∃ v : Fin N, 3 ≤ F.degree v
    · obtain ⟨v, hv⟩ := hbig
      have hdel := edgeSet_ncard_eq_degree_add_deleteVertexEdges F v
      have hn2 : ∀ i, n i ≤ 2 := fun i => le_trans (hn (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)) (le_of_eq hn0)
      have hm2 : ∀ j, m j ≤ 2 := fun j => le_trans (hm (show (⟨0, ht⟩ : Fin t) ≤ j from Nat.zero_le _)) (le_of_eq hm0)
      let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
      let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
      have hp_iff := antitone_two_iff_lt hn hn1 hn2
      have hq_iff := antitone_two_iff_lt hm hm1 hm2
      have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
      have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
      by_cases hp2 : 2 ≤ p
      · -- Delete `v` on the Left: `tailSeq n 1` still has `n' 0 = 2` and `p' = p - 1`!
        have hArr' := arrows_deleteVertexEdges_left hs2 hn hArr v
        have hn0' : tailSeq n 1 ⟨0, by omega⟩ = 2 := (hp_iff ⟨1, by omega⟩).mpr (by dsimp; omega)
        have hih := ih (S - 1) (by omega) (by omega) ht (tailSeq n 1) m (by omega)
          (tailSeq_antitone hn 1) hm (tailSeq_pos hn1 1) hm1 hn0' hm0
        have hlb : targetL (s - 1) t (tailSeq n 1) m 0 ≤ (deleteVertexEdges F v).edgeSet.ncard := by
          rw [← hih]; exact sizeRamsey_le_of_arrows _ hArr'
        have hp' : (Finset.univ.filter (fun i : Fin (s - 1) => tailSeq n 1 i = 2)).card = p - 1 := by
          have him : (Finset.univ.filter (fun i : Fin (s - 1) => tailSeq n 1 i = 2)).image (fun i : Fin (s - 1) => (⟨i.val + 1, by omega⟩ : Fin s)) =
              (Finset.univ.filter (fun i : Fin s => n i = 2)).erase ⟨0, hs⟩ := by
            ext i
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨by intro h; have := congrArg Fin.val h; simp at this, hj⟩
            · rintro ⟨hne, hi⟩
              have hiLt := i.isLt
              have hi0 : 1 ≤ i.val := by by_contra h; exact hne (Fin.ext (by dsimp; omega))
              have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
              exact ⟨⟨i.val - 1, by omega⟩, by change n ⟨i.val - 1 + 1, by omega⟩ = 2; rw [hi_eq]; exact hi, hi_eq⟩
          have hinj : Function.Injective (fun i : Fin (s - 1) => (⟨i.val + 1, by omega⟩ : Fin s)) :=
            fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
          have hmem0 : (⟨0, hs⟩ : Fin s) ∈ Finset.univ.filter (fun i : Fin s => n i = 2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩
          rw [← Finset.card_image_of_injective _ hinj, him, Finset.card_erase_of_mem hmem0]
        rw [targetL_D2_formula hs ht n m hn hm hn1 hm1 hn0 hm0]
        rw [targetL_D2_formula (by omega) ht (tailSeq n 1) m (tailSeq_antitone hn 1) hm (tailSeq_pos hn1 1) hm1 hn0' hm0, hp'] at hlb
        omega
      · by_cases hq2 : 2 ≤ q
        · -- Delete `v` on the Right: `tailSeq m 1` still has `m' 0 = 2` and `q' = q - 1`!
          have hArr' := arrows_deleteVertexEdges_right ht2 hm hArr v
          have hm0' : tailSeq m 1 ⟨0, by omega⟩ = 2 := (hq_iff ⟨1, by omega⟩).mpr (by dsimp; omega)
          have hih := ih (S - 1) (by omega) hs (by omega) n (tailSeq m 1) (by omega)
            hn (tailSeq_antitone hm 1) hn1 (tailSeq_pos hm1 1) hn0 hm0'
          have hlb : targetL s (t - 1) n (tailSeq m 1) 0 ≤ (deleteVertexEdges F v).edgeSet.ncard := by
            rw [← hih]; exact sizeRamsey_le_of_arrows _ hArr'
          have hq' : (Finset.univ.filter (fun j : Fin (t - 1) => tailSeq m 1 j = 2)).card = q - 1 := by
            have him : (Finset.univ.filter (fun j : Fin (t - 1) => tailSeq m 1 j = 2)).image (fun j : Fin (t - 1) => (⟨j.val + 1, by omega⟩ : Fin t)) =
                (Finset.univ.filter (fun j : Fin t => m j = 2)).erase ⟨0, ht⟩ := by
              ext j
              simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact ⟨by intro h; have := congrArg Fin.val h; simp at this, hi⟩
              · rintro ⟨hne, hj⟩
                have hjLt := j.isLt
                have hj0 : 1 ≤ j.val := by by_contra h; exact hne (Fin.ext (by dsimp; omega))
                have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                exact ⟨⟨j.val - 1, by omega⟩, by change m ⟨j.val - 1 + 1, by omega⟩ = 2; rw [hj_eq]; exact hj, hj_eq⟩
            have hinj : Function.Injective (fun j : Fin (t - 1) => (⟨j.val + 1, by omega⟩ : Fin t)) :=
              fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
            have hmem0 : (⟨0, ht⟩ : Fin t) ∈ Finset.univ.filter (fun j : Fin t => m j = 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩
            rw [← Finset.card_image_of_injective _ hinj, him, Finset.card_erase_of_mem hmem0]
          rw [targetL_D2_formula hs ht n m hn hm hn1 hm1 hn0 hm0]
          rw [targetL_D2_formula hs (by omega) n (tailSeq m 1) hn (tailSeq_antitone hm 1) hn1 (tailSeq_pos hm1 1) hn0 hm0', hq'] at hlb
          omega
        · -- `p = 1 ∧ q = 1`: delete `v` on the Left -> `tailSeq n 1 = 1^{s-1}` closed by `erdos_561_matching_left`!
          have hp_eq : p = 1 := by omega
          have hq_eq : q = 1 := by omega
          have hArr' := arrows_deleteVertexEdges_left hs2 hn hArr v
          have hall1 : ∀ i : Fin (s - 1), tailSeq n 1 i = 1 := fun i => by
            have hnot2 : n ⟨i.val + 1, by omega⟩ ≠ 2 := fun h => by
              have hlt := (hp_iff ⟨i.val + 1, by omega⟩).mp h; change i.val + 1 < p at hlt; omega
            have h1 := hn1 ⟨i.val + 1, by omega⟩; have h2 := hn2 ⟨i.val + 1, by omega⟩
            change n ⟨i.val + 1, by omega⟩ = 1; omega
          have hmatch := erdos_561_matching_left (s - 1) t (by omega) ht (tailSeq n 1) m
            (tailSeq_antitone hn 1) hm hall1 hm1
          have hlb : targetL (s - 1) t (tailSeq n 1) m 0 ≤ (deleteVertexEdges F v).edgeSet.ncard := by
            rw [← hmatch]; exact sizeRamsey_le_of_arrows _ hArr'
          -- Compute `targetL (s - 1) t (1^{s-1}) m 0 = 2 * s + t - 3` (since `q = 1`):
          have hmatch_val : 2 * s + t - 3 ≤ targetL (s - 1) t (tailSeq n 1) m 0 := by
            unfold targetL
            have hterm : ∀ k ∈ Finset.Icc 2 (s - 1 + t),
                (if k ≤ s then 2 else 1) ≤ ell (s - 1) t (tailSeq n 1) m k := by
              intro k hk; rw [Finset.mem_Icc] at hk
              split_ifs with hks
              · have hle := le_ell_of_add (s := s - 1) (t := t) (n := tailSeq n 1) (m := m) (k := k)
                  ⟨k - 2, by omega⟩ ⟨0, ht⟩ (by dsimp; omega)
                rw [hall1, hm0] at hle; omega
              · obtain ⟨i, j, hij, heq⟩ := ell_achieved (by omega) ht (n := tailSeq n 1) (m := m) hk.1 hk.2
                rw [heq]; have := hall1 i; have := hm1 j; omega
            have hsum := Finset.sum_le_sum hterm
            have hcalc : ∑ k ∈ Finset.Icc 2 (s - 1 + t), (if k ≤ s then 2 else 1) = 2 * s + t - 3 := by
              have hsplit : ∀ k, (if k ≤ s then 2 else 1) = 1 + (if k ≤ s then 1 else 0) := fun k => by split_ifs <;> omega
              simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_boole]
              have h1 : ∑ _k ∈ Finset.Icc 2 (s - 1 + t), 1 = s - 1 + t - 1 := by simp [Nat.card_Icc]
              have h2 : (Finset.Icc 2 (s - 1 + t)).filter (fun k => k ≤ s) = Finset.Icc 2 s := by
                ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
              rw [h1, h2]; simp [Nat.card_Icc]; omega
            rw [hcalc] at hsum; exact hsum
          -- Wait: if `s < t`, `L_0(s,1;t,1) = s + 2t - 1`, so delete on the RIGHT instead!
          by_cases hst : t ≤ s
          · rw [targetL_D2_formula hs ht n m hn hm hn1 hm1 hn0 hm0]
            have hmax : max (p + t) (q + s) = q + s := by omega
            rw [hmax]; omega
          · -- `s < t`: delete on the Right -> `tailSeq m 1 = 1^{t-1}` closed by `erdos_561_matching_right`!
            have hArrR := arrows_deleteVertexEdges_right ht2 hm hArr v
            have hall1R : ∀ j : Fin (t - 1), tailSeq m 1 j = 1 := fun j => by
              have hnot2 : m ⟨j.val + 1, by omega⟩ ≠ 2 := fun h => by
                have hlt := (hq_iff ⟨j.val + 1, by omega⟩).mp h; change j.val + 1 < q at hlt; omega
              have h1 := hm1 ⟨j.val + 1, by omega⟩; have h2 := hm2 ⟨j.val + 1, by omega⟩
              change m ⟨j.val + 1, by omega⟩ = 1; omega
            have hmatchR := erdos_561_matching_right s (t - 1) hs (by omega) n (tailSeq m 1)
              hn (tailSeq_antitone hm 1) hn1 hall1R
            have hlbR : targetL s (t - 1) n (tailSeq m 1) 0 ≤ (deleteVertexEdges F v).edgeSet.ncard := by
              rw [← hmatchR]; exact sizeRamsey_le_of_arrows _ hArrR
            have hmatch_valR : 2 * t + s - 3 ≤ targetL s (t - 1) n (tailSeq m 1) 0 := by
              unfold targetL
              have hterm : ∀ k ∈ Finset.Icc 2 (s + (t - 1)),
                  (if k ≤ t then 2 else 1) ≤ ell s (t - 1) n (tailSeq m 1) k := by
                intro k hk; rw [Finset.mem_Icc] at hk
                split_ifs with hkt
                · have hle := le_ell_of_add (s := s) (t := t - 1) (n := n) (m := tailSeq m 1) (k := k)
                    ⟨0, hs⟩ ⟨k - 2, by omega⟩ (by dsimp; omega)
                  rw [hn0, hall1R] at hle; omega
                · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs (by omega) (n := n) (m := tailSeq m 1) hk.1 hk.2
                  rw [heq]; have := hn1 i; have := hall1R j; omega
              have hsum := Finset.sum_le_sum hterm
              have hcalc : ∑ k ∈ Finset.Icc 2 (s + (t - 1)), (if k ≤ t then 2 else 1) = 2 * t + s - 3 := by
                have hsplit : ∀ k, (if k ≤ t then 2 else 1) = 1 + (if k ≤ t then 1 else 0) := fun k => by split_ifs <;> omega
                simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_boole]
                have h1 : ∑ _k ∈ Finset.Icc 2 (s + (t - 1)), 1 = s + (t - 1) - 1 := by simp [Nat.card_Icc]
                have h2 : (Finset.Icc 2 (s + (t - 1))).filter (fun k => k ≤ t) = Finset.Icc 2 t := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                rw [h1, h2]; simp [Nat.card_Icc]; omega
              rw [hcalc] at hsum; exact hsum
            rw [targetL_D2_formula hs ht n m hn hm hn1 hm1 hn0 hm0]
            have hmax : max (p + t) (q + s) = p + t := by omega
            rw [hmax]; omega
    · push Not at hbig
      exact erdos_561_universal_D2_deg_le_two hs ht F n m hn hm hn1 hm1 hn0 hm0
        (fun v => by have := hbig v; omega) hArr

end UniversalD2

end Erdos561
