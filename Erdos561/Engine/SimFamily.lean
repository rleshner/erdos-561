module

public import Erdos561.BaseCases.UniversalMatching
public import Erdos561.BaseCases.UniversalD2

@[expose] public section

/-!
# Simultaneous-Arrowing Framework for Finite Families of Star-Forest Pairs

This module establishes the core induction engine for the general $s \times t$ proof of
Erdős Problem #561:

1. **Star-Forest Pair Families (`StarPair`, `IsValidFam`, `ArrowsFam`)**:
   A finite family `F : Finset (List ℕ × List ℕ)` of antitone positive star-size lists,
   with antidiagonal maximums `ellFam F k`, length `lenFam F`, total target `targetLFam F`,
   and Young-diagram layer widths `layerW F h`.
2. **Exact Layer-Cake Identity (`targetLFam_eq_sum_layerW`)**:
   $$\mathrm{targetLFam}(F) = \sum_{h = 1}^{\ell_2(F)} W_h(F).$$
3. **Step 1 — High-Degree Vertex Deletion (`step1_highDeg`)**:
   Deleting a vertex `v` of degree `≥ ℓ₂(F)` sends `F ↦ F'` with `ℓ_k(F') = ℓ_{k+1}(F)`
   identically, giving `ℓ₂(F) + targetLFam F' = targetLFam F` and `targetLFam F' < targetLFam F`.
4. **Step 2 — Simultaneous Matching-Drop (`step2_largeMatching`)**:
   Deleting a matching `M` of size `L_len(F)` subtracts one from every positive row, so
   `targetLFam F↓ + lenFam F = targetLFam F`. The target strictly decreases for nonempty families.
5. **Base Cases (`base_ell2_le_two`)**:
   Handles `F = ∅` and `ℓ₂(F) ≤ 2` unconditionally.
-/

namespace Erdos561

open SimpleGraph Finset

section SimFamily
open Classical

/-- A list `a : List ℕ` is a valid star-forest sequence if it is nonempty, all entries are `≥ 1`,
and it is antitone (`a[i] ≥ a[j]` for `i ≤ j`). -/
def IsValidSeq (a : List ℕ) : Prop :=
  a ≠ [] ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.Pairwise (· ≥ ·)

/-- Star forest associated with a list `a : List ℕ`. -/
def starForestL (a : List ℕ) : SimpleGraph (Σ i : Fin a.length, Fin (a[i] + 1)) :=
  starForest a.length (fun i : Fin a.length => a[i])

lemma isValidSeq_antitone {a : List ℕ} (ha : IsValidSeq a) :
    Antitone (fun i : Fin a.length => a[i]) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp ha.2.2 i.val j.val i.isLt j.isLt hlt

lemma isValidSeq_pos {a : List ℕ} (ha : IsValidSeq a) :
    ∀ i : Fin a.length, 1 ≤ a[i] := fun i => ha.2.1 a[i] (List.getElem_mem i.isLt)

lemma isValidSeq_length_pos {a : List ℕ} (ha : IsValidSeq a) : 1 ≤ a.length :=
  List.length_pos_iff.mpr ha.1

/-- Tail of a sequence (`a.tail`), preserving validity when `2 ≤ a.length`. -/
lemma isValidSeq_tail {a : List ℕ} (ha : IsValidSeq a) (h2 : 2 ≤ a.length) :
    IsValidSeq a.tail := by
  cases a with
  | nil => simp at h2
  | cons x xs =>
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp only [List.tail_cons] at h; subst h; simp at h2
    · intro y hy; exact ha.2.1 y (List.mem_cons_of_mem x hy)
    · exact (List.pairwise_cons.mp ha.2.2).2

/-- Decremented sequence `a↓ := (a_i - 1 : a_i ≥ 2)`. -/
def dropSeq (a : List ℕ) : List ℕ :=
  a.filterMap (fun x => if 2 ≤ x then some (x - 1) else none)

/-- Drop `c` from every entry of `a`, keeping entries `≥ c + 1`. -/
def dropSeqIter (a : List ℕ) (c : ℕ) : List ℕ :=
  a.filterMap (fun x => if c + 1 ≤ x then some (x - c) else none)

lemma dropSeqIter_zero {a : List ℕ} (ha : ∀ x ∈ a, 1 ≤ x) : dropSeqIter a 0 = a := by
  unfold dropSeqIter
  conv_rhs => rw [← List.filterMap_some (l := a)]
  exact List.filterMap_congr fun x hx => by simp [ha x hx]

lemma dropSeqIter_succ (a : List ℕ) (c : ℕ) :
    dropSeqIter a (c + 1) = dropSeq (dropSeqIter a c) := by
  unfold dropSeqIter dropSeq
  rw [List.filterMap_filterMap]
  apply List.filterMap_congr
  intro x _
  by_cases h : c + 1 ≤ x
  · simp only [h, if_true, Option.bind_some]
    have test : 2 ≤ x - c ↔ c + 2 ≤ x := by omega
    simp only [test, Nat.sub_add_eq]
  · have h' : ¬ (c + 2 ≤ x) := by omega
    simp [h, h']

lemma dropSeqIter_pairwise {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (c : ℕ) :
    (dropSeqIter a c).Pairwise (· ≥ ·) := by
  apply ha.filterMap
  intro x y hxy u hu v hv
  split at hu <;> simp_all only [Option.some.injEq, reduceCtorEq]
  split at hv <;> simp_all only [Option.some.injEq, reduceCtorEq]
  omega

lemma dropSeqIter_pos (a : List ℕ) (c : ℕ) : ∀ y ∈ dropSeqIter a c, 1 ≤ y := by
  intro y hy
  rw [dropSeqIter, List.mem_filterMap] at hy
  rcases hy with ⟨z, _, hzEq⟩
  by_cases hz : c + 1 ≤ z
  · simp only [hz, ↓reduceIte, Option.some.injEq] at hzEq; omega
  · simp [hz] at hzEq

lemma isValidSeq_dropSeqIter {a : List ℕ} (ha : IsValidSeq a) (c : ℕ)
    (hne : dropSeqIter a c ≠ []) : IsValidSeq (dropSeqIter a c) :=
  ⟨hne, dropSeqIter_pos a c, dropSeqIter_pairwise ha.2.2 c⟩

lemma dropSeqIter_length_le (a : List ℕ) (c : ℕ) : (dropSeqIter a c).length ≤ a.length :=
  List.length_filterMap_le _ _

private lemma dropSeqIter_eq_nil_of_le {a : List ℕ} {c : ℕ} (small : ∀ x ∈ a, x ≤ c) :
    dropSeqIter a c = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro x hx
  simp [show ¬ (c + 1 ≤ x) by have := small x hx; omega]

lemma dropSeqIter_tail_comm {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (c : ℕ) :
    (dropSeqIter a c).tail = dropSeqIter a.tail c := by
  cases a with
  | nil => simp [dropSeqIter]
  | cons x xs =>
    rcases List.pairwise_cons.mp ha with ⟨hx, _⟩
    simp only [List.tail_cons, dropSeqIter, List.filterMap_cons]
    by_cases hxc : c + 1 ≤ x
    · simp [hxc]
    · simp only [hxc, ↓reduceIte]
      have hempty := dropSeqIter_eq_nil_of_le (c := c)
        (fun z hz => (hx z hz).trans (by omega : x ≤ c))
      unfold dropSeqIter at hempty
      rw [hempty]; rfl

lemma dropSeqIter_drop_comm {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (x c : ℕ) :
    (dropSeqIter a c).drop x = dropSeqIter (a.drop x) c := by
  induction x with
  | zero => simp
  | succ x ih => rw [List.drop_add_one_eq_tail_drop, ih, dropSeqIter_tail_comm ha.drop, List.tail_drop]

private lemma dropSeqIter_getElem? {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (c i : ℕ) :
    (dropSeqIter a c)[i]? = a[i]?.bind (fun x => if c + 1 ≤ x then some (x - c) else none) := by
  rw [← List.head?_drop, ← List.head?_drop (l := a), dropSeqIter_drop_comm ha]
  have sorted := ha.drop (i := i)
  generalize a.drop i = t at sorted ⊢
  cases t with
  | nil => rfl
  | cons x xs =>
    by_cases hx : c + 1 ≤ x
    · simp only [dropSeqIter, List.filterMap_cons, hx, if_true, List.head?_cons, Option.bind_some]
    · have empty := dropSeqIter_eq_nil_of_le (c := c) (a := xs)
        (fun y hy => ((List.pairwise_cons.mp sorted).1 y hy).trans (by omega : x ≤ c))
      simpa only [dropSeqIter, List.filterMap_cons, hx, if_false, List.head?_cons, List.head?_nil, Option.bind_some] using
        congrArg List.head? empty

lemma dropSeqIter_getElem_eq {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (c i : ℕ)
    (hi : i < (dropSeqIter a c).length) :
    (dropSeqIter a c)[i] = a[i]'(lt_of_lt_of_le hi (dropSeqIter_length_le a c)) - c ∧
      c + 1 ≤ a[i]'(lt_of_lt_of_le hi (dropSeqIter_length_le a c)) := by
  have eq := dropSeqIter_getElem? ha c i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hi.trans_le (dropSeqIter_length_le a c)),
    Option.bind_some] at eq
  split at eq
  · exact ⟨Option.some.inj eq, by assumption⟩
  · contradiction

lemma dropSeqIter_getElem_of_ge {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (c i : ℕ)
    (hi : i < a.length) (hge : c + 1 ≤ a[i]) : i < (dropSeqIter a c).length := by
  have eq := dropSeqIter_getElem? ha c i
  rw [List.getElem?_eq_getElem hi, Option.bind_some, if_pos hge] at eq
  exact (List.getElem?_eq_some_iff.mp eq).choose

lemma dropSeq_pairwise {a : List ℕ} (h : a.Pairwise (· ≥ ·)) :
    (dropSeq a).Pairwise (· ≥ ·) :=
  dropSeqIter_pairwise h 1

lemma dropSeq_pos (a : List ℕ) : ∀ y ∈ dropSeq a, 1 ≤ y :=
  dropSeqIter_pos a 1

lemma isValidSeq_dropSeq {a : List ℕ} (ha : IsValidSeq a) (hne : dropSeq a ≠ []) :
    IsValidSeq (dropSeq a) :=
  isValidSeq_dropSeqIter ha 1 hne

lemma dropSeq_length_le (a : List ℕ) : (dropSeq a).length ≤ a.length :=
  dropSeqIter_length_le a 1

lemma dropSeq_getElem_eq {a : List ℕ} (ha : a.Pairwise (· ≥ ·))
    (i : ℕ) (hi : i < (dropSeq a).length) :
    (dropSeq a)[i] = a[i]'(lt_of_lt_of_le hi (dropSeq_length_le a)) - 1 ∧
      2 ≤ a[i]'(lt_of_lt_of_le hi (dropSeq_length_le a)) :=
  dropSeqIter_getElem_eq ha 1 i hi

lemma dropSeq_getElem_of_ge_two {a : List ℕ} (ha : a.Pairwise (· ≥ ·))
    (i : ℕ) (hi : i < a.length) (h2 : 2 ≤ a[i]) :
    i < (dropSeq a).length :=
  dropSeqIter_getElem_of_ge ha 1 i hi h2

/-- Antidiagonal maximum `ellPair a b k` for a pair of lists `(a, b)`. -/
def ellPair (a b : List ℕ) (k : ℕ) : ℕ :=
  ell a.length b.length (fun i => a[i]) (fun j => b[j]) k

/-- The first antidiagonal contains only the two list heads. -/
lemma ellPair_two {a b : List ℕ} (ha : 0 < a.length) (hb : 0 < b.length) :
    ellPair a b 2 = a[0] + b[0] - 1 := by
  obtain ⟨i, j, hij, heq⟩ := ell_achieved ha hb (n := fun i => a[i]) (m := fun j => b[j]) le_rfl (by omega)
  have hi : i = ⟨0, ha⟩ := Fin.ext (show i.val = 0 by omega)
  have hj : j = ⟨0, hb⟩ := Fin.ext (show j.val = 0 by omega)
  rw [hi, hj] at heq
  exact heq

lemma ellPair_swap (a b : List ℕ) (r : ℕ) : ellPair b a r = ellPair a b r := by
  unfold ellPair ell
  apply le_antisymm
  · refine Finset.sup_le (fun ⟨j, i⟩ hij => ?_)
    have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin a.length × Fin b.length => p.1.val + 1 + (p.2.val + 1) = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hij).2; dsimp only at this ⊢; omega⟩
    have hle := Finset.le_sup (f := fun p : Fin a.length × Fin b.length => a[p.1] + b[p.2] - 1) hmem
    dsimp only at hle ⊢; omega
  · refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
    have hmem : (j, i) ∈ Finset.univ.filter (fun p : Fin b.length × Fin a.length => p.1.val + 1 + (p.2.val + 1) = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hij).2; dsimp only at this ⊢; omega⟩
    have hle := Finset.le_sup (f := fun p : Fin b.length × Fin a.length => b[p.1] + a[p.2] - 1) hmem
    dsimp only at hle ⊢; omega

lemma ellPair_eq_zero_of_gt {a b : List ℕ} {k : ℕ} (hk : a.length + b.length < k) :
    ellPair a b k = 0 := by
  unfold ellPair ell
  have hempty : ((Finset.univ : Finset (Fin a.length × Fin b.length)).filter
      (fun p => (p.1.val + 1) + (p.2.val + 1) = k)) = ∅ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := i.isLt; have := j.isLt; omega
  rw [hempty, Finset.sup_empty]; rfl

lemma ellPair_eq_zero_of_lt {a b : List ℕ} {k : ℕ} (hk : k < 2) :
    ellPair a b k = 0 := by
  unfold ellPair ell
  have hempty : ((Finset.univ : Finset (Fin a.length × Fin b.length)).filter
      (fun p => (p.1.val + 1) + (p.2.val + 1) = k)) = ∅ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.sup_empty]; rfl

/-- A finite family `F` is valid if every `(a, b) ∈ F` consists of valid sequences. -/
def IsValidFam (F : Finset (List ℕ × List ℕ)) : Prop :=
  ∀ p ∈ F, IsValidSeq p.1 ∧ IsValidSeq p.2

/-- Family-level antidiagonal maximum `ℓ_k(F) = max_{(a, b) ∈ F} ℓ_k(a, b)`. -/
def ellFam (F : Finset (List ℕ × List ℕ)) (k : ℕ) : ℕ :=
  F.sup (fun p => ellPair p.1 p.2 k)

/-- Family length `L_len(F) = max_{(a, b) ∈ F} (|a| + |b| - 1)`. -/
def lenFam (F : Finset (List ℕ × List ℕ)) : ℕ :=
  F.sup (fun p => p.1.length + p.2.length - 1)

/-- Family target edge sum `L(F) = ∑_{k = 2}^{L_len(F) + 1} ℓ_k(F)`. -/
def targetLFam (F : Finset (List ℕ × List ℕ)) : ℕ :=
  ∑ k ∈ Finset.Icc 2 (lenFam F + 1), ellFam F k

/-- Young-diagram layer width `W_h(F) = |{k ∈ [2, L_len(F) + 1] : h ≤ ℓ_k(F)}|`. -/
def layerW (F : Finset (List ℕ × List ℕ)) (h : ℕ) : ℕ :=
  ((Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k)).card

/-- Simultaneous arrowing of a finite family `F`: `G → (starForestL a, starForestL b)` for all `(a, b) ∈ F`. -/
def ArrowsFam {N : ℕ} (G : SimpleGraph (Fin N)) (F : Finset (List ℕ × List ℕ)) : Prop :=
  ∀ p ∈ F, Arrows G (starForestL p.1) (starForestL p.2)

/-! ### Basic Monotonicity & Layer-Cake Properties of `ellFam`, `lenFam`, `targetLFam` -/

lemma ellFam_eq_zero_of_gt {F : Finset (List ℕ × List ℕ)} {k : ℕ}
    (hk : lenFam F + 1 < k) : ellFam F k = 0 := by
  unfold ellFam
  apply Nat.le_zero.mp
  refine Finset.sup_le (fun p hp => ?_)
  have hlen : p.1.length + p.2.length - 1 ≤ lenFam F :=
    Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
  rw [ellPair_eq_zero_of_gt (by omega)]

lemma ellFam_antitone {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    ellFam F k₂ ≤ ellFam F k₁ := by
  unfold ellFam
  refine Finset.sup_le (fun p hp => ?_)
  rcases hF p hp with ⟨h1, h2⟩
  by_cases hgt : p.1.length + p.2.length < k₂
  · rw [ellPair_eq_zero_of_gt hgt]; exact Nat.zero_le _
  · push Not at hgt
    have hle := ell_antitone (isValidSeq_length_pos h1) (isValidSeq_length_pos h2)
      (isValidSeq_antitone h1) (isValidSeq_antitone h2) hk₁ hk₁₂ hgt
    exact le_trans hle (Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k₁) hp)

lemma ellFam_pos_of_mem_Icc {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    (hne : F.Nonempty) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ lenFam F + 1) :
    1 ≤ ellFam F k := by
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1)
  rcases hF p hp with ⟨h1, h2⟩
  have hs := isValidSeq_length_pos h1
  have ht := isValidSeq_length_pos h2
  have hk2' : k ≤ p.1.length + p.2.length := by
    have : lenFam F = p.1.length + p.2.length - 1 := hpmax
    omega
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := fun i => p.1[i]) (m := fun j => p.2[j]) hk1 hk2'
  have hi1 := isValidSeq_pos h1 i
  have hj1 := isValidSeq_pos h2 j
  have hle : ellPair p.1 p.2 k ≤ ellFam F k :=
    Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) hp
  change ell p.1.length p.2.length (fun i => p.1[i]) (fun j => p.2[j]) k ≤ ellFam F k at hle
  omega

lemma targetLFam_eq_sum_of_ge {F : Finset (List ℕ × List ℕ)} {M : ℕ} (hM : lenFam F + 1 ≤ M) :
    targetLFam F = ∑ k ∈ Finset.Icc 2 M, ellFam F k := by
  unfold targetLFam
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) (fun k hk hnot => ?_)
  rw [Finset.mem_Icc] at hk hnot
  exact ellFam_eq_zero_of_gt (by omega)

/-- **Exact Layer-Cake Identity**: `targetLFam F = ∑_{h = 1}^{ℓ₂(F)} layerW F h`. -/
theorem targetLFam_eq_sum_layerW {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) :
    targetLFam F = ∑ h ∈ Finset.Icc 1 (ellFam F 2), layerW F h := by
  unfold targetLFam layerW
  have hbound : ∀ k ∈ Finset.Icc 2 (lenFam F + 1), ellFam F k ≤ ellFam F 2 := fun k hk =>
    ellFam_antitone hF (by omega) (Finset.mem_Icc.mp hk).1
  have hrewrite : ∀ k ∈ Finset.Icc 2 (lenFam F + 1),
      ellFam F k = ∑ h ∈ Finset.Icc 1 (ellFam F 2), if h ≤ ellFam F k then 1 else 0 := by
    intro k hk
    rw [Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.Icc 1 (ellFam F 2)).filter (fun h => h ≤ ellFam F k) =
        Finset.Icc 1 (ellFam F k) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hbound k hk; omega
    rw [hflt, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_boole, Nat.cast_id]

lemma targetLFam_empty : targetLFam ∅ = 0 := by
  unfold targetLFam lenFam
  simp

lemma targetLFam_pos_of_nonempty {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    (hne : F.Nonempty) : 1 ≤ targetLFam F := by
  obtain ⟨p, hp⟩ := hne
  rcases hF p hp with ⟨h1, h2⟩
  have hlen : 1 ≤ lenFam F := by
    have h1l := isValidSeq_length_pos h1; have h2l := isValidSeq_length_pos h2
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle; omega
  have h2mem : 2 ∈ Finset.Icc 2 (lenFam F + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2pos : 1 ≤ ellFam F 2 := ellFam_pos_of_mem_Icc hF ⟨p, hp⟩ le_rfl (by omega)
  have hle : ellFam F 2 ≤ targetLFam F :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h2mem
  omega

lemma targetLFam_singleton {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) :
    targetLFam {(a, b)} = targetL a.length b.length (fun i => a[i]) (fun j => b[j]) 0 := by
  unfold targetLFam lenFam ellFam ellPair targetL
  have hs := isValidSeq_length_pos ha; have ht := isValidSeq_length_pos hb
  simp only [Finset.sup_singleton, zero_add]
  have heq : a.length + b.length - 1 + 1 = a.length + b.length := by omega
  rw [heq]

/-! ### Step 1: High-Degree Vertex Deletion (`Δ(G) ≥ ℓ₂(F)`) -/

/-- The 1-step vertex-deletion derived family `F' = {(a.tail, b), (a, b.tail) : (a, b) ∈ F}`
(retaining only valid nonempty pairs). -/
def step1Fam (F : Finset (List ℕ × List ℕ)) : Finset (List ℕ × List ℕ) :=
  (F.filter (fun p => 2 ≤ p.1.length)).image (fun p => (p.1.tail, p.2)) ∪
  (F.filter (fun p => 2 ≤ p.2.length)).image (fun p => (p.1, p.2.tail))

lemma isValidFam_step1Fam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) :
    IsValidFam (step1Fam F) := by
  intro q hq
  rw [step1Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
    exact ⟨isValidSeq_tail (hF p hpF).1 hp2, (hF p hpF).2⟩
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
    exact ⟨(hF p hpF).1, isValidSeq_tail (hF p hpF).2 hp2⟩

lemma ellPair_tail_left {a b : List ℕ} (_ha : IsValidSeq a) (_hb : IsValidSeq b)
    (h2 : 2 ≤ a.length) (k : ℕ) :
    ellPair a.tail b k ≤ ellPair a b (k + 1) := by
  unfold ellPair ell
  refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
  have hsum : (i.val + 1) + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
  have hi_lt : i.val + 1 < a.length := by
    have hlen : a.tail.length = a.length - 1 := List.length_tail
    have := i.isLt; omega
  let i' : Fin a.length := ⟨i.val + 1, hi_lt⟩
  have hval : a.tail[i] = a[i'] := by
    cases a with
    | nil => simp at h2
    | cons x xs => rfl
  change a.tail[i] + b[j] - 1 ≤ _
  rw [hval]
  exact le_ell_of_add (n := fun r => a[r]) (m := fun r => b[r]) i' j (by simp [i']; omega)

lemma ellPair_tail_right {a b : List ℕ} (_ha : IsValidSeq a) (_hb : IsValidSeq b)
    (h2 : 2 ≤ b.length) (k : ℕ) :
    ellPair a b.tail k ≤ ellPair a b (k + 1) := by
  rw [ellPair_swap b.tail a, ellPair_swap b a]
  exact ellPair_tail_left _hb _ha h2 k

/-- Exact shift identity: `ellFam (step1Fam F) k = ellFam F (k + 1)` for all `k ≥ 2`. -/
theorem ellFam_step1Fam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {k : ℕ} (hk : 2 ≤ k) :
    ellFam (step1Fam F) k = ellFam F (k + 1) := by
  apply le_antisymm
  · unfold ellFam
    refine Finset.sup_le (fun q hq => ?_)
    rw [step1Fam, Finset.mem_union] at hq
    rcases hq with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
      exact le_trans (ellPair_tail_left (hF p hpF).1 (hF p hpF).2 hp2 k)
        (Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 (k + 1)) hpF)
    · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
      exact le_trans (ellPair_tail_right (hF p hpF).1 (hF p hpF).2 hp2 k)
        (Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 (k + 1)) hpF)
  · unfold ellFam
    refine Finset.sup_le (fun p hp => ?_)
    rcases hF p hp with ⟨h1, h2⟩
    by_cases hgt : p.1.length + p.2.length < k + 1
    · rw [ellPair_eq_zero_of_gt hgt]; exact Nat.zero_le _
    · push Not at hgt
      obtain ⟨i, j, hij, heq⟩ := ell_achieved (isValidSeq_length_pos h1) (isValidSeq_length_pos h2)
        (n := fun r => p.1[r]) (m := fun r => p.2[r]) (by omega) hgt
      change ell p.1.length p.2.length (fun r => p.1[r]) (fun r => p.2[r]) (k + 1) ≤ _
      rw [heq]
      -- Since (i + 1) + (j + 1) = k + 1 ≥ 3, either i ≥ 1 or j ≥ 1!
      by_cases hi1 : 1 ≤ i.val
      · have hp2 : 2 ≤ p.1.length := by have := i.isLt; omega
        have hmem : (p.1.tail, p.2) ∈ step1Fam F := by
          rw [step1Fam, Finset.mem_union]; left
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, rfl⟩
        let i' : Fin p.1.tail.length := ⟨i.val - 1, by rw [List.length_tail]; have := i.isLt; omega⟩
        have hval : p.1.tail[i'] = p.1[i] := by
          have h1' : p.1.tail[i'.val]'(i'.isLt) = p.1[i'.val + 1]'(by have hlen := List.length_tail (l := p.1); have := i'.isLt; omega) :=
            List.getElem_tail (l := p.1) (i := i'.val) (h := i'.isLt)
          have hidx : i'.val + 1 = i.val := by simp [i']; omega
          exact h1'.trans (by congr 1)
        have hsum_k : (i'.val + 1) + (j.val + 1) = k := by simp [i']; omega
        have hle := le_ell_of_add (n := fun r => p.1.tail[r]) (m := fun r => p.2[r]) i' j hsum_k
        rw [hval] at hle
        exact le_trans hle (Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 k) hmem)
      · have hj1 : 1 ≤ j.val := by omega
        have hp2 : 2 ≤ p.2.length := by have := j.isLt; omega
        have hmem : (p.1, p.2.tail) ∈ step1Fam F := by
          rw [step1Fam, Finset.mem_union]; right
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, rfl⟩
        let j' : Fin p.2.tail.length := ⟨j.val - 1, by rw [List.length_tail]; have := j.isLt; omega⟩
        have hval : p.2.tail[j'] = p.2[j] := by
          have h2' : p.2.tail[j'.val]'(j'.isLt) = p.2[j'.val + 1]'(by have hlen := List.length_tail (l := p.2); have := j'.isLt; omega) :=
            List.getElem_tail (l := p.2) (i := j'.val) (h := j'.isLt)
          have hidx : j'.val + 1 = j.val := by simp [j']; omega
          exact h2'.trans (by congr 1)
        have hsum_k : (i.val + 1) + (j'.val + 1) = k := by simp [j']; omega
        have hle := le_ell_of_add (n := fun r => p.1[r]) (m := fun r => p.2.tail[r]) i j' hsum_k
        rw [hval] at hle
        exact le_trans hle (Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 k) hmem)

lemma lenFam_step1Fam_le (F : Finset (List ℕ × List ℕ)) :
    lenFam (step1Fam F) ≤ lenFam F - 1 := by
  unfold lenFam
  refine Finset.sup_le (fun q hq => ?_)
  rw [step1Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hpF
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    change p.1.tail.length + p.2.length - 1 ≤ lenFam F - 1
    rw [List.length_tail]; omega
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hpF
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    change p.1.length + p.2.tail.length - 1 ≤ lenFam F - 1
    rw [List.length_tail]; omega

/-- **Step 1 Target Identity**: `ellFam F 2 + targetLFam (step1Fam F) = targetLFam F` for nonempty valid `F`. -/
theorem targetLFam_step1Fam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hne : F.Nonempty) :
    ellFam F 2 + targetLFam (step1Fam F) = targetLFam F := by
  have hlen_pos : 1 ≤ lenFam F := by
    obtain ⟨p, hp⟩ := hne
    have h1 := isValidSeq_length_pos (hF p hp).1; have h2 := isValidSeq_length_pos (hF p hp).2
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle; omega
  have h1 : lenFam (step1Fam F) + 1 ≤ lenFam F := by
    have := lenFam_step1Fam_le F; omega
  rw [targetLFam_eq_sum_of_ge h1]
  have hsum : ∑ k ∈ Finset.Icc 2 (lenFam F), ellFam (step1Fam F) k =
      ∑ k ∈ Finset.Icc 3 (lenFam F + 1), ellFam F k := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ellFam_step1Fam hF hk.1
  rw [hsum]
  unfold targetLFam
  have hsplit : Finset.Icc 2 (lenFam F + 1) = insert 2 (Finset.Icc 3 (lenFam F + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]

/-- Bridge between `starForestL a.tail` and `starForest (a.length - 1) (tailSeq (fun i => a[i]) 1)`. -/
def starForestL_tail_iso (a : List ℕ) (_h2 : 2 ≤ a.length) :
    starForestL a.tail ≃g starForest (a.length - 1) (tailSeq (fun i => a[i]) 1) where
  toFun := fun u =>
    have hu : u.1.val < a.length - 1 := by have hlen : a.tail.length = a.length - 1 := List.length_tail; have := u.1.isLt; omega
    ⟨⟨u.1.val, hu⟩,
     ⟨u.2.val, by
       have hlt := u.2.isLt
       have hval : a.tail[u.1] = tailSeq (fun i => a[i]) 1 ⟨u.1.val, hu⟩ := by
         simp only [tailSeq]
         exact List.getElem_tail (l := a) (i := u.1.val) (h := u.1.isLt)
       simpa [hval] using hlt⟩⟩
  invFun := fun u =>
    have hu : u.1.val < a.tail.length := by rw [List.length_tail]; exact u.1.isLt
    ⟨⟨u.1.val, hu⟩,
     ⟨u.2.val, by
       have hlt := u.2.isLt
       have hval : a.tail[u.1.val]'hu = tailSeq (fun i => a[i]) 1 u.1 := by
         simp only [tailSeq]
         exact List.getElem_tail (l := a) (i := u.1.val) (h := hu)
       simpa [hval] using hlt⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForestL, starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2'⟩
      refine ⟨?_, Fin.ext (congrArg (fun x : Fin (a.length - 1) => x.val) h1), h2'⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2'⟩
      refine ⟨?_, Fin.ext (congrArg (fun x : Fin a.tail.length => x.val) h1), h2'⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))

/-- **Step 1 Arrowing Preservation**: Deleting all edges incident to any vertex `v` preserves
simultaneous arrowing on `step1Fam F`. -/
theorem arrowsFam_deleteVertexEdges_step1 {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F) (v : Fin N) :
    ArrowsFam (deleteVertexEdges G v) (step1Fam F) := by
  intro q hq
  rw [step1Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
    have hArr := arrows_deleteVertexEdges_left hp2 (isValidSeq_antitone (hF p hpF).1) (hG p hpF) v
    intro R hRle
    rcases hArr R hRle with h1 | h2
    · left; obtain ⟨c⟩ := h1
      exact ⟨c.comp (starForestL_tail_iso p.1 hp2).toCopy⟩
    · right; exact h2
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
    have hArr := arrows_deleteVertexEdges_right hp2 (isValidSeq_antitone (hF p hpF).2) (hG p hpF) v
    intro R hRle
    rcases hArr R hRle with h1 | h2
    · left; exact h1
    · right; obtain ⟨c⟩ := h2
      exact ⟨c.comp (starForestL_tail_iso p.2 hp2).toCopy⟩

/-! ### Step 2: Simultaneous Matching-Drop (`ν(G) ≥ L_len(F)`) -/

/-- The matching-drop derived family `F↓ = {(a↓, b), (a, b↓) : (a, b) ∈ F}` (retaining nonempty pairs). -/
def step2Fam (F : Finset (List ℕ × List ℕ)) : Finset (List ℕ × List ℕ) :=
  (F.filter (fun p => dropSeq p.1 ≠ [])).image (fun p => (dropSeq p.1, p.2)) ∪
  (F.filter (fun p => dropSeq p.2 ≠ [])).image (fun p => (p.1, dropSeq p.2))

lemma isValidFam_step2Fam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) :
    IsValidFam (step2Fam F) := by
  intro q hq
  rw [step2Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hpne⟩
    exact ⟨isValidSeq_dropSeq (hF p hpF).1 hpne, (hF p hpF).2⟩
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, hpne⟩
    exact ⟨(hF p hpF).1, isValidSeq_dropSeq (hF p hpF).2 hpne⟩

lemma lenFam_step2Fam_le (F : Finset (List ℕ × List ℕ)) :
    lenFam (step2Fam F) ≤ lenFam F := by
  unfold lenFam
  refine Finset.sup_le (fun q hq => ?_)
  rw [step2Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, _⟩
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hpF
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    change (dropSeq p.1).length + p.2.length - 1 ≤ lenFam F
    have := dropSeq_length_le p.1; omega
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, _⟩
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hpF
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    change p.1.length + (dropSeq p.2).length - 1 ≤ lenFam F
    have := dropSeq_length_le p.2; omega

/-- **3-Line Simultaneous Matching-Drop Pointwise Bound**:
For every `k ≥ 2`, `ellFam F k ≤ ellFam (step2Fam F) k + 1`! -/
theorem ellFam_le_step2Fam_add_one {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {k : ℕ} (hk : 2 ≤ k) :
    ellFam F k ≤ ellFam (step2Fam F) k + 1 := by
  unfold ellFam
  refine Finset.sup_le (fun p hp => ?_)
  rcases hF p hp with ⟨h1, h2⟩
  by_cases hgt : p.1.length + p.2.length < k
  · rw [ellPair_eq_zero_of_gt hgt]; exact Nat.zero_le _
  · push Not at hgt
    obtain ⟨i, j, hij, heq⟩ := ell_achieved (isValidSeq_length_pos h1) (isValidSeq_length_pos h2)
      (n := fun r => p.1[r]) (m := fun r => p.2[r]) hk hgt
    change ell p.1.length p.2.length (fun r => p.1[r]) (fun r => p.2[r]) k ≤ _
    rw [heq]
    by_cases ha2 : 2 ≤ p.1[i]
    · have hi' : i.val < (dropSeq p.1).length := dropSeq_getElem_of_ge_two h1.2.2 i.val i.isLt ha2
      have hne : dropSeq p.1 ≠ [] := List.length_pos_iff.mp (by omega)
      have hmem : (dropSeq p.1, p.2) ∈ step2Fam F := by
        rw [step2Fam, Finset.mem_union]; left
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩, rfl⟩
      have hget := (dropSeq_getElem_eq h1.2.2 i.val hi').1
      have hle := le_ell_of_add (n := fun r => (dropSeq p.1)[r]) (m := fun r => p.2[r]) ⟨i.val, hi'⟩ j hij
      have hsup : ellPair (dropSeq p.1) p.2 k ≤ (step2Fam F).sup (fun r => ellPair r.1 r.2 k) :=
        Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 k) hmem
      change ell (dropSeq p.1).length p.2.length (fun r => (dropSeq p.1)[r]) (fun r => p.2[r]) k ≤ _ at hsup
      have hj1 := isValidSeq_pos h2 j
      have hget' : (dropSeq p.1)[(⟨i.val, hi'⟩ : Fin (dropSeq p.1).length)] = p.1[i] - 1 := hget
      rw [hget'] at hle; omega
    · by_cases hb2 : 2 ≤ p.2[j]
      · have hj' : j.val < (dropSeq p.2).length := dropSeq_getElem_of_ge_two h2.2.2 j.val j.isLt hb2
        have hne : dropSeq p.2 ≠ [] := List.length_pos_iff.mp (by omega)
        have hmem : (p.1, dropSeq p.2) ∈ step2Fam F := by
          rw [step2Fam, Finset.mem_union]; right
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩, rfl⟩
        have hget := (dropSeq_getElem_eq h2.2.2 j.val hj').1
        have hle := le_ell_of_add (n := fun r => p.1[r]) (m := fun r => (dropSeq p.2)[r]) i ⟨j.val, hj'⟩ hij
        have hsup : ellPair p.1 (dropSeq p.2) k ≤ (step2Fam F).sup (fun r => ellPair r.1 r.2 k) :=
          Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 k) hmem
        change ell p.1.length (dropSeq p.2).length (fun r => p.1[r]) (fun r => (dropSeq p.2)[r]) k ≤ _ at hsup
        have hi1 := isValidSeq_pos h1 i
        have hget' : (dropSeq p.2)[(⟨j.val, hj'⟩ : Fin (dropSeq p.2).length)] = p.2[j] - 1 := hget
        rw [hget'] at hle; omega
      · -- Both `p.1[i] = 1` and `p.2[j] = 1`, so `p.1[i] + p.2[j] - 1 = 1 ≤ 0 + 1`!
        have hi1 := isValidSeq_pos h1 i; have hj1 := isValidSeq_pos h2 j
        omega

private lemma ellFam_step2Fam_le_sub_one {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (k : ℕ) :
    ellFam (step2Fam F) k ≤ ellFam F k - 1 := by
  unfold ellFam
  refine Finset.sup_le (fun q hq => ?_)
  rw [step2Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, _⟩
    have h1 := (hF p hpF).1
    have hle : ellPair (dropSeq p.1) p.2 k ≤ ellPair p.1 p.2 k - 1 := by
      unfold ellPair ell
      refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
      obtain ⟨hget, hpos⟩ := dropSeq_getElem_eq h1.2.2 i.val i.isLt
      have hsum := (Finset.mem_filter.mp hij).2
      have hi_lt : i.val < p.1.length := lt_of_lt_of_le i.isLt (dropSeq_length_le p.1)
      have hle' := le_ell_of_add (n := fun r => p.1[r]) (m := fun r => p.2[r]) ⟨i.val, hi_lt⟩ j hsum
      have hget' : (dropSeq p.1)[i] = p.1[(⟨i.val, hi_lt⟩ : Fin p.1.length)] - 1 := hget
      change (dropSeq p.1)[i] + p.2[j] - 1 ≤ ell p.1.length p.2.length (fun r => p.1[r]) (fun r => p.2[r]) k - 1
      calc _ = (p.1[(⟨i.val, hi_lt⟩ : Fin p.1.length)] + p.2[j] - 1) - 1 := by
              rw [hget']
              have positive : 2 ≤ p.1[(⟨i.val, hi_lt⟩ : Fin p.1.length)] := hpos
              omega
        _ ≤ _ := Nat.sub_le_sub_right hle' 1
    exact hle.trans (Nat.sub_le_sub_right (Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 k) hpF) 1)
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, _⟩
    have h2 := (hF p hpF).2
    have hle : ellPair p.1 (dropSeq p.2) k ≤ ellPair p.1 p.2 k - 1 := by
      unfold ellPair ell
      refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
      obtain ⟨hget, hpos⟩ := dropSeq_getElem_eq h2.2.2 j.val j.isLt
      have hsum := (Finset.mem_filter.mp hij).2
      have hj_lt : j.val < p.2.length := lt_of_lt_of_le j.isLt (dropSeq_length_le p.2)
      have hle' := le_ell_of_add (n := fun r => p.1[r]) (m := fun r => p.2[r]) i ⟨j.val, hj_lt⟩ hsum
      have hget' : (dropSeq p.2)[j] = p.2[(⟨j.val, hj_lt⟩ : Fin p.2.length)] - 1 := hget
      change p.1[i] + (dropSeq p.2)[j] - 1 ≤ ell p.1.length p.2.length (fun r => p.1[r]) (fun r => p.2[r]) k - 1
      calc _ = (p.1[i] + p.2[(⟨j.val, hj_lt⟩ : Fin p.2.length)] - 1) - 1 := by
              rw [hget']
              have positive : 2 ≤ p.2[(⟨j.val, hj_lt⟩ : Fin p.2.length)] := hpos
              omega
        _ ≤ _ := Nat.sub_le_sub_right hle' 1
    exact hle.trans (Nat.sub_le_sub_right (Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 k) hpF) 1)

/-- A matching deletion lowers each row by exactly one, down to zero. -/
theorem ellFam_step2Fam_eq_sub_one {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {k : ℕ} (hk : 2 ≤ k) : ellFam (step2Fam F) k = ellFam F k - 1 := by
  have upper := ellFam_step2Fam_le_sub_one hF k
  have lower := ellFam_le_step2Fam_add_one hF hk
  omega

lemma ellFam_step2Fam_le {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (k : ℕ) :
    ellFam (step2Fam F) k ≤ ellFam F k :=
  (ellFam_step2Fam_le_sub_one hF k).trans (Nat.sub_le _ _)

lemma ellFam_step2Fam_two_lt {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    (h2 : 1 ≤ ellFam F 2) : ellFam (step2Fam F) 2 < ellFam F 2 := by
  rw [ellFam_step2Fam_eq_sub_one hF le_rfl]
  omega

/-- The total loss from a matching deletion is the number of occupied rows. -/
theorem targetLFam_step2Fam_exact {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) :
    targetLFam (step2Fam F) + lenFam F = targetLFam F := by
  by_cases hne : F.Nonempty
  · have len := lenFam_step2Fam_le F
    rw [targetLFam_eq_sum_of_ge (M := lenFam F + 1) (by omega)]
    have card : ∑ _i ∈ Finset.Icc 2 (lenFam F + 1), (1 : ℕ) = lenFam F := by simp [Nat.card_Icc]
    refine (congrArg (_ + ·) card.symm).trans ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨lo, up⟩ := Finset.mem_Icc.mp hi
    rw [ellFam_step2Fam_eq_sub_one hF lo, Nat.sub_add_cancel (ellFam_pos_of_mem_Icc hF hne lo up)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne, step2Fam, lenFam, targetLFam_empty]

theorem targetLFam_step2Fam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hne : F.Nonempty) :
    targetLFam F ≤ lenFam F + targetLFam (step2Fam F) ∧ targetLFam (step2Fam F) < targetLFam F := by
  obtain ⟨p, hp⟩ := hne
  have len := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hp
  change p.1.length + p.2.length - 1 ≤ lenFam F at len
  have left := isValidSeq_length_pos (hF p hp).1
  have right := isValidSeq_length_pos (hF p hp).2
  have loss := targetLFam_step2Fam_exact hF
  omega

/-- Bridge between `starForestL (dropSeq a)` and the decremented prefix `starForest s' (fun i => a[i] - 1)`. -/
def starForestL_dropSeq_iso {a : List ℕ} (ha : IsValidSeq a) :
    starForestL (dropSeq a) ≃g
      starForest (dropSeq a).length (fun i : Fin (dropSeq a).length => a[i.val]'(lt_of_lt_of_le i.isLt (dropSeq_length_le a)) - 1) where
  toFun := fun u =>
    ⟨u.1, ⟨u.2.val, by
      have hlt := u.2.isLt
      have hget := (dropSeq_getElem_eq ha.2.2 u.1.val u.1.isLt).1
      simpa [hget] using hlt⟩⟩
  invFun := fun u =>
    ⟨u.1, ⟨u.2.val, by
      have hlt := u.2.isLt
      have hget := (dropSeq_getElem_eq ha.2.2 u.1.val u.1.isLt).1
      simpa [hget] using hlt⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForestL, starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := congrArg Sigma.fst h
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))

/-- Embedding of a prefix star forest `starForest s' (prefix)` into `starForestL a`. -/
def starForest_prefix_copy {a : List ℕ} {s' : ℕ} (hs' : s' ≤ a.length) :
    (starForest s' (fun i : Fin s' => a[i.val]'(lt_of_lt_of_le i.isLt hs'))).Copy (starForestL a) where
  toHom :=
    { toFun := fun u => ⟨⟨u.1.val, lt_of_lt_of_le u.1.isLt hs'⟩, u.2⟩
      map_rel' := by
        intro u v huv
        rw [starForest_adj] at huv
        change (starForest a.length (fun i : Fin a.length => a[i])).Adj _ _
        rw [starForest_adj]
        refine ⟨?_, Fin.ext (congrArg (fun x : Fin s' => x.val) huv.2.1), huv.2.2⟩
        intro h
        apply huv.1
        rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
        have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
        subst hij
        exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h)) }
  injective' := by
    intro u v h
    rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
    have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
    subst hij
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))

/-- **Step 2 Arrowing Preservation**: Deleting any matching `M ≤ G` preserves simultaneous arrowing
on `step2Fam F`. -/
theorem arrowsFam_deleteMatching_step2 {N : ℕ} {G M : SimpleGraph (Fin N)} [DecidableRel M.Adj]
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hMle : M ≤ G) (hMdeg : ∀ (v : Fin N), M.degree v ≤ 1) :
    ArrowsFam (G \ M) (step2Fam F) := by
  intro q hq
  rw [step2Fam, Finset.mem_union] at hq
  rcases hq with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, _⟩
    have h1 := (hF p hpF).1
    have hGpref : Arrows G (starForest (dropSeq p.1).length
        (fun i : Fin (dropSeq p.1).length => p.1[i.val]'(lt_of_lt_of_le i.isLt (dropSeq_length_le p.1))))
        (starForestL p.2) := fun R hR =>
      (hG p hpF R hR).imp (fun ⟨c⟩ => ⟨c.comp (starForest_prefix_copy (dropSeq_length_le p.1))⟩) id
    have hArr := arrows_deleteMatching_left hMle hMdeg
      (fun i => (dropSeq_getElem_eq h1.2.2 i.val i.isLt).2) hGpref
    intro R hRle
    rcases hArr R hRle with hred | hblue
    · left; obtain ⟨c⟩ := hred
      exact ⟨c.comp (starForestL_dropSeq_iso h1).toCopy⟩
    · right; exact hblue
  · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpF, _⟩
    have h2 := (hF p hpF).2
    have hGpref : Arrows G (starForest (dropSeq p.2).length
        (fun i : Fin (dropSeq p.2).length => p.2[i.val]'(lt_of_lt_of_le i.isLt (dropSeq_length_le p.2))))
        (starForestL p.1) := fun R hR =>
      (arrows_symm (hG p hpF) R hR).imp (fun ⟨c⟩ => ⟨c.comp (starForest_prefix_copy (dropSeq_length_le p.2))⟩) id
    have hArr := arrows_deleteMatching_left hMle hMdeg
      (fun i => (dropSeq_getElem_eq h2.2.2 i.val i.isLt).2) hGpref
    apply arrows_symm
    intro R hRle
    rcases hArr R hRle with hred | hblue
    · left; obtain ⟨c⟩ := hred
      exact ⟨c.comp (starForestL_dropSeq_iso h2).toCopy⟩
    · right; exact hblue

/-! ### Base Case: `ℓ₂(F) ≤ 2` (Matching Boundary) -/

/-- If `G → (a, b)` where `a` and `b` are valid sequences with `a[0] = 1` and `b[0] = 1`,
then `a.length + b.length - 1 ≤ G.edgeSet.ncard` (just `e(G) ≥ s + t - 1` by pigeonhole on coloring!). -/
lemma edges_ge_of_arrows_all_one {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hG : Arrows G (starForestL a) (starForestL b)) :
    a.length + b.length - 1 ≤ G.edgeSet.ncard := by
  classical
  -- Color G by putting a.length - 1 edges Red and the rest Blue? Even simpler:
  -- Take a maximum matching M? No: just color a.length - 1 arbitrary edges of G Red!
  -- Wait: if e(G) ≤ a.length + b.length - 2, split G.edgeFinset into R_E (≤ a.length - 1 edges) and B_E (≤ b.length - 1 edges)!
  by_contra hlt; push Not at hlt
  have hcard : G.edgeFinset.card ≤ a.length + b.length - 2 := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]; omega
  let k := min G.edgeFinset.card (a.length - 1)
  obtain ⟨ER, hER_sub, hER_card⟩ := Finset.exists_subset_card_eq (show k ≤ G.edgeFinset.card from min_le_left _ _)
  let R : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (ER : Set (Sym2 (Fin N)))
  have hRle : R ≤ G := by
    intro u v huv
    have hmem : s(u, v) ∈ ER := by simpa [R, fromEdgeSet_adj] using huv.1
    exact mem_edgeFinset.mp (hER_sub hmem)
  have hR_edges : R.edgeFinset.card ≤ a.length - 1 := by
    have hsub : R.edgeFinset ⊆ ER := fun e he => by
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at he; exact he.1
    exact le_trans (Finset.card_le_card hsub) (by rw [hER_card]; exact min_le_right _ _)
  have hB_edges : (G \ R).edgeFinset.card ≤ b.length - 1 := by
    have hsub : (G \ R).edgeFinset ⊆ G.edgeFinset \ ER := fun e he => by
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, sdiff_adj] at he
      refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1, fun hmem => he.2 ⟨hmem, G.ne_of_adj he.1⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hER_sub, hER_card] at h1
    have := isValidSeq_length_pos ha; have := isValidSeq_length_pos hb
    omega
  rcases hG R hRle with hred | hblue
  · have hM := le_matchingNum_of_isContained_starForest (isValidSeq_pos ha) hred
    obtain ⟨M, hMR, _, hMcard⟩ := hasMatchingOfSize_matchingNum R
    have hle : M.edgeSet.ncard ≤ R.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
      exact Set.ncard_le_ncard (edgeSet_mono hMR) (Set.toFinite _)
    have := isValidSeq_length_pos ha
    omega
  · have hM := le_matchingNum_of_isContained_starForest (isValidSeq_pos hb) hblue
    obtain ⟨M, hMB, _, hMcard⟩ := hasMatchingOfSize_matchingNum (G \ R)
    have hle : M.edgeSet.ncard ≤ (G \ R).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
      exact Set.ncard_le_ncard (edgeSet_mono hMB) (Set.toFinite _)
    have := isValidSeq_length_pos hb
    omega

/-- **Base Case `ℓ₂(F) ≤ 1`**: Every pair in `F` consists solely of `1`'s, so `targetLFam F = lenFam F ≤ e(G)`! -/
theorem base_ell2_le_one {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (h1 : ellFam F 2 ≤ 1) :
    targetLFam F ≤ G.edgeSet.ncard := by
  by_cases hempty : F = ∅
  · rw [hempty, targetLFam_empty]; exact Nat.zero_le _
  have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1)
  have hlen : lenFam F = p.1.length + p.2.length - 1 := hpmax
  have hp1 := (hF p hp).1; have hp2 := (hF p hp).2
  have h01 := isValidSeq_length_pos hp1; have h02 := isValidSeq_length_pos hp2
  have hell_p : p.1[0] + p.2[0] - 1 ≤ 1 := by
    have hle1 : p.1[0] + p.2[0] - 1 ≤ ellPair p.1 p.2 2 :=
      le_ell_of_add (n := fun i => p.1[i]) (m := fun j => p.2[j]) ⟨0, h01⟩ ⟨0, h02⟩ rfl
    have hle2 : ellPair p.1 p.2 2 ≤ ellFam F 2 :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 2) hp
    omega
  have h1a : 1 ≤ p.1[0]'h01 := isValidSeq_pos hp1 ⟨0, h01⟩
  have h1b : 1 ≤ p.2[0]'h02 := isValidSeq_pos hp2 ⟨0, h02⟩
  have ha1 : p.1[0]'h01 = 1 := by omega
  have hb1 : p.2[0]'h02 = 1 := by omega
  have hedges := edges_ge_of_arrows_all_one hp1 hp2 (hG p hp)
  have htarget : targetLFam F ≤ lenFam F := by
    unfold targetLFam
    calc ∑ k ∈ Finset.Icc 2 (lenFam F + 1), ellFam F k
        ≤ ∑ _k ∈ Finset.Icc 2 (lenFam F + 1), 1 :=
          Finset.sum_le_sum (fun k hk => le_trans (ellFam_antitone hF le_rfl (Finset.mem_Icc.mp hk).1) h1)
      _ = (Finset.Icc 2 (lenFam F + 1)).card := by simp
      _ = lenFam F := by rw [Nat.card_Icc]; omega
  omega

/-- If `G → (starForestL a, starForestL b)` with `a[0] = α + 1` and `b[0] = β + 1`,
then `G` admits NO `(α, β)`-coloring. -/
lemma not_hasABColoring_of_arrows_heads {N α β : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (ha0 : α + 1 ≤ a[0]'(isValidSeq_length_pos ha))
    (hb0 : β + 1 ≤ b[0]'(isValidSeq_length_pos hb)) :
    ¬ HasABColoring G α β :=
  fun color => not_arrows_of_hasABColoring (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)
    (n := fun i => a[i]) (m := fun j => b[j]) color ha0 hb0 hArr

/-- If `G → (starForestL a, starForestL b)` and `Δ(G) ≤ D`, then `a[0] ≤ D` and `b[0] ≤ D`. -/
lemma head_le_of_arrows_deg_le {N D : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    a[0]'(isValidSeq_length_pos ha) ≤ D ∧ b[0]'(isValidSeq_length_pos hb) ≤ D := by
  have hs := isValidSeq_length_pos ha
  have ht := isValidSeq_length_pos hb
  rename_i decG
  have color : HasABColoring G D 0 := by
    refine ⟨G, le_rfl, ?_, by simp⟩
    intro dec
    cases Subsingleton.elim dec decG
    exact hdeg
  constructor
  · by_contra! large
    exact not_hasABColoring_of_arrows_heads ha hb hArr large (isValidSeq_pos hb ⟨0, ht⟩) color
  · by_contra! large
    exact not_hasABColoring_of_arrows_heads ha hb hArr (isValidSeq_pos ha ⟨0, hs⟩) large
      ((hasABColoring_comm G D 0).mp color)

/-- With maximum degree one, both heads in every arrowed pair have size at most one. -/
theorem base_ell2_eq_two_deg_le_one {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (h2 : ellFam F 2 = 2) (hdeg : ∀ v : Fin N, G.degree v ≤ 1) :
    False := by
  have bound : ellFam F 2 ≤ 1 := by
    apply Finset.sup_le
    intro p hp
    obtain ⟨ha, hb⟩ := hF p hp
    obtain ⟨left, right⟩ := head_le_of_arrows_deg_le ha hb hdeg (hG p hp)
    rw [ellPair_two (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)]
    omega
  omega

/-! ### Derived `(d, k)`-Families (`dkFam`), Exact Closure, and Base Case `D = 2` -/

lemma isValidSeq_drop {a : List ℕ} (ha : IsValidSeq a) (x : ℕ) (hx : x < a.length) :
    IsValidSeq (a.drop x) := by
  refine ⟨?_, ?_, ha.2.2.drop⟩
  · intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
  · intro y hy; exact ha.2.1 y (List.mem_of_mem_drop hy)

/-- Generalized shift-set family:
`shiftFam n m d S k = {(dropSeqIter (n.drop x) c, dropSeqIter (m.drop (d - x)) (k - c)) | x ∈ S, c ≤ k}`
retaining only nonempty pairs. -/
def shiftFam (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (k : ℕ) : Finset (List ℕ × List ℕ) :=
  ((S ×ˢ Finset.range (k + 1)).image
    (fun xc => (dropSeqIter (n.drop xc.1) xc.2, dropSeqIter (m.drop (d - xc.1)) (k - xc.2)))).filter
    (fun p => p.1 ≠ [] ∧ p.2 ≠ [])

lemma mem_shiftFam_iff {n m : List ℕ} {d : ℕ} {S : Finset ℕ} {k : ℕ} {p : List ℕ × List ℕ} :
    p ∈ shiftFam n m d S k ↔
      (p.1 ≠ [] ∧ p.2 ≠ []) ∧
      ∃ x ∈ S, ∃ c ≤ k,
        p.1 = dropSeqIter (n.drop x) c ∧ p.2 = dropSeqIter (m.drop (d - x)) (k - c) := by
  unfold shiftFam
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨⟨x, c, ⟨hx, hc⟩, hp⟩, hne⟩
    exact ⟨hne, x, hx, c, by omega, (congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨hne, x, hx, c, hc, h1, h2⟩
    exact ⟨⟨x, c, ⟨hx, by omega⟩, Prod.ext h1.symm h2.symm⟩, hne⟩

lemma isValidFam_shiftFam {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (d : ℕ) (S : Finset ℕ) (k : ℕ) : IsValidFam (shiftFam n m d S k) := by
  intro p hp
  rcases mem_shiftFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x, _, c, _, h1, h2⟩
  rw [h1] at hne1 ⊢
  rw [h2] at hne2 ⊢
  exact ⟨⟨hne1, dropSeqIter_pos _ _, dropSeqIter_pairwise hn.2.2.drop c⟩,
         ⟨hne2, dropSeqIter_pos _ _, dropSeqIter_pairwise hm.2.2.drop (k - c)⟩⟩

lemma shiftFam_swap {n m : List ℕ} {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    shiftFam m n d (S.image (fun x => d - x)) k = (shiftFam n m d S k).image Prod.swap := by
  ext p
  rw [mem_shiftFam_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨hne1, hne2⟩, y, hy, c, hc, h1, h2⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxd := hS x hx
    refine ⟨(p.2, p.1), mem_shiftFam_iff.mpr ⟨⟨hne2, hne1⟩, x, hx, k - c, by omega, ?_, ?_⟩, rfl⟩
    · rw [h2, show d - (d - x) = x by omega]
    · rw [h1, show k - (k - c) = c by omega]
  · rintro ⟨q, hq, rfl⟩
    rcases mem_shiftFam_iff.mp hq with ⟨⟨hne1, hne2⟩, x, hx, c, hc, h1, h2⟩
    have hxd := hS x hx
    refine ⟨⟨hne2, hne1⟩, d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, k - c, by omega, h2, ?_⟩
    rw [show d - (d - x) = x by omega, show k - (k - c) = c by omega]; exact h1

lemma arrowsFam_image_swap {N : ℕ} {G : SimpleGraph (Fin N)} {F : Finset (List ℕ × List ℕ)}
    (hG : ArrowsFam G F) : ArrowsFam G (F.image Prod.swap) := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
  exact arrows_symm (hG q hq)

lemma ellFam_image_swap (F : Finset (List ℕ × List ℕ)) (r : ℕ) :
    ellFam (F.image Prod.swap) r = ellFam F r := by
  unfold ellFam; rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun p _ => ellPair_swap p.1 p.2 r)

lemma lenFam_image_swap (F : Finset (List ℕ × List ℕ)) :
    lenFam (F.image Prod.swap) = lenFam F := by
  unfold lenFam; rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun p _ => by dsimp [Function.comp]; omega)

lemma layerW_image_swap (F : Finset (List ℕ × List ℕ)) (h : ℕ) :
    layerW (F.image Prod.swap) h = layerW F h := by
  unfold layerW; rw [lenFam_image_swap]
  congr 1; ext k; simp only [Finset.mem_filter, ellFam_image_swap]

lemma targetLFam_image_swap (F : Finset (List ℕ × List ℕ)) :
    targetLFam (F.image Prod.swap) = targetLFam F := by
  unfold targetLFam; rw [lenFam_image_swap]
  exact Finset.sum_congr rfl (fun k _ => ellFam_image_swap F k)

/-- The shift family with every split of the vertex-deletion budget available. -/
def dkFam (n m : List ℕ) (d k : ℕ) : Finset (List ℕ × List ℕ) :=
  shiftFam n m d (Finset.range (d + 1)) k

lemma mem_dkFam_iff {n m : List ℕ} {d k : ℕ} {p : List ℕ × List ℕ} :
    p ∈ dkFam n m d k ↔
      (p.1 ≠ [] ∧ p.2 ≠ []) ∧
      ∃ x c, x ≤ d ∧ c ≤ k ∧
        p.1 = dropSeqIter (n.drop x) c ∧ p.2 = dropSeqIter (m.drop (d - x)) (k - c) := by
  rw [dkFam, mem_shiftFam_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff, exists_and_left]

lemma isValidFam_dkFam {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) (d k : ℕ) :
    IsValidFam (dkFam n m d k) :=
  isValidFam_shiftFam hn hm d _ k

lemma dkFam_zero_zero {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) :
    dkFam n m 0 0 = {(n, m)} := by
  ext p
  rw [mem_dkFam_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, x, c, hx, hc, h1, h2⟩
    have hx0 : x = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hx0; subst hc0
    simp only [Nat.sub_zero, List.drop_zero, dropSeqIter_zero hn.2.1, dropSeqIter_zero hm.2.1] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨⟨hn.1, hm.1⟩, 0, 0, le_rfl, le_rfl,
      by simp [dropSeqIter_zero hn.2.1], by simp [dropSeqIter_zero hm.2.1]⟩

/-- Exact Step 1 closure for `shiftFam`: `S ↦ S ∪ S.image (· + 1)`. -/
theorem step1Fam_shiftFam {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    step1Fam (shiftFam n m d S k) = shiftFam n m (d + 1) (S ∪ S.image (· + 1)) k := by
  ext q
  rw [step1Fam, Finset.mem_union, mem_shiftFam_iff]
  constructor
  · intro hq
    rcases hq with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨_, hne2⟩, x, hx, c, hc, h1, h2⟩
      have hne1' : p.1.tail ≠ [] := List.length_pos_iff.mp (by rw [List.length_tail]; omega)
      refine ⟨⟨hne1', hne2⟩, x + 1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩),
        c, hc, ?_, ?_⟩
      · rw [h1, dropSeqIter_tail_comm hn.2.2.drop, ← List.drop_one, List.drop_drop, Nat.add_comm]
      · rw [show d + 1 - (x + 1) = d - x by omega]; exact h2
    · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨hne1, _⟩, x, hx, c, hc, h1, h2⟩
      have hxd := hS x hx
      have hne2' : p.2.tail ≠ [] := List.length_pos_iff.mp (by rw [List.length_tail]; omega)
      refine ⟨⟨hne1, hne2'⟩, x, Finset.mem_union_left _ hx, c, hc, h1, ?_⟩
      rw [h2, dropSeqIter_tail_comm hm.2.2.drop, ← List.drop_one, List.drop_drop,
          show (d - x) + 1 = d + 1 - x by omega]
  · rintro ⟨⟨hne1, hne2⟩, x, hxU, c, hc, h1, h2⟩
    rcases Finset.mem_union.mp hxU with hxS | hxImg
    · right
      have hxd := hS x hxS
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x) c, dropSeqIter (m.drop (d - x)) (k - c))
      have htail : p.2.tail = q.2 := by
        rw [h2]; dsimp [p]
        rw [dropSeqIter_tail_comm hm.2.2.drop, ← List.drop_one, List.drop_drop,
            show (d - x) + 1 = d + 1 - x by omega]
      have hp2 : 2 ≤ p.2.length := by
        have hlen := List.length_tail (l := p.2)
        have hpos : 1 ≤ p.2.tail.length := List.length_pos_iff.mpr (htail ▸ hne2)
        omega
      have hp1eq : p.1 = q.1 := h1.symm
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨hp1eq.symm ▸ hne1, List.length_pos_iff.mp (by omega)⟩,
          x, hxS, c, hc, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hp2⟩, Prod.ext hp1eq htail⟩
    · left
      rcases Finset.mem_image.mp hxImg with ⟨x₀, hx₀, rfl⟩
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x₀) c, dropSeqIter (m.drop (d - x₀)) (k - c))
      have htail : p.1.tail = q.1 := by
        rw [h1]; dsimp [p]
        rw [dropSeqIter_tail_comm hn.2.2.drop, ← List.drop_one, List.drop_drop, Nat.add_comm]
      have hp2 : 2 ≤ p.1.length := by
        have hlen := List.length_tail (l := p.1)
        have hpos : 1 ≤ p.1.tail.length := List.length_pos_iff.mpr (htail ▸ hne1)
        omega
      have hp2eq : p.2 = q.2 := by rw [h2]; dsimp [p]; congr 2; omega
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨List.length_pos_iff.mp (by omega), hp2eq ▸ hne2⟩,
          x₀, hx₀, c, hc, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hp2⟩, Prod.ext htail hp2eq⟩

/-- Exact Step 2 closure for `shiftFam`: `k ↦ k + 1`. -/
theorem step2Fam_shiftFam {n m : List ℕ} (d : ℕ) (S : Finset ℕ) (k : ℕ) :
    step2Fam (shiftFam n m d S k) = shiftFam n m d S (k + 1) := by
  ext q
  rw [step2Fam, Finset.mem_union, mem_shiftFam_iff]
  constructor
  · intro hq
    rcases hq with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hne1'⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨_, hne2⟩, x, hx, c, hc, h1, h2⟩
      refine ⟨⟨hne1', hne2⟩, x, hx, c + 1, by omega, by rw [h1, dropSeqIter_succ], ?_⟩
      rw [show k + 1 - (c + 1) = k - c by omega]; exact h2
    · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hne2'⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨hne1, _⟩, x, hx, c, hc, h1, h2⟩
      refine ⟨⟨hne1, hne2'⟩, x, hx, c, by omega, h1, ?_⟩
      rw [show k + 1 - c = (k - c) + 1 by omega, dropSeqIter_succ, ← h2]
  · rintro ⟨⟨hne1, hne2⟩, x, hx, c, hc, h1, h2⟩
    by_cases hc0 : 1 ≤ c
    · left
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x) (c - 1), dropSeqIter (m.drop (d - x)) (k - (c - 1)))
      have hdrop : dropSeq p.1 = q.1 := by rw [h1]; dsimp [p]; rw [← dropSeqIter_succ]; congr 1; omega
      have hp2eq : p.2 = q.2 := by rw [h2]; dsimp [p]; congr 1; omega
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨fun hemp => hne1 (by rw [← hdrop, hemp]; rfl), hp2eq ▸ hne2⟩,
          x, hx, c - 1, by omega, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hdrop.symm ▸ hne1⟩, Prod.ext hdrop hp2eq⟩
    · right
      have hc_eq : c = 0 := by omega
      subst hc_eq
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x) 0, dropSeqIter (m.drop (d - x)) k)
      have hdrop : dropSeq p.2 = q.2 := by rw [h2]; dsimp [p]; rw [← dropSeqIter_succ]
      have hp1eq : p.1 = q.1 := h1.symm
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨hp1eq.symm ▸ hne1, fun hemp => hne2 (by rw [← hdrop, hemp]; rfl)⟩,
          x, hx, 0, Nat.zero_le _, rfl, by simp [p]⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hdrop.symm ▸ hne2⟩, Prod.ext hp1eq hdrop⟩

theorem step1Fam_dkFam {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) (d k : ℕ) :
    step1Fam (dkFam n m d k) = dkFam n m (d + 1) k := by
  unfold dkFam
  rw [step1Fam_shiftFam hn hm (fun _ hx => Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
  congr 1
  ext x
  cases x <;> simp [Finset.mem_range]
  omega

theorem step2Fam_dkFam {n m : List ℕ} (d k : ℕ) :
    step2Fam (dkFam n m d k) = dkFam n m d (k + 1) :=
  step2Fam_shiftFam d _ k

/-- At maximum degree two, the pair attaining the top row realizes the target of the whole shift family. -/
theorem base_ell2_eq_three_shiftFam {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (h3 : ellFam (shiftFam n m d S k) 2 = 3)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  have hF : IsValidFam F := isValidFam_shiftFam hn hm d S k
  have hne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp, ellFam] at h3
  obtain ⟨p₀, hp₀, hp₀max⟩ := Finset.exists_mem_eq_sup F hne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 2)
  have hval₀ : ellPair p₀.1 p₀.2 2 = 3 := by rw [← hp₀max]; exact h3
  have hp₀1 := (hF p₀ hp₀).1; have hp₀2 := (hF p₀ hp₀).2
  have h01 := isValidSeq_length_pos hp₀1; have h02 := isValidSeq_length_pos hp₀2
  obtain ⟨hhead1, hhead2⟩ := head_le_of_arrows_deg_le hp₀1 hp₀2 hdeg (hG p₀ hp₀)
  rw [ellPair_two h01 h02] at hval₀
  have ha0_eq2 : p₀.1[0]'h01 = 2 := by omega
  have hb0_eq2 : p₀.2[0]'h02 = 2 := by omega
  rcases mem_shiftFam_iff.mp hp₀ with ⟨_, x₀, hx₀S, c₀, hc₀, hp1eq, hp2eq⟩
  have hx₀ := hS x₀ hx₀S
  have hk0 : k = 0 := by
    have hnx₀_len : 0 < (n.drop x₀).length := lt_of_lt_of_le (by rw [← hp1eq]; exact h01) (dropSeqIter_length_le _ _)
    have hmy₀_len : 0 < (m.drop (d - x₀)).length := lt_of_lt_of_le (by rw [← hp2eq]; exact h02) (dropSeqIter_length_le _ _)
    have hnx₀_eq : (n.drop x₀)[0]'hnx₀_len = c₀ + 2 := by
      have hget := dropSeqIter_getElem_eq hn.2.2.drop c₀ 0 (by rw [← hp1eq]; exact h01)
      have h0eq : (dropSeqIter (n.drop x₀) c₀)[0]'(by rw [← hp1eq]; exact h01) = 2 := by simpa [hp1eq] using ha0_eq2
      omega
    have hmy₀_eq : (m.drop (d - x₀))[0]'hmy₀_len = (k - c₀) + 2 := by
      have hget := dropSeqIter_getElem_eq hm.2.2.drop (k - c₀) 0 (by rw [← hp2eq]; exact h02)
      have h0eq : (dropSeqIter (m.drop (d - x₀)) (k - c₀))[0]'(by rw [← hp2eq]; exact h02) = 2 := by simpa [hp2eq] using hb0_eq2
      omega
    by_contra hk_ne
    by_cases hc₀_pos : 1 ≤ c₀
    · have hlenA := dropSeqIter_getElem_of_ge hn.2.2.drop (c₀ - 1) 0 hnx₀_len (by omega)
      have hlenB := dropSeqIter_getElem_of_ge hm.2.2.drop (k - (c₀ - 1)) 0 hmy₀_len (by omega)
      let q := (dropSeqIter (n.drop x₀) (c₀ - 1), dropSeqIter (m.drop (d - x₀)) (k - (c₀ - 1)))
      have hqF : q ∈ F := mem_shiftFam_iff.mpr ⟨⟨List.length_pos_iff.mp hlenA, List.length_pos_iff.mp hlenB⟩,
        x₀, hx₀S, c₀ - 1, by omega, rfl, rfl⟩
      have hqhead := (head_le_of_arrows_deg_le (hF q hqF).1 (hF q hqF).2 hdeg (hG q hqF)).1
      have hqget := (dropSeqIter_getElem_eq hn.2.2.drop (c₀ - 1) 0 hlenA).1
      change q.1[0]'hlenA ≤ 2 at hqhead; dsimp only [q] at hqhead; omega
    · have hlenA := dropSeqIter_getElem_of_ge hn.2.2.drop (c₀ + 1) 0 hnx₀_len (by omega)
      have hlenB := dropSeqIter_getElem_of_ge hm.2.2.drop (k - (c₀ + 1)) 0 hmy₀_len (by omega)
      let q := (dropSeqIter (n.drop x₀) (c₀ + 1), dropSeqIter (m.drop (d - x₀)) (k - (c₀ + 1)))
      have hqF : q ∈ F := mem_shiftFam_iff.mpr ⟨⟨List.length_pos_iff.mp hlenA, List.length_pos_iff.mp hlenB⟩,
        x₀, hx₀S, c₀ + 1, by omega, rfl, rfl⟩
      have hqhead := (head_le_of_arrows_deg_le (hF q hqF).1 (hF q hqF).2 hdeg (hG q hqF)).2
      have hqget := (dropSeqIter_getElem_eq hm.2.2.drop (k - (c₀ + 1)) 0 hlenB).1
      change q.2[0]'hlenB ≤ 2 at hqhead; dsimp only [q] at hqhead; omega
  subst hk0
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have hp1_drop : p₀.1 = n.drop x₀ := by
    rw [hp1eq, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
  have hp2_drop : p₀.2 = m.drop (d - x₀) := by
    rw [hp2eq, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
  have hp1_len : p₀.1.length = n.length - x₀ := by rw [hp1_drop, List.length_drop]
  have hp2_len : p₀.2.length = m.length - (d - x₀) := by rw [hp2_drop, List.length_drop]
  have hlen_eq : lenFam F = p₀.1.length + p₀.2.length - 1 := by
    apply le_antisymm
    · unfold lenFam; refine Finset.sup_le (fun q hq => ?_)
      rcases mem_shiftFam_iff.mp hq with ⟨⟨hne1, hne2⟩, x, hxS, c, hc, hq1, hq2⟩
      have hc0 : c = 0 := by omega
      have hx := hS x hxS
      have hq1_l : q.1.length = n.length - x := by
        rw [hq1, hc0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy)), List.length_drop]
      have hq2_l : q.2.length = m.length - (d - x) := by
        rw [hq2, hc0, Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy)), List.length_drop]
      have h1len : 1 ≤ q.1.length := List.length_pos_iff.mpr hne1
      have h2len : 1 ≤ q.2.length := List.length_pos_iff.mpr hne2
      omega
    · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp₀
  have hell_eq : ∀ r, 2 ≤ r → ellFam F r = ellPair p₀.1 p₀.2 r := by
    intro r hr; apply le_antisymm
    · unfold ellFam; refine Finset.sup_le (fun q hq => ?_)
      rcases mem_shiftFam_iff.mp hq with ⟨⟨hne1, hne2⟩, x, hxS, c, hc, hq1, hq2⟩
      have hc0 : c = 0 := by omega
      have hx := hS x hxS
      have hq1_drop : q.1 = n.drop x := by
        rw [hq1, hc0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
      have hq2_drop : q.2 = m.drop (d - x) := by
        rw [hq2, hc0, Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
      have hq1_len : q.1.length = n.length - x := by rw [hq1_drop, List.length_drop]
      have hq2_len : q.2.length = m.length - (d - x) := by rw [hq2_drop, List.length_drop]
      obtain ⟨hqh1, hqh2⟩ := head_le_of_arrows_deg_le (hF q hq).1 (hF q hq).2 hdeg (hG q hq)
      have hq01 := isValidSeq_length_pos (hF q hq).1; have hq02 := isValidSeq_length_pos (hF q hq).2
      unfold ellPair ell; refine Finset.sup_le (fun ⟨a, b⟩ hab => ?_)
      have hsum : (a.val + 1) + (b.val + 1) = r := (Finset.mem_filter.mp hab).2
      have hqa_le2 : q.1[a] ≤ 2 :=
        le_trans (isValidSeq_antitone (hF q hq).1 (show (⟨0, hq01⟩ : Fin q.1.length) ≤ a from Fin.mk_le_mk.mpr (Nat.zero_le a.val))) hqh1
      have hqb_le2 : q.2[b] ≤ 2 :=
        le_trans (isValidSeq_antitone (hF q hq).2 (show (⟨0, hq02⟩ : Fin q.2.length) ≤ b from Fin.mk_le_mk.mpr (Nat.zero_le b.val))) hqh2
      have hu_lt : x + a.val < n.length := by have := a.isLt; omega
      have hv_lt : (d - x) + b.val < m.length := by have := b.isLt; omega
      have hqa_eq : q.1[a] = n[x + a.val]'hu_lt :=
        Eq.trans (by congr 1) (List.getElem_drop (xs := n) (i := x) (j := a.val) (h := by rw [← hq1_drop]; exact a.isLt))
      have hqb_eq : q.2[b] = m[(d - x) + b.val]'hv_lt :=
        Eq.trans (by congr 1) (List.getElem_drop (xs := m) (i := d - x) (j := b.val) (h := by rw [← hq2_drop]; exact b.isLt))
      change q.1[a] + q.2[b] - 1 ≤ ellPair p₀.1 p₀.2 r
      by_cases hu : x₀ ≤ x + a.val
      · by_cases hv : d - x₀ ≤ (d - x) + b.val
        · let a' : Fin p₀.1.length := ⟨x + a.val - x₀, by omega⟩
          let b' : Fin p₀.2.length := ⟨(d - x) + b.val - (d - x₀), by omega⟩
          have ha'_eq : p₀.1[a'] = n[x + a.val]'hu_lt :=
            (Eq.trans (by congr 1) (List.getElem_drop (xs := n) (i := x₀) (j := a'.val) (h := by rw [← hp1_drop]; exact a'.isLt))).trans
              (by congr 1; dsimp [a']; omega)
          have hb'_eq : p₀.2[b'] = m[(d - x) + b.val]'hv_lt :=
            (Eq.trans (by congr 1) (List.getElem_drop (xs := m) (i := d - x₀) (j := b'.val) (h := by rw [← hp2_drop]; exact b'.isLt))).trans
              (by congr 1; dsimp [b']; omega)
          have hsum' : (a'.val + 1) + (b'.val + 1) = r := by dsimp [a', b']; omega
          have hle := le_ell_of_add (n := fun t => p₀.1[t]) (m := fun t => p₀.2[t]) a' b' hsum'
          change p₀.1[a'] + p₀.2[b'] - 1 ≤ ellPair p₀.1 p₀.2 r at hle
          rw [hqa_eq, hqb_eq, ← ha'_eq, ← hb'_eq]; exact hle
        · let a' : Fin p₀.1.length := ⟨r - 2, by omega⟩
          let b' : Fin p₀.2.length := ⟨0, h02⟩
          have ha'_ge : n[x + a.val]'hu_lt ≤ p₀.1[a'] := by
            have h1'' : p₀.1[a'] = n[x₀ + a'.val]'(by dsimp [a']; omega) :=
              Eq.trans (by congr 1) (List.getElem_drop (xs := n) (i := x₀) (j := a'.val) (h := by rw [← hp1_drop]; exact a'.isLt))
            rw [h1'']
            exact isValidSeq_antitone hn (show (⟨x₀ + a'.val, by dsimp [a']; omega⟩ : Fin n.length) ≤ ⟨x + a.val, hu_lt⟩ from Fin.mk_le_mk.mpr (by dsimp [a']; omega))
          have hsum' : (a'.val + 1) + (b'.val + 1) = r := by dsimp [a', b']; omega
          have hle := le_ell_of_add (n := fun t => p₀.1[t]) (m := fun t => p₀.2[t]) a' b' hsum'
          change p₀.1[a'] + p₀.2[b'] - 1 ≤ ellPair p₀.1 p₀.2 r at hle
          have : p₀.2[b'] = 2 := hb0_eq2
          rw [hqa_eq, hqb_eq]; omega
      · let a' : Fin p₀.1.length := ⟨0, h01⟩
        let b' : Fin p₀.2.length := ⟨r - 2, by omega⟩
        have hb'_ge : m[(d - x) + b.val]'hv_lt ≤ p₀.2[b'] := by
          have h2'' : p₀.2[b'] = m[(d - x₀) + b'.val]'(by dsimp [b']; omega) :=
            Eq.trans (by congr 1) (List.getElem_drop (xs := m) (i := d - x₀) (j := b'.val) (h := by rw [← hp2_drop]; exact b'.isLt))
          rw [h2'']
          exact isValidSeq_antitone hm (show (⟨(d - x₀) + b'.val, by dsimp [b']; omega⟩ : Fin m.length) ≤ ⟨(d - x) + b.val, hv_lt⟩ from Fin.mk_le_mk.mpr (by dsimp [b']; omega))
        have hsum' : (a'.val + 1) + (b'.val + 1) = r := by dsimp [a', b']; omega
        have hle := le_ell_of_add (n := fun t => p₀.1[t]) (m := fun t => p₀.2[t]) a' b' hsum'
        change p₀.1[a'] + p₀.2[b'] - 1 ≤ ellPair p₀.1 p₀.2 r at hle
        have : p₀.1[a'] = 2 := ha0_eq2
        rw [hqa_eq, hqb_eq]; omega
    · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 r) hp₀
  have htarget : targetLFam F = targetL p₀.1.length p₀.2.length (fun r => p₀.1[r]) (fun r => p₀.2[r]) 0 := by
    unfold targetLFam targetL
    rw [hlen_eq, show p₀.1.length + p₀.2.length - 1 + 1 = p₀.1.length + p₀.2.length by omega, zero_add]
    exact Finset.sum_congr rfl (fun r hr => hell_eq r (Finset.mem_Icc.mp hr).1)
  rw [htarget]
  exact erdos_561_universal_D2_deg_le_two h01 h02 G (fun r => p₀.1[r]) (fun r => p₀.2[r])
    (isValidSeq_antitone hp₀1) (isValidSeq_antitone hp₀2)
    (isValidSeq_pos hp₀1) (isValidSeq_pos hp₀2) ha0_eq2 hb0_eq2 hdeg (hG p₀ hp₀)

theorem base_ell2_eq_three_dkFam {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) (d k : ℕ)
    (hG : ArrowsFam G (dkFam n m d k))
    (h3 : ellFam (dkFam n m d k) 2 = 3)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard :=
  base_ell2_eq_three_shiftFam hn hm (fun _ hx => Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hG h3 hdeg

/-! ### 1-Line Concentrated Parity-Waste (CPW) Theorem -/

/-- Number of even entries in a list `b : List ℕ`. -/
def evenCountL (b : List ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin b.length => Even b[j])).card

/-- Helper: inside any vertex set `C` of size `≥ 2 * k' + 2` in a graph with `Δ(G) ≤ D` (`D ≥ 3`),
we can choose `U_peel ⊆ C` of size `k'` and `Iso ⊆ C \ U_peel` of size `k' / D` such that
no vertex in `Iso` has any `G`-neighbor in `C \ U_peel`! -/
lemma exists_peel_isolate_subset {N D : ℕ} (hD : 3 ≤ D) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (C : Finset (Fin N)) (k' : ℕ) (hC : 2 * k' + 2 ≤ C.card) :
    ∃ (U_peel Iso : Finset (Fin N)),
      U_peel ⊆ C ∧ Iso ⊆ C ∧ Disjoint U_peel Iso ∧
      U_peel.card = k' ∧ Iso.card = k' / D ∧
      ∀ v ∈ Iso, ∀ w ∈ C, G.Adj v w → w ∈ U_peel := by
  have hbuild : ∀ m ≤ k' / D, ∃ (Um Isom : Finset (Fin N)),
      Um ⊆ C ∧ Isom ⊆ C ∧ Disjoint Um Isom ∧
      Um.card ≤ D * m ∧ Isom.card = m ∧
      ∀ v ∈ Isom, ∀ w ∈ C, G.Adj v w → w ∈ Um := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
        by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨Um, Isom, hUmC, hImC, hdisj, hUm_card, hIm_card, hiso⟩ := ih (by omega)
      have hDm : D * (m + 1) ≤ k' := by
        have := Nat.mul_div_le k' D; nlinarith
      have hrem_pos : 0 < (C \ (Um ∪ Isom)).card := by
        have hsub : Um ∪ Isom ⊆ C := Finset.union_subset hUmC hImC
        rw [Finset.card_sdiff_of_subset hsub]
        have hu : (Um ∪ Isom).card ≤ Um.card + Isom.card := Finset.card_union_le _ _
        have hlt : (Um ∪ Isom).card < C.card := by nlinarith
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
      have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
      have hvNot : v ∉ Um ∪ Isom := (Finset.mem_sdiff.mp hv).2
      have hvNotU : v ∉ Um := fun h => hvNot (Finset.mem_union_left _ h)
      have hvNotI : v ∉ Isom := fun h => hvNot (Finset.mem_union_right _ h)
      let Nv : Finset (Fin N) := (G.neighborFinset v) ∩ C
      have hNv_sub : Nv ⊆ C := Finset.inter_subset_right
      have hNv_card : Nv.card ≤ D := le_trans (Finset.card_le_card Finset.inter_subset_left)
        (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
      have hNv_disj_I : Disjoint Nv (insert v Isom) := by
        rw [Finset.disjoint_left]; intro w hw hwI
        have hadj : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1
        rcases Finset.mem_insert.mp hwI with rfl | hwI'
        · exact G.loopless.irrefl w hadj
        · exact hvNotU (hiso w hwI' v hvC hadj.symm)
      refine ⟨Um ∪ Nv, insert v Isom, Finset.union_subset hUmC hNv_sub,
        Finset.insert_subset hvC hImC, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_union_left]
        refine ⟨?_, hNv_disj_I⟩
        rw [Finset.disjoint_insert_right]
        exact ⟨hvNotU, hdisj⟩
      · calc (Um ∪ Nv).card ≤ Um.card + Nv.card := Finset.card_union_le _ _
          _ ≤ D * m + D := Nat.add_le_add hUm_card hNv_card
          _ = D * (m + 1) := by ring
      · rw [Finset.card_insert_of_notMem hvNotI, hIm_card]
      · intro u hu w hwC hadj
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w).mpr hadj, hwC⟩)
        · exact Finset.mem_union_left _ (hiso u hu' w hwC hadj)
  obtain ⟨U0, Iso, hU0C, hIC, hdisj0, hU0_card, hI_card, hiso⟩ := hbuild (k' / D) le_rfl
  have hU0_le : U0.card ≤ k' := le_trans hU0_card (Nat.mul_div_le k' D)
  have hrem_ge : k' - U0.card ≤ (C \ (U0 ∪ Iso)).card := by
    have hsub : U0 ∪ Iso ⊆ C := Finset.union_subset hU0C hIC
    rw [Finset.card_sdiff_of_subset hsub]
    have hu : (U0 ∪ Iso).card = U0.card + Iso.card := Finset.card_union_of_disjoint hdisj0
    have hdiv : k' / D ≤ k' := Nat.div_le_self k' D
    omega
  obtain ⟨Pad, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hrem_ge
  have hPad_disj_U0 : Disjoint U0 Pad := by
    rw [Finset.disjoint_right]; intro w hw hU
    exact (Finset.mem_sdiff.mp (hPad_sub hw)).2 (Finset.mem_union_left _ hU)
  have hPad_disj_I : Disjoint Pad Iso := by
    rw [Finset.disjoint_left]; intro w hw hI
    exact (Finset.mem_sdiff.mp (hPad_sub hw)).2 (Finset.mem_union_right _ hI)
  refine ⟨U0 ∪ Pad, Iso,
    Finset.union_subset hU0C (Finset.Subset.trans hPad_sub Finset.sdiff_subset),
    hIC, Finset.disjoint_union_left.mpr ⟨hdisj0, hPad_disj_I⟩, ?_, hI_card, ?_⟩
  · rw [Finset.card_union_of_disjoint hPad_disj_U0, hPad_card]; omega
  · intro v hv w hwC hadj
    exact Finset.mem_union_left _ (hiso v hv w hwC hadj)

set_option maxHeartbeats 800000 in
/-- **1-Line Concentrated Parity-Waste (CPW) Theorem**:
If `G → (starForestL a, starForestL b)`, `Δ(G) ≤ D` (`3 ≤ D`), and `matchingNum G ≤ |a| + |b| - 2`,
then there exists `k' ∈ [1, |a| - 1]` satisfying:
`2 + ∑ j, (b[j] - 1) ≤ k' - k' / D + min ((k' + |b| - 1) / (k' + 1)) (1 + evenCountL b)`. -/
theorem cpw_of_arrows_lt_len {N D : ℕ} (hD : 3 ≤ D) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ a.length - 1 ∧
      2 + ∑ j : Fin b.length, (b[j] - 1) ≤
        k' - k' / D + min ((k' + b.length - 1) / (k' + 1)) (1 + evenCountL b) := by
  have hdeg_cl : ∀ [DecidableRel G.Adj] (v : Fin N), G.degree v ≤ D := fun v => by
    convert hdeg v
  classical
  let _ : DecidableRel G.Adj := Classical.decRel _
  set s := a.length
  set t := b.length
  have hs : 1 ≤ s := isValidSeq_length_pos ha
  have ht : 1 ≤ t := isValidSeq_length_pos hb
  have hn1 := isValidSeq_pos ha
  have hm1 := isValidSeq_pos hb
  obtain ⟨A, hA⟩ := exists_tutte_berge_barrier G
  let G_A := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
  let w : G_A.ConnectedComponent → ℕ := fun C => C.supp.ncard / 2
  have htb : (∑ C : G_A.ConnectedComponent, w C) + A.card = matchingNum G := by
    convert tutte_berge_component_sum G A hA
  -- A cover of size `s - 1` forces the blue matching to exceed the barrier bound.
  by_cases hA_big : s - 1 ≤ A.card
  · exfalso
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hA_big
    have split := arrows_component_split hn1 hm1 hArr A A₁ ∅
    simp only [Finset.sum_empty, Nat.add_zero, Finset.sdiff_empty] at split
    change s ≤ A₁.card ∨ t ≤ (A \ A₁).card + ∑ C : G_A.ConnectedComponent, C.supp.ncard / 2 at split
    have count := Finset.card_sdiff_add_card_eq_card hA₁_sub
    change (∑ C : G_A.ConnectedComponent, C.supp.ncard / 2) + A.card = matchingNum G at htb
    omega
  -- Case 2: `A.card ≤ s - 2`
  push Not at hA_big
  let k : ℕ := s - 1 - A.card
  have hk_pos : 1 ≤ k := by omega
  let Cand : Finset (Finset G_A.ConnectedComponent) :=
    (Finset.univ : Finset G_A.ConnectedComponent).powerset.filter (fun S => ∑ C ∈ S, w C ≤ k)
  have hCand_ne : Cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Cand (fun S => ∑ C ∈ S, w C) hCand_ne
  have hSw_le : ∑ C ∈ S, w C ≤ k := (Finset.mem_filter.mp hS_mem).2
  let k' : ℕ := k - ∑ C ∈ S, w C
  have hsum_split : (∑ C ∈ Finset.univ \ S, w C) + (∑ C ∈ S, w C) = ∑ C : G_A.ConnectedComponent, w C :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have outside : t ≤ ∑ C ∈ Finset.univ \ S, w C := by
    have split := arrows_component_split hn1 hm1 hArr A A S
    simp only [Finset.sdiff_self, Finset.card_empty, zero_add] at split
    change s ≤ A.card + ∑ C ∈ S, w C ∨ t ≤ ∑ C ∈ Finset.univ \ S, w C at split
    omega
  change (∑ C : G_A.ConnectedComponent, w C) + A.card = matchingNum G at htb
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_le : k' ≤ s - 1 := by omega
  let Rem : Finset G_A.ConnectedComponent := (Finset.univ \ S).filter (fun C => 1 ≤ w C)
  have hRem_ge : ∀ C ∈ Rem, k' + 1 ≤ w C := by
    intro C hC
    have hC_notS : C ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).2
    by_contra hlt'; push Not at hlt'
    have hins_mem : insert C S ∈ Cand := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [Finset.sum_insert hC_notS]; omega
    have hmax := hS_max (insert C S) hins_mem
    rw [Finset.sum_insert hC_notS] at hmax
    have h1 := (Finset.mem_filter.mp hC).2; omega
  have hRem_sum : ∑ C ∈ Rem, w C ≤ k' + t - 1 := by
    have h1 : ∑ C ∈ Rem, w C ≤ ∑ C ∈ Finset.univ \ S, w C :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hRem_card : Rem.card ≤ (k' + t - 1) / (k' + 1) := by
    have hmul : Rem.card * (k' + 1) ≤ ∑ C ∈ Rem, w C := by
      calc Rem.card * (k' + 1) = ∑ _C ∈ Rem, (k' + 1) := by simp
        _ ≤ ∑ C ∈ Rem, w C := Finset.sum_le_sum hRem_ge
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (le_trans hmul hRem_sum)
  -- `Rem` must be nonempty (otherwise coloring `A ∪ S` Red gives Blue 0 edges)!
  have hRem_ne : Rem.Nonempty := by
    by_contra hRem_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hRem_emp
    have hzero : ∑ C ∈ Finset.univ \ S, w C = 0 := by
      refine Finset.sum_eq_zero (fun C hC => ?_)
      by_contra hw
      have hmem : C ∈ Rem := Finset.mem_filter.mpr ⟨hC, by omega⟩
      simp [hRem_emp] at hmem
    omega
  obtain ⟨C₀, hC₀⟩ := hRem_ne
  let VC : G_A.ConnectedComponent → Finset (Fin N) := fun C => C.supp.toFinset.image Subtype.val
  have hVC_card : ∀ C, (VC C).card = C.supp.ncard := fun C => by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
  have hVC₀_ge : 2 * k' + 2 ≤ (VC C₀).card := by
    rw [hVC_card]; have := hRem_ge C₀ hC₀; dsimp only [w] at this; omega
  -- Inside `VC C₀`, build `U_peel` (`|U_peel| = k'`) and `Iso` (`|Iso| = k' / D`) via `exists_peel_isolate_subset`:
  obtain ⟨U_peel, Iso, hU_sub, hI_sub, hUI_disj, hU_card, hI_card, hIso_adj⟩ :=
    exists_peel_isolate_subset hD G hdeg_cl (VC C₀) k' hVC₀_ge
  let U : Finset (Fin N) := A ∪ U_peel
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ U ∨ v ∈ U ∨
        ∃ (hu : u ∉ A), G_A.connectedComponentMk ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ∈ S)
      symm := ⟨fun u v ⟨h, hcond⟩ => ⟨h.symm, by
        rcases hcond with hu | hv | ⟨hu, hS⟩
        · exact Or.inr (Or.inl hu)
        · exact Or.inl hv
        · by_cases hv : v ∈ A
          · exact Or.inl (Finset.mem_union_left _ hv)
          · right; right; refine ⟨hv, ?_⟩
            have hGA : G_A.Adj ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ⟨v, ⟨Set.mem_univ _, hv⟩⟩ := ⟨by simp [hu], by simp [hv], h⟩
            rwa [ConnectedComponent.eq.mpr hGA.reachable.symm]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · -- Red cannot contain `starForestL a` since `ν(R) ≤ |A| + k' + ∑_{C ∈ S} w C = s - 1`!
    exfalso
    have h1 := le_matchingNum_of_isContained_starForest hn1 hred
    have h2 : matchingNum R ≤ U.card + ∑ C ∈ S, w C := by
      convert matchingNum_cover_union_comp_le G R A U S (fun _ _ h => h.1) (fun u v h => by
        rcases h.2 with hu | hv | ⟨hu, hS⟩
        · exact Or.inl hu
        · exact Or.inr (Or.inl hv)
        · by_cases hv : v ∈ A
          · exact Or.inr (Or.inl (Finset.mem_union_left _ hv))
          · exact Or.inr (Or.inr ⟨hu, hv, hS⟩))
    have hU_le : U.card ≤ A.card + k' := le_trans (Finset.card_union_le A U_peel) (by omega)
    change s ≤ matchingNum R at h1; omega
  · -- Blue contains `c : (starForestL b).Copy (G \ R)`!
    -- Every star `j : Fin t` of `c` lies entirely inside a SINGLE component `C_j ∈ Rem`!
    -- Moreover, no vertex of `c` lies in `U_peel ∪ Iso`!
    obtain ⟨c⟩ := hblue
    refine ⟨k', hk'_pos, hk'_le, ?_⟩
    -- Map each star `j : Fin t` to its component `compOf j ∈ Rem` (via its center `c ⟨j, 0⟩`)!
    have hstar_in_Rem : ∀ (j : Fin t) (l : Fin (b[j] + 1)),
        ∃ C ∈ Rem, c ⟨j, l⟩ ∈ VC C ∧ c ⟨j, l⟩ ∉ U_peel ∧ c ⟨j, l⟩ ∉ Iso := by
      intro j l
      -- Every vertex of star `j` has an incident edge in `G \ R`!
      have hex_adj : ∃ z : Fin N, (G \ R).Adj (c ⟨j, l⟩) z := by
        by_cases hl0 : l = 0
        · subst hl0
          have hbj := hm1 j
          exact ⟨c ⟨j, ⟨1, by omega⟩⟩, c.toHom.map_rel (by
            unfold starForestL; rw [starForest_adj]; exact ⟨by simp, rfl, Or.inl rfl⟩)⟩
        · exact ⟨c ⟨j, 0⟩, c.toHom.map_rel (by
            unfold starForestL; rw [starForest_adj]; exact ⟨by simp [hl0], rfl, Or.inr rfl⟩)⟩
      obtain ⟨z, hadj⟩ := hex_adj
      have hv_notU : c ⟨j, l⟩ ∉ U := fun h => hadj.2 ⟨hadj.1, Or.inl h⟩
      have hz_notU : z ∉ U := fun h => hadj.2 ⟨hadj.1, Or.inr (Or.inl h)⟩
      have hv_notA : c ⟨j, l⟩ ∉ A := fun h => hv_notU (Finset.mem_union_left _ h)
      have hz_notA : z ∉ A := fun h => hz_notU (Finset.mem_union_left _ h)
      have hv_notP : c ⟨j, l⟩ ∉ U_peel := fun h => hv_notU (Finset.mem_union_right _ h)
      have hz_notP : z ∉ U_peel := fun h => hz_notU (Finset.mem_union_right _ h)
      let vV : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨c ⟨j, l⟩, ⟨Set.mem_univ _, hv_notA⟩⟩
      let zV : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨z, ⟨Set.mem_univ _, hz_notA⟩⟩
      let Cv := G_A.connectedComponentMk vV
      have hCv_notS : Cv ∉ S := fun hS => hadj.2 ⟨hadj.1, Or.inr (Or.inr ⟨hv_notA, hS⟩)⟩
      have hGA_vz : G_A.Adj vV zV := ⟨vV.2, zV.2, hadj.1⟩
      have hCv_ge2 : 2 ≤ Cv.supp.ncard := by
        have hpair : ({vV, zV} : Finset _ ) ⊆ Cv.supp.toFinset := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
          rcases hx with rfl | rfl; rfl; exact ConnectedComponent.eq.mpr hGA_vz.reachable.symm
        have hne : vV ≠ zV := fun h => G.ne_of_adj hadj.1 (congrArg Subtype.val h)
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair hne, ← Set.ncard_eq_toFinset_card'] at hle; exact hle
      have hCv_in_Rem : Cv ∈ Rem :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCv_notS⟩, by dsimp only [w]; omega⟩
      have hv_in_VC : c ⟨j, l⟩ ∈ VC Cv :=
        Finset.mem_image.mpr ⟨vV, Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff]), rfl⟩
      have hv_notI : c ⟨j, l⟩ ∉ Iso := by
        intro hvI
        have hv_in_C0 : c ⟨j, l⟩ ∈ VC C₀ := hI_sub hvI
        -- Since `v` is in `VC Cv` and `VC C₀`, `Cv = C₀`!
        have hCv_eq : Cv = C₀ := by
          rcases Finset.mem_image.mp hv_in_C0 with ⟨uV, huV, huEq⟩
          have hvEq : vV = uV := Subtype.ext huEq.symm
          rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at huV
          rw [← huV, ← hvEq]
        have hz_in_C0 : z ∈ VC C₀ := by
          rw [← hCv_eq]
          exact Finset.mem_image.mpr ⟨zV, Set.mem_toFinset.mpr
            (by rw [ConnectedComponent.mem_supp_iff]; exact ConnectedComponent.eq.mpr hGA_vz.reachable.symm), rfl⟩
        exact hz_notP (hIso_adj (c ⟨j, l⟩) hvI z hz_in_C0 hadj.1)
      exact ⟨Cv, hCv_in_Rem, hv_in_VC, hv_notP, hv_notI⟩
    -- Define `compOf j` as the unique component of `c ⟨j, 0⟩`, and show ALL vertices of star `j` lie in `VC (compOf j)`!
    choose compOf hcomp_mem hcomp_in hcomp_notP hcomp_notI using fun j => hstar_in_Rem j 0
    have hVC_disj : ∀ C₁ C₂ : G_A.ConnectedComponent, C₁ ≠ C₂ → Disjoint (VC C₁) (VC C₂) := by
      intro C₁ C₂ hne
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u1, hu1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u2, hu2, huEq⟩
      have heq : u1 = u2 := Subtype.ext huEq.symm
      subst heq
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hu1 hu2
      exact hne (hu1.symm.trans hu2)
    have hstar_all_in : ∀ (j : Fin t) (l : Fin (b[j] + 1)),
        c ⟨j, l⟩ ∈ VC (compOf j) ∧ c ⟨j, l⟩ ∉ U_peel ∧ c ⟨j, l⟩ ∉ Iso := by
      intro j l
      obtain ⟨C', _, hvC', hvP, hvI⟩ := hstar_in_Rem j l
      refine ⟨?_, hvP, hvI⟩
      by_cases hl0 : l = 0
      · subst hl0; exact hcomp_in j
      · have hadj : (G \ R).Adj (c ⟨j, 0⟩) (c ⟨j, l⟩) := c.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]
          exact ⟨fun h => hl0 (eq_of_heq (Sigma.ext_iff.mp h).2).symm, rfl, Or.inl rfl⟩)
        rcases Finset.mem_image.mp (hcomp_in j) with ⟨u0, hu0, hu0Eq⟩
        rcases Finset.mem_image.mp hvC' with ⟨ul, hul, hulEq⟩
        have hGA_adj : G_A.Adj u0 ul := ⟨u0.2, ul.2, by rw [hu0Eq, hulEq]; exact hadj.1⟩
        rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hu0 hul
        have hCeq : C' = compOf j := by rw [← hul, ← hu0]; exact ConnectedComponent.eq.mpr hGA_adj.reachable.symm
        rwa [← hCeq]
    -- For each `C ∈ Rem`, count the vertices of stars in `C`:
    let starsIn : G_A.ConnectedComponent → Finset (Fin t) := fun C => Finset.univ.filter (fun j => compOf j = C)
    -- Bound `∑ j ∈ starsIn C, (b[j] + 1)` for every `C ∈ Rem`:
    have hsum_C_le : ∀ C ∈ Rem,
        ∑ j ∈ starsIn C, (b[j] + 1) ≤
          if C = C₀ then 2 * w C + 1 - k' - k' / D
          else if (∃ j ∈ starsIn C, Even b[j]) then 2 * w C + 1
          else 2 * w C := by
      intro C hC
      let imgC : Finset (Fin N) := (starsIn C).biUnion (fun j =>
        (Finset.univ : Finset (Fin (b[j] + 1))).image (fun l => c ⟨j, l⟩))
      have himg_card : imgC.card = ∑ j ∈ starsIn C, (b[j] + 1) := by
        dsimp only [imgC]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          have hinj : Function.Injective (fun l : Fin (b[j] + 1) => c ⟨j, l⟩) :=
            fun l₁ l₂ h => eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨l₂, _, hEq⟩
          exact hne (congrArg Sigma.fst (c.injective hEq)).symm
      have himg_sub : imgC ⊆ VC C := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
        rcases Finset.mem_image.mp hxj with ⟨l, _, rfl⟩
        have hCj : compOf j = C := (Finset.mem_filter.mp hj).2
        rw [← hCj]; exact (hstar_all_in j l).1
      split_ifs with hCC0 hEv
      · subst hCC0
        have himg_sub' : imgC ⊆ VC C \ (U_peel ∪ Iso) := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨himg_sub hx, ?_⟩
          rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
          rcases Finset.mem_image.mp hxj with ⟨l, _, rfl⟩
          intro hmem; rcases Finset.mem_union.mp hmem with hP | hI
          · exact (hstar_all_in j l).2.1 hP
          · exact (hstar_all_in j l).2.2 hI
        have hle := Finset.card_le_card himg_sub'
        rw [himg_card, Finset.card_sdiff_of_subset (Finset.union_subset hU_sub hI_sub),
            Finset.card_union_of_disjoint hUI_disj, hU_card, hI_card, hVC_card] at hle
        dsimp only [w]; omega
      · have hle := Finset.card_le_card himg_sub
        rw [himg_card, hVC_card] at hle; dsimp only [w]; omega
      · have hle := Finset.card_le_card himg_sub
        rw [himg_card, hVC_card] at hle
        -- Every `j ∈ starsIn C` has `¬ Even b[j]`, so `Even (b[j] + 1)`, so the sum is EVEN!
        have heven : Even (∑ j ∈ starsIn C, (b[j] + 1)) := by
          refine Finset.sum_induction (fun j => b[j] + 1) (fun x => Even x)
            (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ (fun j hj => ?_)
          have hnot : ¬ Even b[j] := fun he => hEv ⟨j, hj, he⟩
          rcases Nat.not_even_iff_odd.mp hnot with ⟨r, hr⟩
          exact ⟨r + 1, by omega⟩
        rcases heven with ⟨r, hr⟩
        dsimp only [w]; omega
    -- Now sum `hsum_C_le` over ALL `C ∈ Rem`!
    -- Partition `Fin t` by `compOf : Fin t → G_A.ConnectedComponent` (all landing in `Rem`)!
    have hpart : ∑ j : Fin t, (b[j] + 1) = ∑ C ∈ Rem, ∑ j ∈ starsIn C, (b[j] + 1) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, starsIn, Finset.mem_filter, true_and, true_iff]
        exact ⟨compOf j, hcomp_mem j, rfl⟩
      · intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj1 hj2
        exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
    -- Count how many `C ∈ Rem` have `C = C₀ ∨ (∃ j ∈ starsIn C, Even b[j])`!
    let GoodC : Finset G_A.ConnectedComponent := Rem.filter (fun C => C = C₀ ∨ ∃ j ∈ starsIn C, Even b[j])
    have hGood_le_Rem : GoodC.card ≤ Rem.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hGood_le_ev : GoodC.card ≤ 1 + evenCountL b := by
      let EvC : Finset G_A.ConnectedComponent :=
        (Finset.univ.filter (fun j : Fin t => Even b[j])).image compOf
      have hsub : GoodC ⊆ insert C₀ EvC := by
        intro C hC
        rcases (Finset.mem_filter.mp hC).2 with rfl | ⟨j, hj, hev⟩
        · exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩, (Finset.mem_filter.mp hj).2⟩
      calc GoodC.card ≤ (insert C₀ EvC).card := Finset.card_le_card hsub
        _ ≤ EvC.card + 1 := Finset.card_insert_le _ _
        _ ≤ evenCountL b + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + evenCountL b := Nat.add_comm _ _
    -- Sum `hsum_C_le` over `C ∈ Rem`:
    have htot_sum : ∑ j : Fin t, (b[j] + 1) + k' + k' / D ≤ 2 * (∑ C ∈ Rem, w C) + GoodC.card := by
      rw [hpart]
      have hsplit : ∑ C ∈ Rem, ∑ j ∈ starsIn C, (b[j] + 1) ≤
          ∑ C ∈ Rem, (if C = C₀ then 2 * w C + 1 - k' - k' / D
            else if (∃ j ∈ starsIn C, Even b[j]) then 2 * w C + 1 else 2 * w C) :=
        Finset.sum_le_sum hsum_C_le
      -- Separate `C₀` from `Rem.erase C₀`:
      have hRem_ins : insert C₀ (Rem.erase C₀) = Rem := Finset.insert_erase hC₀
      have hC0_not : C₀ ∉ Rem.erase C₀ := Finset.notMem_erase C₀ Rem
      have hsum_rhs : (∑ C ∈ Rem, (if C = C₀ then 2 * w C + 1 - k' - k' / D
            else if (∃ j ∈ starsIn C, Even b[j]) then 2 * w C + 1 else 2 * w C)) + k' + k' / D =
          2 * (∑ C ∈ Rem, w C) + GoodC.card := by
        have hwC0 : k' + k' / D ≤ 2 * w C₀ + 1 := by
          have := hRem_ge C₀ hC₀; have := Nat.div_le_self k' D; omega
        have hGood_eq : GoodC.card = ∑ C ∈ Rem, (if C = C₀ ∨ ∃ j ∈ starsIn C, Even b[j] then 1 else 0) := by
          simp [GoodC]
        rw [hGood_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [← hRem_ins, Finset.sum_insert hC0_not, Finset.sum_insert hC0_not]
        simp only [↓reduceIte, true_or]
        have hrest : ∑ C ∈ Rem.erase C₀, (if C = C₀ then 2 * w C + 1 - k' - k' / D
            else if ∃ j ∈ starsIn C, Even b[j] then 2 * w C + 1 else 2 * w C) =
            ∑ C ∈ Rem.erase C₀, (2 * w C + if C = C₀ ∨ ∃ j ∈ starsIn C, Even b[j] then 1 else 0) := by
          refine Finset.sum_congr rfl (fun C hC => ?_)
          have hne : C ≠ C₀ := (Finset.mem_erase.mp hC).1
          simp only [hne, ↓reduceIte, false_or]
          split_ifs <;> omega
        rw [hrest]; omega
      omega
    -- Finally, `∑ (b[j] + 1) = 2 * t + ∑ (b[j] - 1)`!
    have hsum_b : ∑ j : Fin t, (b[j] + 1) = 2 * t + ∑ j : Fin t, (b[j] - 1) := by
      calc ∑ j : Fin t, (b[j] + 1) = ∑ j : Fin t, (2 + (b[j] - 1)) :=
            Finset.sum_congr rfl (fun j _ => by have := hm1 j; omega)
        _ = (∑ _j : Fin t, 2) + ∑ j : Fin t, (b[j] - 1) := Finset.sum_add_distrib
        _ = 2 * t + ∑ j : Fin t, (b[j] - 1) := by simp [Nat.mul_comm]
    have hdiv_le : k' / D ≤ k' := Nat.div_le_self k' D
    have hGood_min : GoodC.card ≤ min ((k' + t - 1) / (k' + 1)) (1 + evenCountL b) :=
      le_min (le_trans hGood_le_Rem hRem_card) hGood_le_ev
    change 2 + ∑ j : Fin t, (b[j] - 1) ≤ k' - k' / D + min ((k' + t - 1) / (k' + 1)) (1 + evenCountL b)
    omega

end SimFamily

end Erdos561
