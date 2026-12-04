module

public import Erdos561.Core.Defs

@[expose] public section

/-!
# Universal Upper Bound for Erdős Problem #561

This file proves the universal upper bound (Burr, Erdős, Faudree, Rousseau, Schelp 1978):
for all $s, t \ge 1$ and all antitone positive star-size sequences $n : \mathrm{Fin}\, s \to \mathbb{N}$
and $m : \mathrm{Fin}\, t \to \mathbb{N}$,
$$\hat{R}(F(s, n), F(t, m)) \le \sum_{k=2}^{s+t} \ell_k(n, m).$$
-/

namespace Erdos561

open SimpleGraph Finset

/-- Elementary greedy injection: if `|A i| ≥ i + 1` for every `i : Fin s`, there is an
injective choice function `f : Fin s → α` with `f i ∈ A i`. -/
lemma exists_inj_mem_of_card_ge {α : Type*} [DecidableEq α] :
    ∀ {s : ℕ} (A : Fin s → Finset α),
      (∀ i : Fin s, i.val + 1 ≤ (A i).card) →
      ∃ f : Fin s → α, Function.Injective f ∧ ∀ i, f i ∈ A i
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | s + 1, A, hA => by
    obtain ⟨f', hf'inj, hf'mem⟩ :=
      exists_inj_mem_of_card_ge (fun i : Fin s => A i.castSucc) (fun i => hA i.castSucc)
    let used : Finset α := Finset.univ.image f'
    have hused : used.card ≤ s := by
      calc used.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
        _ = s := by simp
    have hlast : s + 1 ≤ (A (Fin.last s)).card := hA (Fin.last s)
    have hdiff : (A (Fin.last s) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : A (Fin.last s) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx⟩ := hdiff
    rw [Finset.mem_sdiff] at hx
    refine ⟨Fin.snoc f' x, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp [Fin.snoc] at h
        exfalso
        exact hx.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp [Fin.snoc] at h
          exfalso
          exact hx.2 (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)
        · simp [Fin.snoc] at h
          exact congrArg Fin.castSucc (hf'inj h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [Fin.snoc] using hx.1
      · simpa [Fin.snoc] using hf'mem i'

/-- Adjacency characterization in `starForest`. -/
lemma starForest_adj {s : ℕ} {n : Fin s → ℕ}
    {u v : Σ i : Fin s, Fin (n i + 1)} :
    (starForest s n).Adj u v ↔
      u ≠ v ∧ u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0) := by
  unfold starForest
  simp only [fromRel_adj, ne_eq]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.1, h.2⟩
    · exact ⟨hne, h.1.symm, h.2.symm⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, Or.inl ⟨h1, h2⟩⟩

/-- Every leaf `(i, l.succ)` is adjacent to its center `(i, 0)` in `starForest`. -/
lemma starForest_adj_center_leaf {s : ℕ} {n : Fin s → ℕ}
    (i : Fin s) (l : Fin (n i)) :
    (starForest s n).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ := by
  rw [starForest_adj]
  refine ⟨?_, rfl, Or.inl rfl⟩
  intro h
  have h2 := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) h
  simp at h2

/-- The edge map from `(Σ idx : Fin K, Fin (L idx))` to `(starForest K L).edgeSet`. -/
def starForestEdgeFun (K : ℕ) (L : Fin K → ℕ)
    (p : Σ idx : Fin K, Fin (L idx)) : (starForest K L).edgeSet :=
  ⟨s(⟨p.1, (0 : Fin (L p.1 + 1))⟩, ⟨p.1, p.2.succ⟩), starForest_adj_center_leaf p.1 p.2⟩

private lemma starForestEdgeFun_bijective (K : ℕ) (L : Fin K → ℕ) :
    Function.Bijective (starForestEdgeFun K L) := by
  constructor
  · intro p q h
    have hq : s((⟨p.1, (0 : Fin (L p.1 + 1))⟩ : Σ idx : Fin K, Fin (L idx + 1)),
        ⟨p.1, p.2.succ⟩) =
        s(⟨q.1, (0 : Fin (L q.1 + 1))⟩, ⟨q.1, q.2.succ⟩) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hq
    rcases hq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hf : p.1 = q.1 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.1) h1
      rcases p with ⟨pi, pl⟩
      rcases q with ⟨qi, ql⟩
      simp only at hf
      subst hf
      have h2' : pl.succ = ql.succ := eq_of_heq (Sigma.ext_iff.mp h2).2
      exact congrArg (Sigma.mk pi) (Fin.succ_injective _ h2')
    · have h0 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.2.val) h1
      simp at h0
  · rintro ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, starForest_adj] at hed
      rcases hed with ⟨hne, h1, h0 | h0⟩
      · rcases u with ⟨i, ui⟩
        rcases v with ⟨j, vj⟩
        simp only at h1 h0
        subst h1
        have hv0 : vj.val ≠ 0 := fun hv => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
        refine ⟨⟨i, ⟨vj.val - 1, by omega⟩⟩, Subtype.ext ?_⟩
        dsimp only [starForestEdgeFun]
        have hui : (0 : Fin (L i + 1)) = ui := Fin.ext h0.symm
        have hvj : (⟨vj.val - 1, by omega⟩ : Fin (L i)).succ = vj := Fin.ext (by simp; omega)
        rw [hui, hvj]
      · rcases u with ⟨i, ui⟩
        rcases v with ⟨j, vj⟩
        simp only at h1 h0
        subst h1
        have hu0 : ui.val ≠ 0 := fun hu => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
        refine ⟨⟨i, ⟨ui.val - 1, by omega⟩⟩, Subtype.ext ?_⟩
        dsimp only [starForestEdgeFun]
        have hvj : (0 : Fin (L i + 1)) = vj := Fin.ext h0.symm
        have hui : (⟨ui.val - 1, by omega⟩ : Fin (L i)).succ = ui := Fin.ext (by simp; omega)
        rw [hvj, hui, Sym2.eq_swap]

/-- The number of edges of `starForest K L` is `∑ idx : Fin K, L idx`. -/
lemma starForest_edgeSet_ncard (K : ℕ) (L : Fin K → ℕ) :
    (starForest K L).edgeSet.ncard = ∑ idx : Fin K, L idx := by
  let e : (Σ idx : Fin K, Fin (L idx)) ≃ (starForest K L).edgeSet :=
    Equiv.ofBijective (starForestEdgeFun K L) (starForestEdgeFun_bijective K L)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- Embedding `starForest s n` into a subgraph `C` of `starForest K L` given an injective
assignment of components `f : Fin s → Fin K` each having at least `n i` edges in `C`. -/
lemma starForest_isContained_of_inj {s K : ℕ} {n : Fin s → ℕ} {L : Fin K → ℕ}
    {C : SimpleGraph (Σ idx : Fin K, Fin (L idx + 1))} [DecidableRel C.Adj]
    (f : Fin s → Fin K) (hfinj : Function.Injective f)
    (hcard : ∀ i : Fin s,
      n i ≤ (Finset.univ.filter (fun l : Fin (L (f i)) => C.Adj ⟨f i, 0⟩ ⟨f i, l.succ⟩)).card) :
    (starForest s n).IsContained C := by
  classical
  have hg : ∀ i : Fin s, ∃ g : Fin (n i) ↪ Fin (L (f i)),
      ∀ l : Fin (n i), C.Adj ⟨f i, 0⟩ ⟨f i, (g l).succ⟩ := by
    intro i
    set S := Finset.univ.filter (fun l : Fin (L (f i)) => C.Adj ⟨f i, 0⟩ ⟨f i, l.succ⟩)
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨⟨fun l => (eS ⟨l.val, lt_of_lt_of_le l.isLt (hcard i)⟩).1, ?_⟩, ?_⟩
    · intro l₁ l₂ h
      have h1 : eS ⟨l₁.val, lt_of_lt_of_le l₁.isLt (hcard i)⟩ =
          eS ⟨l₂.val, lt_of_lt_of_le l₂.isLt (hcard i)⟩ := Subtype.ext h
      have h2 := eS.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · intro l
      have hmem := (eS ⟨l.val, lt_of_lt_of_le l.isLt (hcard i)⟩).2
      exact (Finset.mem_filter.mp hmem).2
  choose g hg_adj using hg
  let φ : (Σ i : Fin s, Fin (n i + 1)) → (Σ idx : Fin K, Fin (L idx + 1)) := fun u =>
    if h0 : u.2.val = 0 then ⟨f u.1, 0⟩
    else ⟨f u.1, (g u.1 ⟨u.2.val - 1, by omega⟩).succ⟩
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    rcases u with ⟨i, ui⟩
    rcases v with ⟨j, vj⟩
    have hfij : f i = f j := by
      have := congrArg Sigma.fst huv
      dsimp only [φ] at this
      split_ifs at this <;> exact this
    have hij : i = j := hfinj hfij
    subst hij
    apply congrArg (Sigma.mk i)
    dsimp only [φ] at huv
    by_cases hui : ui.val = 0 <;> by_cases hvj : vj.val = 0
    · exact Fin.ext (by omega)
    · simp only [hui, hvj, ↓reduceDIte] at huv
      have h2 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.2.val) huv
      simp at h2
    · simp only [hui, hvj, ↓reduceDIte] at huv
      have h2 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.2.val) huv
      simp at h2
    · simp only [hui, hvj, ↓reduceDIte] at huv
      have h2 : (g i ⟨ui.val - 1, by omega⟩).succ = (g i ⟨vj.val - 1, by omega⟩).succ :=
        eq_of_heq (Sigma.ext_iff.mp huv).2
      have h3 := (g i).injective (Fin.succ_injective _ h2)
      have h4 := congrArg Fin.val h3
      simp at h4
      exact Fin.ext (by omega)
  have hφ_hom : ∀ {u v}, (starForest s n).Adj u v → C.Adj (φ u) (φ v) := by
    intro u v hadj
    rw [starForest_adj] at hadj
    rcases hadj with ⟨hne, h1, h0 | h0⟩
    · rcases u with ⟨i, ui⟩
      rcases v with ⟨j, vj⟩
      simp only at h1 h0
      subst h1
      have hv0 : vj.val ≠ 0 := fun hv => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
      dsimp only [φ]
      simp only [h0, hv0, ↓reduceDIte]
      exact hg_adj i ⟨vj.val - 1, by omega⟩
    · rcases u with ⟨i, ui⟩
      rcases v with ⟨j, vj⟩
      simp only at h1 h0
      subst h1
      have hu0 : ui.val ≠ 0 := fun hu => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
      dsimp only [φ]
      simp only [hu0, h0, ↓reduceDIte]
      exact (hg_adj i ⟨ui.val - 1, by omega⟩).symm
  exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩

/-- The star forest `H0 = ⊔_{k=2}^{s+t} K_{1, ℓ_k}` arrows `(F(s, n), F(t, m))`. -/
theorem starForest_arrows_host (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) :
    Arrows (starForest (s + t - 1) (fun idx => ell s t n m (idx.val + 2)))
      (starForest s n) (starForest t m) := by
  classical
  let K := s + t - 1
  let L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  let H0 := starForest K L
  intro R hRF
  let redLeaves : (idx : Fin K) → Finset (Fin (L idx)) := fun idx =>
    Finset.univ.filter (fun l : Fin (L idx) => R.Adj ⟨idx, 0⟩ ⟨idx, l.succ⟩)
  let blueLeaves : (idx : Fin K) → Finset (Fin (L idx)) := fun idx =>
    Finset.univ.filter (fun l : Fin (L idx) => (H0 \ R).Adj ⟨idx, 0⟩ ⟨idx, l.succ⟩)
  have hsum : ∀ idx : Fin K, (redLeaves idx).card + (blueLeaves idx).card = L idx := by
    intro idx
    have hdisj : Disjoint (redLeaves idx) (blueLeaves idx) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2
    have hunion : redLeaves idx ∪ blueLeaves idx = Finset.univ := by
      ext l
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        redLeaves, blueLeaves]
      by_cases hr : R.Adj ⟨idx, 0⟩ ⟨idx, l.succ⟩
      · exact Or.inl hr
      · exact Or.inr ⟨starForest_adj_center_leaf idx l, hr⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let A : Fin s → Finset (Fin K) := fun i =>
    Finset.univ.filter (fun idx : Fin K => n i ≤ (redLeaves idx).card)
  let B : Fin t → Finset (Fin K) := fun j =>
    Finset.univ.filter (fun idx : Fin K => m j ≤ (blueLeaves idx).card)
  by_cases hA : ∀ i : Fin s, i.val + 1 ≤ (A i).card
  · left
    obtain ⟨f, hfinj, hfmem⟩ := exists_inj_mem_of_card_ge A hA
    exact starForest_isContained_of_inj (C := R) f hfinj (fun i => (Finset.mem_filter.mp (hfmem i)).2)
  · by_cases hB : ∀ j : Fin t, j.val + 1 ≤ (B j).card
    · right
      obtain ⟨f, hfinj, hfmem⟩ := exists_inj_mem_of_card_ge B hB
      exact starForest_isContained_of_inj (C := H0 \ R) f hfinj (fun j => (Finset.mem_filter.mp (hfmem j)).2)
    · exfalso
      push Not at hA hB
      obtain ⟨i, hi⟩ := hA
      obtain ⟨j, hj⟩ := hB
      let I : Finset (Fin K) :=
        Finset.univ.filter (fun idx : Fin K => idx.val < i.val + j.val + 1)
      have hIcard : I.card = i.val + j.val + 1 := by
        have hlt : i.val + j.val + 1 ≤ K := by omega
        let emb : Fin (i.val + j.val + 1) ↪ Fin K :=
          ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hlt⟩, fun x y h => by
            have := congrArg Fin.val h
            exact Fin.ext this⟩
        have hbij : I = (Finset.univ : Finset (Fin (i.val + j.val + 1))).map emb := by
          ext idx
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hidx
            exact ⟨⟨idx.val, hidx⟩, rfl⟩
          · rintro ⟨x, rfl⟩
            exact x.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hIsub : I ⊆ A i ∪ B j := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx
        have hle : idx.val + 2 ≤ (i.val + 1) + (j.val + 1) := by omega
        have hell : n i + m j - 1 ≤ L idx := ell_ge_of_le_add hn hm (by omega) i j hle
        have hs' := hsum idx
        rw [Finset.mem_union]
        by_cases hr : n i ≤ (redLeaves idx).card
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hcard_le := Finset.card_le_card hIsub
      have hunion_le := Finset.card_union_le (A i) (B j)
      omega

/-- The star-forest construction realizes the target edge count on a finite host. -/
theorem exists_host_arrows_card_eq (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
      Arrows H (starForest s n) (starForest t m) ∧ H.edgeSet.ncard = targetL s t n m 0 := by
  classical
  set K := s + t - 1
  set L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  set H0 := starForest K L
  let V0 := Σ idx : Fin K, Fin (L idx + 1)
  let N := Fintype.card V0
  let e : V0 ≃ Fin N := Fintype.equivFin V0
  let H : SimpleGraph (Fin N) := H0.comap e.symm
  have hIso : H ≃g H0 :=
    { toEquiv := e.symm
      map_rel_iff' := fun {a b} => Iff.rfl }
  have hArrows : Arrows H (starForest s n) (starForest t m) := by
    intro R hRH
    let R0 : SimpleGraph V0 := R.comap e
    have hR0 : R0 ≤ H0 := by
      intro u v huv
      have h1 : H.Adj (e u) (e v) := hRH huv
      simpa [H] using h1
    rcases starForest_arrows_host s t hs ht n m hn hm R0 hR0 with h1 | h2
    · left
      obtain ⟨c⟩ := h1
      let f : R0.Copy R := ⟨⟨e, fun {u v} h => h⟩, e.injective⟩
      exact ⟨f.comp c⟩
    · right
      obtain ⟨c⟩ := h2
      let f : (H0 \ R0).Copy (H \ R) := ⟨⟨e, fun {u v} h => ⟨by simpa [H] using h.1, h.2⟩⟩, e.injective⟩
      exact ⟨f.comp c⟩
  have hEdges : H.edgeSet.ncard = targetL s t n m 0 := by
    have h1 : H.edgeSet.ncard = H0.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr hIso.mapEdgeSet
    rw [h1, starForest_edgeSet_ncard]
    unfold targetL
    have hsum : ∑ idx : Fin K, ell s t n m (idx.val + 2) =
        ∑ k ∈ Finset.Icc 2 (s + t), ell s t n m k := by
      refine Finset.sum_nbij (fun idx : Fin K => idx.val + 2) ?_ ?_ ?_ ?_
      · intro idx _; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; exact Fin.ext (by dsimp at h; omega)
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨⟨k - 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
      · intro _ _; rfl
    simpa [L] using hsum
  exact ⟨N, H, hArrows, hEdges⟩

/-- Any two star forests admit a finite arrowing host. -/
lemma exists_host_arrows (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F (starForest s n) (starForest t m) := by
  obtain ⟨N, H, hArr, _⟩ := exists_host_arrows_card_eq s t hs ht n m hn hm
  exact ⟨N, H, hArr⟩

/-- **Universal Upper Bound for Erdős Problem #561** (Burr et al. 1978):
For all $s, t \ge 1$ and antitone positive star sizes,
$\hat{R}(F(s, n), F(t, m)) \le \sum_{k=2}^{s+t} \ell_k(n, m)$. -/
theorem erdos_561_upper_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) :
    sizeRamsey (starForest s n) (starForest t m) ≤ targetL s t n m 0 := by
  obtain ⟨N, H, hArr, hcard⟩ := exists_host_arrows_card_eq s t hs ht n m hn hm
  exact (sizeRamsey_le_of_arrows H hArr).trans_eq hcard

end Erdos561
