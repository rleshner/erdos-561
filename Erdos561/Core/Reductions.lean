module

public import Erdos561.Core.UpperBound

@[expose] public section

/-!
# Structural Reductions for Erdős Problem #561

This file develops the `d`-shifted simultaneous Ramsey framework `SimArrows G s t n m d`,
proving:
1. Symmetry of `Arrows`.
2. Red and blue vertex-deletion lemmas (`arrows_deleteVertexEdges_left/right`) and
   closure of `SimArrows` under vertex deletion (`simArrows_deleteVertexEdges`).
3. Matching-deletion lemmas (`arrows_deleteMatching_left`) and the exact target shift
   `targetL_pred_left`.
4. The `(α, β)`-edge-coloring obstruction (`not_arrows_of_hasABColoring`).
5. The master reverse-induction reduction (`simArrows_edge_lower_bound`) reducing any
   lower-bound proof to graphs with `Δ(G) ≤ ℓ_{d+2} - 1`.
-/

namespace Erdos561

open SimpleGraph Finset

/-- Drop the first `a` entries of a sequence `n : Fin s → ℕ`. -/
def tailSeq {s : ℕ} (n : Fin s → ℕ) (a : ℕ) : Fin (s - a) → ℕ :=
  fun i => n ⟨i.val + a, by omega⟩

lemma tailSeq_antitone {s : ℕ} {n : Fin s → ℕ} (hn : Antitone n) (a : ℕ) :
    Antitone (tailSeq n a) := by
  intro i j hij
  exact hn (show (⟨i.val + a, by omega⟩ : Fin s) ≤ ⟨j.val + a, by omega⟩ from
    by show i.val + a ≤ j.val + a; omega)

lemma tailSeq_pos {s : ℕ} {n : Fin s → ℕ} (hn1 : ∀ i, 1 ≤ n i) (a : ℕ) :
    ∀ i, 1 ≤ tailSeq n a i := fun i => hn1 ⟨i.val + a, by omega⟩

/-- The `d`-shifted simultaneous Ramsey relation $R_d(G; n, m)$:
for every split $a + b = d$ with $a < s$ and $b < t$,
$G \to (F(s - a, n^{(a)}), F(t - b, m^{(b)}))$. -/
def SimArrows {V : Type*} (G : SimpleGraph V) (s t : ℕ)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : Prop :=
  ∀ a b : ℕ, a + b = d → a < s → b < t →
    Arrows G (starForest (s - a) (tailSeq n a)) (starForest (t - b) (tailSeq m b))

/-- Symmetry of the arrowing relation `Arrows`. -/
lemma arrows_symm {V α β : Type*} {F : SimpleGraph V} {G : SimpleGraph α} {H : SimpleGraph β}
    (h : Arrows F G H) : Arrows F H G := by
  intro R sub
  rcases h (F \ R) sdiff_le with red | blue
  · exact Or.inr red
  · exact Or.inl (sdiff_sdiff_eq_self sub ▸ blue)

/-- Isomorphism between `starForest s n` and `starForest (s - 0) (tailSeq n 0)`. -/
def starForest_tailSeq_zero {s : ℕ} (n : Fin s → ℕ) :
    starForest s n ≃g starForest (s - 0) (tailSeq n 0) where
  toFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by simpa [tailSeq] using u.2.isLt⟩⟩
  invFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by simpa [tailSeq] using u.2.isLt⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))

/-- `SimArrows` at `d = 0` is equivalent to `Arrows G (starForest s n) (starForest t m)`. -/
lemma simArrows_zero_iff {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (n : Fin s → ℕ) (m : Fin t → ℕ) :
    SimArrows G s t n m 0 ↔ Arrows G (starForest s n) (starForest t m) := by
  constructor
  · intro h
    have h0 := h 0 0 rfl (by omega) (by omega)
    intro R hRG
    rcases h0 R hRG with h1 | h2
    · left
      obtain ⟨c⟩ := h1
      exact ⟨c.comp (starForest_tailSeq_zero n).toCopy⟩
    · right
      obtain ⟨c⟩ := h2
      exact ⟨c.comp (starForest_tailSeq_zero m).toCopy⟩
  · intro h a b hab ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    intro R hRG
    rcases h R hRG with h1 | h2
    · left
      obtain ⟨c⟩ := h1
      exact ⟨c.comp (starForest_tailSeq_zero n).symm.toCopy⟩
    · right
      obtain ⟨c⟩ := h2
      exact ⟨c.comp (starForest_tailSeq_zero m).symm.toCopy⟩

/-! ### Vertex-Incident Edge Deletion -/

/-- Delete all edges incident to vertex `v`, keeping the same vertex type `V`. -/
def deleteVertexEdges {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ => G.loopless.irrefl _ h⟩

lemma deleteVertexEdges_le {V : Type*} (G : SimpleGraph V) (v : V) :
    deleteVertexEdges G v ≤ G := fun _ _ h => h.1

lemma edgeSet_ncard_eq_degree_add_deleteVertexEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard = G.degree v + (deleteVertexEdges G v).edgeSet.ncard := by
  classical
  have same : deleteVertexEdges G v = G.deleteIncidenceSet v := by
    ext x y
    exact deleteIncidenceSet_adj.symm
  rw [same, ← G.coe_edgeFinset, ← (G.deleteIncidenceSet v).coe_edgeFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset, card_edgeFinset_deleteIncidenceSet]
  have bounded := G.degree_le_card_edgeFinset v
  omega

/-- **Red Vertex Deletion Lemma**: deleting all edges incident to any vertex `v` reduces
`F(s, n)` to `F(s - 1, tailSeq n 1)` while preserving `H`. -/
lemma arrows_deleteVertexEdges_left {V α : Type*} {G : SimpleGraph V} {H : SimpleGraph α}
    {s : ℕ} (hs : 2 ≤ s) {n : Fin s → ℕ} (hn : Antitone n)
    (hG : Arrows G (starForest s n) H) (v : V) :
    Arrows (deleteVertexEdges G v) (starForest (s - 1) (tailSeq n 1)) H := by
  classical
  intro R' hR'
  let R : SimpleGraph V := R' ⊔ (G \ deleteVertexEdges G v)
  have hRle : R ≤ G := sup_le (le_trans hR' (deleteVertexEdges_le G v)) sdiff_le
  have hdiff : G \ R = deleteVertexEdges G v \ R' := by
    ext x y
    simp only [sdiff_adj, sup_adj, R, deleteVertexEdges]
    constructor
    · rintro ⟨hxy, hnot⟩
      have hx : x ≠ v := by
        intro rfl; exact hnot (Or.inr ⟨hxy, fun h => h.2.1 rfl⟩)
      have hy : y ≠ v := by
        intro rfl; exact hnot (Or.inr ⟨hxy, fun h => h.2.2 rfl⟩)
      exact ⟨⟨hxy, hx, hy⟩, fun h => hnot (Or.inl h)⟩
    · rintro ⟨⟨hxy, hx, hy⟩, hnot⟩
      refine ⟨hxy, ?_⟩
      rintro (h1 | ⟨_, h2⟩)
      · exact hnot h1
      · exact h2 ⟨hxy, hx, hy⟩
  rcases hG R hRle with h1 | hH
  · left
    obtain ⟨c⟩ := h1
    have hcomp : ∃ i₀ : Fin s, ∀ (i : Fin s) (l : Fin (n i + 1)), i ≠ i₀ → c ⟨i, l⟩ ≠ v := by
      by_cases hex : ∃ u : Σ i : Fin s, Fin (n i + 1), c u = v
      · obtain ⟨u, hu⟩ := hex
        refine ⟨u.1, fun i l hi hEq => hi ?_⟩
        have hEq' : (⟨i, l⟩ : Σ i : Fin s, Fin (n i + 1)) = u := c.injective (hEq.trans hu.symm)
        exact congrArg Sigma.fst hEq'
      · push Not at hex
        exact ⟨⟨0, by omega⟩, fun i l _ => hex ⟨i, l⟩⟩
    obtain ⟨i₀, hi₀⟩ := hcomp
    let idxMap : Fin (s - 1) → Fin s := fun j =>
      if h : j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hidx_inj : Function.Injective idxMap := by
      intro j₁ j₂ h
      dsimp only [idxMap] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    have hidx_ne : ∀ j : Fin (s - 1), idxMap j ≠ i₀ := by
      intro j h
      dsimp only [idxMap] at h
      split_ifs at h with h1
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    have hidx_le : ∀ j : Fin (s - 1), tailSeq n 1 j ≤ n (idxMap j) := by
      intro j
      apply hn
      show (idxMap j).val ≤ j.val + 1
      dsimp only [idxMap]
      split_ifs <;> simp
    let φ : (Σ j : Fin (s - 1), Fin (tailSeq n 1 j + 1)) → V := fun u =>
      c ⟨idxMap u.1, ⟨u.2.val, by have := hidx_le u.1; omega⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro u w h
      have hc := c.injective h
      rcases u with ⟨j₁, l₁⟩; rcases w with ⟨j₂, l₂⟩
      have hj : j₁ = j₂ := hidx_inj (congrArg Sigma.fst hc)
      subst hj
      have hl : l₁.val = l₂.val := congrArg (fun x => x.2.val) hc
      exact congrArg (Sigma.mk j₁) (Fin.ext hl)
    have hφ_hom : ∀ {u w}, (starForest (s - 1) (tailSeq n 1)).Adj u w → R'.Adj (φ u) (φ w) := by
      intro u w huw
      have hadj_sf : (starForest s n).Adj
          ⟨idxMap u.1, ⟨u.2.val, by have := hidx_le u.1; omega⟩⟩
          ⟨idxMap w.1, ⟨w.2.val, by have := hidx_le w.1; omega⟩⟩ := by
        rw [starForest_adj] at huw ⊢
        refine ⟨?_, ?_, huw.2.2⟩
        · intro heq
          apply huw.1
          rcases u with ⟨j₁, l₁⟩; rcases w with ⟨j₂, l₂⟩
          have hj : j₁ = j₂ := hidx_inj (congrArg Sigma.fst heq)
          subst hj
          exact congrArg (Sigma.mk j₁) (Fin.ext (congrArg (fun x => x.2.val) heq))
        · exact congrArg idxMap huw.2.1
      have hadjR : R.Adj (φ u) (φ w) := c.toHom.map_rel hadj_sf
      rcases hadjR with h1 | ⟨hG', hnotdel⟩
      · exact h1
      · exfalso
        apply hnotdel
        exact ⟨hG', hi₀ (idxMap u.1) _ (hidx_ne u.1), hi₀ (idxMap w.1) _ (hidx_ne w.1)⟩
    exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
  · right
    rwa [← hdiff]

/-- **Blue Vertex Deletion Lemma**: symmetric to `arrows_deleteVertexEdges_left`. -/
lemma arrows_deleteVertexEdges_right {V α : Type*} {G : SimpleGraph V} {H : SimpleGraph α}
    {t : ℕ} (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : Antitone m)
    (hG : Arrows G H (starForest t m)) (v : V) :
    Arrows (deleteVertexEdges G v) H (starForest (t - 1) (tailSeq m 1)) :=
  arrows_symm (arrows_deleteVertexEdges_left ht hm (arrows_symm hG) v)

/-- Helper: `tailSeq (tailSeq n a) 1` is isomorphic to `tailSeq n (a + 1)`. -/
def starForest_tailSeq_succ {s : ℕ} (n : Fin s → ℕ) (a : ℕ) :
    starForest (s - a - 1) (tailSeq (tailSeq n a) 1) ≃g
      starForest (s - (a + 1)) (tailSeq n (a + 1)) where
  toFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by
      have h := u.2.isLt
      simp only [tailSeq] at h ⊢
      have hidx : (⟨u.1.val + 1 + a, by omega⟩ : Fin s) = ⟨u.1.val + (a + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [← hidx]⟩⟩
  invFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by
      have h := u.2.isLt
      simp only [tailSeq] at h ⊢
      have hidx : (⟨u.1.val + 1 + a, by omega⟩ : Fin s) = ⟨u.1.val + (a + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))

/-- **Vertex Deletion Closure of `SimArrows`**:
If $R_d(G; n, m)$ holds, then $R_{d+1}(G - v; n, m)$ holds for every vertex $v$. -/
theorem simArrows_deleteVertexEdges {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hn : Antitone n) (hm : Antitone m)
    {d : ℕ} (hG : SimArrows G s t n m d) (v : V) :
    SimArrows (deleteVertexEdges G v) s t n m (d + 1) := by
  intro a b hab ha hb
  by_cases ha0 : 1 ≤ a
  · have hprev := hG (a - 1) b (by omega) (by omega) hb
    have hdel := arrows_deleteVertexEdges_left (by omega) (tailSeq_antitone hn (a - 1)) hprev v
    intro R hR
    rcases hdel R hR with h1 | hH
    · left
      obtain ⟨c⟩ := h1
      have heq : a - 1 + 1 = a := by omega
      have hiso := starForest_tailSeq_succ n (a - 1)
      exact ⟨c.comp (heq ▸ hiso.symm.toCopy)⟩
    · right; exact hH
  · have hb0 : 1 ≤ b := by omega
    have hprev := hG a (b - 1) (by omega) ha (by omega)
    have hdel := arrows_deleteVertexEdges_right (by omega) (tailSeq_antitone hm (b - 1)) hprev v
    intro R hR
    rcases hdel R hR with hH | h2
    · left; exact hH
    · right
      obtain ⟨c⟩ := h2
      have heq : b - 1 + 1 = b := by omega
      have hiso := starForest_tailSeq_succ m (b - 1)
      exact ⟨c.comp (heq ▸ hiso.symm.toCopy)⟩

/-! ### Matching Deletion -/

lemma starForest_edgeSet_ncard_le {N s : ℕ} {R : SimpleGraph (Fin N)}
    {n : Fin s → ℕ} (h : (starForest s n).IsContained R) :
    (∑ i : Fin s, n i) ≤ R.edgeSet.ncard := by
  obtain ⟨copy⟩ := h
  rw [← starForest_edgeSet_ncard, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective copy.mapEdgeSet copy.mapEdgeSet.injective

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

/-- **Red Matching Deletion Lemma**: removing a matching `M ≤ G` decrements every star size
in `F(s, n)` by 1 while preserving `H`. -/
lemma arrows_deleteMatching_left {V α : Type*} [Fintype V]
    {G M : SimpleGraph V} [DecidableRel M.Adj] {H : SimpleGraph α}
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1)
    {s : ℕ} {n : Fin s → ℕ} (_hn2 : ∀ i, 2 ≤ n i)
    (hG : Arrows G (starForest s n) H) :
    Arrows (G \ M) (starForest s (fun i => n i - 1)) H := by
  classical
  intro R' hR'
  let R : SimpleGraph V := R' ⊔ M
  have hRle : R ≤ G := sup_le (le_trans hR' sdiff_le) hMG
  have hdiff : G \ R = (G \ M) \ R' := by
    ext x y
    simp only [sdiff_adj, sup_adj, R]
    tauto
  rcases hG R hRle with h1 | hH
  · left
    obtain ⟨c⟩ := h1
    have hleaves : ∀ i : Fin s, ∃ g : Fin (n i - 1) ↪ Fin (n i),
        ∀ l : Fin (n i - 1), R'.Adj (c ⟨i, 0⟩) (c ⟨i, (g l).succ⟩) := by
      intro i
      let S : Finset (Fin (n i)) :=
        Finset.univ.filter (fun l : Fin (n i) => R'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      let Bad : Finset (Fin (n i)) :=
        Finset.univ.filter (fun l : Fin (n i) => M.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      have hBad_card : Bad.card ≤ 1 := by
        have hinj : Set.InjOn (fun l : Fin (n i) => c ⟨i, l.succ⟩) (Bad : Set (Fin (n i))) := by
          intro l₁ _ l₂ _ h
          have hc := c.injective h
          have h2 : l₁.succ = l₂.succ := eq_of_heq (Sigma.ext_iff.mp hc).2
          exact Fin.succ_injective _ h2
        have hsub : Bad.image (fun l : Fin (n i) => c ⟨i, l.succ⟩) ⊆ M.neighborFinset (c ⟨i, 0⟩) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          rw [mem_neighborFinset]
          exact (Finset.mem_filter.mp hl).2
        calc Bad.card = (Bad.image (fun l : Fin (n i) => c ⟨i, l.succ⟩)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (M.neighborFinset (c ⟨i, 0⟩)).card := Finset.card_le_card hsub
          _ = M.degree (c ⟨i, 0⟩) := rfl
          _ ≤ 1 := hM (c ⟨i, 0⟩)
      have hunion : S ∪ Bad = Finset.univ := by
        ext l
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, Bad]
        exact c.toHom.map_rel (starForest_adj_center_leaf i l)
      have hScard : n i - 1 ≤ S.card := by
        have h1 : n i = (S ∪ Bad).card := by rw [hunion, Finset.card_univ, Fintype.card_fin]
        have h2 := Finset.card_union_le S Bad
        omega
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
      refine ⟨⟨fun l => (eS ⟨l.val, lt_of_lt_of_le l.isLt hScard⟩).1, ?_⟩, ?_⟩
      · intro l₁ l₂ h
        have h1 : eS ⟨l₁.val, lt_of_lt_of_le l₁.isLt hScard⟩ =
            eS ⟨l₂.val, lt_of_lt_of_le l₂.isLt hScard⟩ := Subtype.ext h
        exact Fin.ext (by simpa using congrArg Fin.val (eS.injective h1))
      · intro l
        exact (Finset.mem_filter.mp (eS ⟨l.val, lt_of_lt_of_le l.isLt hScard⟩).2).2
    choose g hg using hleaves
    let φ : (Σ i : Fin s, Fin (n i - 1 + 1)) → V := fun u =>
      if h0 : u.2.val = 0 then c ⟨u.1, 0⟩
      else c ⟨u.1, (g u.1 ⟨u.2.val - 1, by have := u.2.isLt; omega⟩).succ⟩
    have hφ_inj : Function.Injective φ := by
      intro u w h
      rcases u with ⟨i, ui⟩; rcases w with ⟨j, wj⟩
      have hui_lt := ui.isLt; have hwj_lt := wj.isLt
      dsimp only [φ] at h
      by_cases hu : ui.val = 0 <;> by_cases hw : wj.val = 0
      · simp only [hu, hw, ↓reduceDIte] at h
        have hc := c.injective h
        have hij : i = j := congrArg Sigma.fst hc
        subst hij
        exact congrArg (Sigma.mk i) (Fin.ext (by omega))
      · simp only [hu, hw, ↓reduceDIte] at h
        have hc := c.injective h
        have h2 := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) hc
        simp at h2
      · simp only [hu, hw, ↓reduceDIte] at h
        have hc := c.injective h
        have h2 := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) hc
        simp at h2
      · simp only [hu, hw, ↓reduceDIte] at h
        have hc := c.injective h
        have hij : i = j := congrArg Sigma.fst hc
        subst hij
        have h2 : (g i ⟨ui.val - 1, by omega⟩).succ = (g i ⟨wj.val - 1, by omega⟩).succ :=
          eq_of_heq (Sigma.ext_iff.mp hc).2
        have h3 := congrArg Fin.val ((g i).injective (Fin.succ_injective _ h2))
        simp at h3
        exact congrArg (Sigma.mk i) (Fin.ext (by omega))
    have hφ_hom : ∀ {u w}, (starForest s (fun i => n i - 1)).Adj u w → R'.Adj (φ u) (φ w) := by
      intro u w huw
      rw [starForest_adj] at huw
      rcases huw with ⟨hne, h1, h0 | h0⟩
      · rcases u with ⟨i, ui⟩; rcases w with ⟨j, wj⟩
        simp only at h1 h0; subst h1
        have hw0 : wj.val ≠ 0 := fun hw => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
        dsimp only [φ]
        simp only [h0, hw0, ↓reduceDIte]
        exact hg i ⟨wj.val - 1, by omega⟩
      · rcases u with ⟨i, ui⟩; rcases w with ⟨j, wj⟩
        simp only at h1 h0; subst h1
        have hu0 : ui.val ≠ 0 := fun hu => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
        dsimp only [φ]
        simp only [hu0, h0, ↓reduceDIte]
        exact (hg i ⟨ui.val - 1, by omega⟩).symm
    exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
  · right
    rwa [← hdiff]

/-- Decrementing all `n i` by 1 reduces `targetL s t n m d` by exactly `s + t - 1 - d`. -/
lemma targetL_pred_left {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hn2 : ∀ i, 2 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    {d : ℕ} (hd : d + 2 ≤ s + t) :
    targetL s t (fun i => n i - 1) m d + (s + t - 1 - d) = targetL s t n m d := by
  unfold targetL
  have hterm : ∀ k ∈ Finset.Icc (d + 2) (s + t),
      ell s t (fun i => n i - 1) m k + 1 = ell s t n m k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := fun i => n i - 1) (m := m) (by omega) hk.2
      rw [heq]
      have hle := le_ell_of_add (n := n) (m := m) i j hij
      have := hn2 i; have := hm1 j
      omega
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (by omega) hk.2
      rw [heq]
      have hle := le_ell_of_add (n := fun i => n i - 1) (m := m) i j hij
      have := hn2 i; have := hm1 j
      omega
  calc ∑ k ∈ Finset.Icc (d + 2) (s + t), ell s t (fun i => n i - 1) m k + (s + t - 1 - d)
      = ∑ k ∈ Finset.Icc (d + 2) (s + t), ell s t (fun i => n i - 1) m k +
          ∑ _k ∈ Finset.Icc (d + 2) (s + t), 1 := by
        simp [Nat.card_Icc]; omega
    _ = ∑ k ∈ Finset.Icc (d + 2) (s + t), (ell s t (fun i => n i - 1) m k + 1) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ k ∈ Finset.Icc (d + 2) (s + t), ell s t n m k := Finset.sum_congr rfl hterm

/-! ### `(α, β)`-Edge-Coloring Obstruction -/

/-- A graph `G` admits an `(α, β)`-edge-coloring if there is a red subgraph `R ≤ G`
with `Δ(R) ≤ α` and `Δ(G \ R) ≤ β`. -/
def HasABColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (α β : ℕ) : Prop :=
  ∃ R : SimpleGraph V, R ≤ G ∧
    (∀ [DecidableRel R.Adj] (v : V), R.degree v ≤ α) ∧
    (∀ [DecidableRel (G \ R).Adj] (v : V), (G \ R).degree v ≤ β)

/-- If a graph `C` has maximum degree `≤ α < n 0`, it cannot contain `starForest s n`. -/
lemma not_isContained_starForest_of_degree_le {V : Type*} [Fintype V]
    {C : SimpleGraph V} [DecidableRel C.Adj]
    {s : ℕ} (hs : 1 ≤ s) {n : Fin s → ℕ} {α : ℕ}
    (hdeg : ∀ v : V, C.degree v ≤ α) (hα : α < n ⟨0, by omega⟩) :
    ¬ (starForest s n).IsContained C := by
  classical
  rintro ⟨c⟩
  let i0 : Fin s := ⟨0, by omega⟩
  have hsub : (Finset.univ : Finset (Fin (n i0))).image (fun l : Fin (n i0) => c ⟨i0, l.succ⟩) ⊆
      C.neighborFinset (c ⟨i0, 0⟩) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
    rw [mem_neighborFinset]
    exact c.toHom.map_rel (starForest_adj_center_leaf i0 l)
  have hinj : Function.Injective (fun l : Fin (n i0) => c ⟨i0, l.succ⟩) := by
    intro l₁ l₂ h
    have hc := c.injective h
    exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp hc).2)
  have hcard : n ⟨0, by omega⟩ ≤ C.degree (c ⟨i0, 0⟩) := by
    calc n ⟨0, by omega⟩ = (Finset.univ : Finset (Fin (n i0))).card := by simp [i0]
      _ = ((Finset.univ : Finset (Fin (n i0))).image (fun l : Fin (n i0) => c ⟨i0, l.succ⟩)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (C.neighborFinset (c ⟨i0, 0⟩)).card := Finset.card_le_card hsub
      _ = C.degree (c ⟨i0, 0⟩) := rfl
  have := hdeg (c ⟨i0, 0⟩)
  omega

/-- An `(α, β)`-edge-coloring defeats `Arrows G (starForest s n) (starForest t m)`
whenever `α < n 0` and `β < m 0`. -/
lemma not_arrows_of_hasABColoring {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ} {α β : ℕ}
    (hcol : HasABColoring G α β) (hα : α < n ⟨0, by omega⟩) (hβ : β < m ⟨0, by omega⟩) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  classical
  intro hArr
  rcases hcol with ⟨R, hRG, hR, hB⟩
  rcases hArr R hRG with h1 | h2
  · exact not_isContained_starForest_of_degree_le hs hR hα h1
  · exact not_isContained_starForest_of_degree_le ht hB hβ h2

/-! ### Master Reverse-Induction Reduction for `SimArrows` -/

/-- **Master Induction Theorem**: To prove `targetL s t n m d ≤ G.edgeSet.ncard` for all
`d ≤ s + t - 2` and all `G` satisfying `SimArrows G s t n m d`, it suffices to prove it
for graphs with `Δ(G) ≤ ell s t n m (d + 2) - 1`. -/
theorem simArrows_edge_lower_bound {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hn : Antitone n) (hm : Antitone m)
    (hlowdeg : ∀ (d : ℕ), d ≤ s + t - 2 →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        SimArrows G s t n m d →
        (∀ v : Fin N, G.degree v < ell s t n m (d + 2)) →
        targetL s t n m d ≤ G.edgeSet.ncard) :
    ∀ (d : ℕ), d ≤ s + t - 2 →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        SimArrows G s t n m d → targetL s t n m d ≤ G.edgeSet.ncard := by
  classical
  suffices hrev : ∀ (r : ℕ) (d : ℕ), d + r = s + t - 2 →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        SimArrows G s t n m d → targetL s t n m d ≤ G.edgeSet.ncard by
    intro d hd N G hG
    exact hrev (s + t - 2 - d) d (by omega) N G hG
  intro r
  induction r with
  | zero =>
    intro d hd N G hG
    by_cases hdeg : ∃ v : Fin N, ell s t n m (d + 2) ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      have he : G.edgeSet.ncard = G.degree v + (deleteVertexEdges G v).edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have htL : targetL s t n m d = ell s t n m (d + 2) := by
        unfold targetL
        have h1 : d + 2 = s + t := by omega
        rw [h1, Finset.Icc_self, Finset.sum_singleton]
      omega
    · push Not at hdeg
      exact hlowdeg d (by omega) N G hG hdeg
  | succ r ih =>
    intro d hd N G hG
    by_cases hdeg : ∃ v : Fin N, ell s t n m (d + 2) ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      have hdel : SimArrows (deleteVertexEdges G v) s t n m (d + 1) :=
        simArrows_deleteVertexEdges hn hm hG v
      have hih : targetL s t n m (d + 1) ≤ (deleteVertexEdges G v).edgeSet.ncard :=
        ih (d + 1) (by omega) N (deleteVertexEdges G v) hdel
      have he : G.edgeSet.ncard = G.degree v + (deleteVertexEdges G v).edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have htL : targetL s t n m d = ell s t n m (d + 2) + targetL s t n m (d + 1) :=
        targetL_succ (by omega)
      omega
    · push Not at hdeg
      exact hlowdeg d (by omega) N G hG hdeg

end Erdos561
