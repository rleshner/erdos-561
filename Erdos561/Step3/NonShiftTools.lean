module

public import Erdos561.Engine.IteratedLovasz

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Excess star-size sum `S_a := ∑ i, (a[i] - 1)` of a list `a : List ℕ`. -/
def excessSum (a : List ℕ) : ℕ :=
  ∑ i : Fin a.length, (a[i] - 1)

/-- For any ValidSeq `a'`, `(U - 1) * countGe a' U ≤ excessSum a'` whenever `2 ≤ U`. -/
lemma mul_countGe_le_excessSum {a' : List ℕ} (_ha' : IsValidSeq a') {U : ℕ} (hU2 : 2 ≤ U) :
    (U - 1) * countGe a' U ≤ excessSum a' := by
  unfold excessSum
  rw [countGe_eq_card_fin]
  set S := Finset.univ.filter (fun i : Fin a'.length => U ≤ a'[i])
  calc (U - 1) * S.card = ∑ _i ∈ S, (U - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (a'[i] - 1) := Finset.sum_le_sum (fun i hi => by
        have := (Finset.mem_filter.mp hi).2; omega)
    _ ≤ ∑ i : Fin a'.length, (a'[i] - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)

/-- Number of edges of `H` having at least one endpoint in `K`. -/
noncomputable def bdryEdgeCount {N : ℕ} (H : SimpleGraph (Fin N)) (K : Finset (Fin N)) : ℕ :=
  (H.edgeFinset.filter (fun e => ∃ v ∈ K, v ∈ e)).card

lemma deleteVertsEdges_insert_left {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (U : Finset (Fin N)) :
    deleteVertsEdges G (insert v U) = deleteVertsEdges (deleteVertexEdges G v) U := by
  ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto

lemma deleteVertsEdges_empty {N : ℕ} (G : SimpleGraph (Fin N)) :
    deleteVertsEdges G ∅ = G := by
  ext x y; simp [deleteVertsEdges]

/-! ### 1. Greedy Degree Peeling & Boundary-Free Star-Cover -/

/-- Greedily peel up to `p` vertices of degree `≥ d_min` (`1 ≤ d_min`) from `H`. -/
theorem greedy_peel_deg_ge {N : ℕ} (H : SimpleGraph (Fin N)) {d_min : ℕ} (hd : 1 ≤ d_min) (p : ℕ) :
    ∃ U : Finset (Fin N),
      U.card ≤ p ∧
      (∀ u ∈ U, 1 ≤ H.degree u) ∧
      d_min * U.card + (deleteVertsEdges H U).edgeSet.ncard ≤ H.edgeSet.ncard ∧
      (U.card = p ∨ ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ d_min - 1) := by
  induction p generalizing H with
  | zero => exact ⟨∅, le_rfl, fun _ h => by simp at h, by simp [deleteVertsEdges_empty], Or.inl rfl⟩
  | succ p ih =>
    by_cases hex : ∃ v : Fin N, d_min ≤ H.degree v
    · obtain ⟨v, hv⟩ := hex
      have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
      obtain ⟨U', hU'c, hU'pos, hU'e, hU'end⟩ := ih (deleteVertexEdges H v)
      have hv_not : v ∉ U' := fun hvU => by
        have hpos := hU'pos v hvU
        have h0 : (deleteVertexEdges H v).degree v = 0 := by
          rw [← (deleteVertexEdges H v).card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 rfl
        omega
      refine ⟨insert v U', ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv_not]; omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · omega
        · exact le_trans (hU'pos u hu') (degree_le_of_le (deleteVertexEdges_le H v))
      · rw [Finset.card_insert_of_notMem hv_not, deleteVertsEdges_insert_left]
        have hmul : d_min * (U'.card + 1) = d_min * U'.card + d_min := by rw [Nat.mul_add, mul_one]
        omega
      · rw [Finset.card_insert_of_notMem hv_not, deleteVertsEdges_insert_left]
        rcases hU'end with hcard | hdeg
        · exact Or.inl (by omega)
        · exact Or.inr hdeg
    · push Not at hex
      exact ⟨∅, Nat.zero_le _, fun _ h => by simp at h, by simp [deleteVertsEdges_empty],
        Or.inr (fun v => by rw [deleteVertsEdges_empty]; have := hex v; omega)⟩

/-- Boundary-free star cover: greedy deletion of vertices of degree `≥ 2` leaves `Δ(H - U₂) ≤ 1`
with `2 * U₂.card + e(H - U₂) ≤ e(H)`. -/
theorem exists_starCover_deg_le_one {N : ℕ} (H : SimpleGraph (Fin N)) :
    ∃ U₂ : Finset (Fin N),
      (∀ v : Fin N, (deleteVertsEdges H U₂).degree v ≤ 1) ∧
      2 * U₂.card + (deleteVertsEdges H U₂).edgeSet.ncard ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ m (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤ m →
      ∃ U₂ : Finset (Fin N),
        (∀ v : Fin N, (deleteVertsEdges G U₂).degree v ≤ 1) ∧
        2 * U₂.card + (deleteVertsEdges G U₂).edgeSet.ncard ≤ G.edgeSet.ncard from
    hmain H.edgeSet.ncard H le_rfl
  intro m; induction m with
  | zero =>
    intro G h0
    have hdeg0 : ∀ v : Fin N, G.degree v ≤ 1 := fun v => by
      have := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v; omega
    exact ⟨∅, fun v => by rw [deleteVertsEdges_empty]; exact hdeg0 v, by simp [deleteVertsEdges_empty]⟩
  | succ m ih =>
    intro G hm
    by_cases hdeg : ∃ v : Fin N, 2 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      obtain ⟨U', hU'deg, hU'e⟩ := ih (deleteVertexEdges G v) (by omega)
      refine ⟨insert v U', fun w => by rw [deleteVertsEdges_insert_left]; exact hU'deg w, ?_⟩
      rw [deleteVertsEdges_insert_left]
      have hcard := Finset.card_insert_le v U'
      omega
    · push Not at hdeg
      exact ⟨∅, fun v => by rw [deleteVertsEdges_empty]; have := hdeg v; omega, by simp [deleteVertsEdges_empty]⟩

/-- Any `starForestL b` copy inside a graph whose edges are covered by `E(Ks₂) ∪ Inc(X ∪ U₂) ∪ E(H₂)`
has length `≤ (∑ K ∈ Ks₂, K.card / 2) + X.card + U₂.card + H₂.edgeSet.ncard`. -/
lemma blue_starForest_le_starCover {N : ℕ} {B H₂ : SimpleGraph (Fin N)}
    {Ks₂ : Finset (Finset (Fin N))} {X U₂ : Finset (Fin N)} {b : List ℕ}
    (hb : IsValidSeq b)
    (hB_cov : ∀ x y, B.Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∨ y ∈ U₂ ∨ H₂.Adj x y)
    (c : (starForestL b).Copy B) :
    b.length ≤ (∑ K ∈ Ks₂, K.card / 2) + X.card + U₂.card + H₂.edgeSet.ncard := by
  let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
  let I_U := (Finset.univ \ I_X).filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U₂)
  let I_K := (Finset.univ \ (I_X ∪ I_U)).filter (fun i : Fin b.length =>
    ∃ l : Fin b[i], ∃ K ∈ Ks₂, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  let I_H := Finset.univ \ (I_X ∪ I_U ∪ I_K)
  have hIX : I_X.card ≤ X.card := by
    have hex : ∀ i : {i // i ∈ I_X}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ X := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_X} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_X.card = Fintype.card {i // i ∈ I_X} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ X.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIU : I_U.card ≤ U₂.card := by
    have hex : ∀ i : {i // i ∈ I_U}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ U₂ := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_U} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_U.card = Fintype.card {i // i ∈ I_U} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ U₂.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIK : I_K.card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
    let RK : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    have hsub : I_K ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
      intro i hi; obtain ⟨l, K, hK, hc0, hcl⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l,
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l), K, hK, hc0, hcl⟩
    have h2 := star_absorb_le_half_sum (R_K := RK) c (fun _ _ h => h.2)
    have h1 := Finset.card_le_card hsub
    have h3 : (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
      convert h2
    exact le_trans h1 h3
  have hIH : I_H.card ≤ H₂.edgeSet.ncard := by
    let f : Fin b.length → Sym2 (Fin N) := fun i =>
      let l₀ : Fin b[i] := ⟨0, isValidSeq_pos hb i⟩
      s(c ⟨i, 0⟩, c ⟨i, l₀.succ⟩)
    have hfinj : Function.Injective f := fun i₁ i₂ hEq => by
      dsimp only [f] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact congrArg Sigma.fst (c.injective h0)
      · exact congrArg Sigma.fst (c.injective h0)
    have hsub : I_H.image f ⊆ H₂.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [mem_edgeFinset]
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotU : i ∉ I_U := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotK : i ∉ I_K := fun h => hnot (Finset.mem_union_right _ h)
      let l₀ : Fin b[i] := ⟨0, isValidSeq_pos hb i⟩
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l₀)
      rcases hB_cov _ _ hadj with hK | hxX | hyX | hxU | hyU | hH2
      · exfalso; exact hnotK (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_union.mp h).elim hnotX hnotU⟩, l₀, hK⟩)
      · exfalso; exact hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hxX⟩)
      · exfalso; exact hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hyX⟩)
      · exfalso; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotX⟩, 0, hxU⟩)
      · exfalso; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotX⟩, l₀.succ, hyU⟩)
      · exact hH2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj] at hle
    have heq : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
    omega
  have hcov : (Finset.univ : Finset (Fin b.length)) ⊆ I_X ∪ I_U ∪ I_K ∪ I_H := fun i hi => by
    by_cases h : i ∈ I_X ∪ I_U ∪ I_K
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have hle := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (I_X ∪ I_U ∪ I_K) I_H
  have hu2 := Finset.card_union_le (I_X ∪ I_U) I_K
  have hu3 := Finset.card_union_le I_X I_U
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-! ### 2. Universal `K* + H_R` Edge Bounds (Zero `b*` Loss!) & Vertex Isolation -/

set_option maxHeartbeats 400000 in
/-- **Universal `K* + H_R` Edge Bounds (Zero `b*` Loss!)**:
Given `c : (starForestL a).Copy R` where every edge of `R` lies in `E(Ks₁) ∪ E(K*) ∪ E(H_R)`,
setting `a' := a.drop W₁` (`W₁ := ∑ K ∈ Ks₁, K.card / 2`):
1. `excessSum a' + a'.length ≤ 2 * (K*.card / 2) + H_R.edgeSet.ncard` (ALWAYS!), and
2. If `Δ(H_R) ≤ 1`, then `excessSum a' + 2 * a'.length ≤ K*.card + 2 * H_R.edgeSet.ncard - bdryEdgeCount H_R K*`! -/
theorem red_Kstar_HR_edge_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {K_star : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    (excessSum a' + a'.length ≤ 2 * (K_star.card / 2) + H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard - bdryEdgeCount H_R K_star) := by
  intro W₁ a'
  let RK₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
  let I₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hI₁_le : I₁.card ≤ W₁ := by
    dsimp only [I₁, W₁]; convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
  let I_rem := Finset.univ \ I₁
  have ha'_len : a'.length ≤ I_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₁)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change I_rem.card + I₁.card = a.length at h1
    rw [List.length_drop]; omega
  have hsort_idx_le : ∀ (j : Fin a'.length),
      ((I_rem.sort (· ≤ ·))[j.val]'(by rw [I_rem.length_sort]; omega)).val ≤ W₁ + j.val := by
    intro j; set L := I_rem.sort (· ≤ ·)
    have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
    have hstrict : L.Pairwise (· < ·) := by
      have hP := I_rem.pairwise_sort (· ≤ ·); have hnd := I_rem.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hP ⊢
      intro p q hp hq hpq
      have hne : L[p] ≠ L[q] := fun hEq => by
        have hfin : (⟨p, hp⟩ : Fin L.length) = ⟨q, hq⟩ := List.nodup_iff_injective_getElem.mp hnd hEq
        exact Nat.ne_of_lt hpq (congrArg Fin.val hfin)
      exact lt_of_le_of_ne (hP p q hp hq hpq) hne
    have haux : ∀ (M : List (Fin a.length)), M.Pairwise (· < ·) →
        ∀ k (hk : k < M.length), (M[k]'hk).val + (M.length - 1 - k) ≤ a.length - 1 := by
      intro M; induction M with
      | nil => intro _ _ hk; simp at hk
      | cons x xs ih =>
        intro hP k hk; rw [List.pairwise_cons] at hP
        cases k with
        | zero =>
          cases xs with
          | nil => simp only [List.length_singleton, List.getElem_cons_zero]; have := x.isLt; omega
          | cons y ys =>
            have h1 := ih hP.2 0 (by simp); have hxy : x.val < y.val := hP.1 y (List.mem_cons_self ..)
            simp only [List.length_cons, List.getElem_cons_zero] at h1 ⊢; omega
        | succ k' =>
          have hk' : k' < xs.length := by simp at hk; omega
          have h1 := ih hP.2 k' hk'
          simp only [List.length_cons, List.getElem_cons_succ]; omega
    have hbd := haux L hstrict j.val (by omega)
    have ha'_eq : a'.length = a.length - W₁ := List.length_drop
    have hjlt := j.isLt
    dsimp only [L] at hbd hLlen; omega
  have hsum_rem_ge : excessSum a' + a'.length ≤ ∑ i ∈ I_rem, a[i] ∧
      excessSum a' + 2 * a'.length ≤ ∑ i ∈ I_rem, (1 + a[i]) := by
    set L := I_rem.sort (· ≤ ·); have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
    have hnd := I_rem.sort_nodup (· ≤ ·)
    let g : Fin a'.length → Fin a.length := fun j => L[j.val]'(by omega)
    have hginj : Function.Injective g := fun j₁ j₂ hEq => by
      have hfin : (⟨j₁.val, by omega⟩ : Fin L.length) = ⟨j₂.val, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd hEq
      exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
    have hgmem : ∀ j : Fin a'.length, g j ∈ I_rem := fun j => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hdrop_len : a'.length = a.length - W₁ := List.length_drop
    have hget_le : ∀ j : Fin a'.length, a'[j] ≤ a[g j] := fun j => by
      have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
      have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
      change a'[j.val]'(j.isLt) ≤ a[g j]
      rw [ha'j]
      exact isValidSeq_antitone ha (show g j ≤ ⟨W₁ + j.val, hjW⟩ from Fin.mk_le_mk.mpr (hsort_idx_le j))
    have h1 : ∑ j : Fin a'.length, a'[j] = excessSum a' + a'.length := by
      unfold excessSum
      have hpos : ∀ j : Fin a'.length, 1 ≤ a'[j] := fun j => by
        have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
        have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
        change 1 ≤ a'[j.val]'(j.isLt); rw [ha'j]; exact isValidSeq_pos ha ⟨W₁ + j.val, hjW⟩
      calc ∑ j : Fin a'.length, a'[j] = ∑ j : Fin a'.length, ((a'[j] - 1) + 1) :=
            Finset.sum_congr rfl (fun j _ => by have := hpos j; omega)
        _ = (∑ j : Fin a'.length, (a'[j] - 1)) + ∑ _j : Fin a'.length, 1 := Finset.sum_add_distrib
        _ = excessSum a' + a'.length := by simp [excessSum]
    have hsum1 : ∑ j : Fin a'.length, a'[j] ≤ ∑ i ∈ I_rem, a[i] := by
      calc ∑ j : Fin a'.length, a'[j] ≤ ∑ j : Fin a'.length, a[g j] := Finset.sum_le_sum (fun j _ => hget_le j)
        _ = ∑ i ∈ Finset.univ.image g, a[i] := (Finset.sum_image (fun x _ y _ h => hginj h)).symm
        _ ≤ ∑ i ∈ I_rem, a[i] := Finset.sum_le_sum_of_subset (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact hgmem j)
    have hsum2 : ∑ i ∈ I_rem, (1 + a[i]) = I_rem.card + ∑ i ∈ I_rem, a[i] := by rw [Finset.sum_add_distrib]; simp
    omega
  let I_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_O := I_rem \ I_K
  let usedE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hused_disj : (I_rem : Set (Fin a.length)).PairwiseDisjoint usedE := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨l2, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
  have hused_sub : I_rem.biUnion usedE ⊆ H_R.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
    exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
  have hused_card : ∀ i ∈ I_rem, (usedE i).card =
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card := by
    intro i _
    refine Finset.card_image_of_injOn (fun l1 _ l2 _ hEq => ?_)
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exfalso; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm
  have hIO_all : ∀ i ∈ I_O, (usedE i).card = a[i] := by
    intro i hi; have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    rw [hused_card i hi_rem]
    have hall : (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with hK1 | ⟨hc0K, _⟩ | hHR
      · exfalso; exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, hK1⟩)
      · exact absurd hc0K hnotK
      · exact hHR
    rw [hall, Finset.card_univ, Fintype.card_fin]
  let V_in : Fin a.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => c ⟨i, l.succ⟩))
  have hV_disj : (I_K : Set (Fin a.length)).PairwiseDisjoint V_in := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    have hfst : ∀ k, v ∈ V_in k → ∃ l : Fin (a[k] + 1), c ⟨k, l⟩ = v := fun k hvk => by
      rcases Finset.mem_insert.mp hvk with rfl | h2
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l1, h1⟩ := hfst i hv1; obtain ⟨l2, h2⟩ := hfst j hv2
    exact hij (congrArg Sigma.fst (c.injective (h1.trans h2.symm)))
  have hV_sub : I_K.biUnion V_in ⊆ K_star := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    have hi_rem := (Finset.mem_filter.mp hi).1
    rcases Finset.mem_insert.mp hvi with rfl | h2
    · exact (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with hK1 | ⟨_, hclK⟩ | hHR
      · exfalso; exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, hK1⟩)
      · exact hclK
      · exact absurd hHR (Finset.mem_filter.mp hl).2
  have hV_card : ∀ i ∈ I_K, (V_in i).card = 1 + a[i] - (usedE i).card := by
    intro i hi; have hi_rem := (Finset.mem_filter.mp hi).1
    have hnotmem : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => c ⟨i, l.succ⟩) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hfinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    dsimp only [V_in]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hfinj, hused_card i hi_rem]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at hpart; omega
  have hIK_verts : ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) ≤ K_star.card := by
    calc ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) = ∑ i ∈ I_K, (V_in i).card := Finset.sum_congr rfl (fun i hi => (hV_card i hi).symm)
      _ = (I_K.biUnion V_in).card := (Finset.card_biUnion hV_disj).symm
      _ ≤ K_star.card := Finset.card_le_card hV_sub
  have heHR_ge : ∑ i ∈ I_rem, (usedE i).card ≤ H_R.edgeSet.ncard := by
    have h1 := Finset.card_biUnion hused_disj
    have h2 := Finset.card_le_card hused_sub
    have h3 : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
    omega
  have hle1 : ∀ i ∈ I_K, (usedE i).card ≤ a[i] := fun i hi => by
    rw [hused_card i (Finset.mem_filter.mp hi).1]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  constructor
  · have hpart_sum : ∑ i ∈ I_K, a[i] + ∑ i ∈ I_O, a[i] = ∑ i ∈ I_rem, a[i] := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    have hpart_used : ∑ i ∈ I_K, (usedE i).card + ∑ i ∈ I_O, (usedE i).card = ∑ i ∈ I_rem, (usedE i).card := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    have hIO_eq : ∑ i ∈ I_O, (usedE i).card = ∑ i ∈ I_O, a[i] := Finset.sum_congr rfl hIO_all
    have hIK_diff : ∑ i ∈ I_K, a[i] - ∑ i ∈ I_K, (usedE i).card ≤ 2 * (K_star.card / 2) := by
      by_cases hIK0 : I_K = ∅
      · simp [hIK0]
      · have hIK_pos : 1 ≤ I_K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIK0)
        have hsum_add : ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) + ∑ i ∈ I_K, (usedE i).card =
            I_K.card + ∑ i ∈ I_K, a[i] := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i ∈ I_K, (1 + a[i] - (usedE i).card + (usedE i).card)
              = ∑ i ∈ I_K, (1 + a[i]) := Finset.sum_congr rfl (fun i hi => by have := hle1 i hi; omega)
            _ = I_K.card + ∑ i ∈ I_K, a[i] := by rw [Finset.sum_add_distrib]; simp
        omega
    omega
  · intro hHR_deg
    have hIO_eq1 : ∀ i ∈ I_O, a[i] = 1 := fun i hi => by
      have hi_rem := (Finset.mem_sdiff.mp hi).1; have hpos := isValidSeq_pos ha i
      have hall := hIO_all i hi; rw [hused_card i hi_rem] at hall
      have hdeg_ge : a[i] ≤ H_R.degree (c ⟨i, 0⟩) := by
        rw [← H_R.card_neighborFinset_eq_degree]
        have hsub : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
            (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩; rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hl).2
        have hfinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hfinj, hall] at hle
        exact hle
      have := hHR_deg (c ⟨i, 0⟩); omega
    let I_Ob := I_O.filter (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩ ∈ K_star)
    let I_Oo := I_O \ I_Ob
    have hV_both : (∑ i ∈ I_K, (1 + a[i] - (usedE i).card)) + I_Ob.card ≤ K_star.card := by
      let V_Ob : Finset (Fin N) := I_Ob.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩)
      have hdisj_KO : Disjoint (I_K.biUnion V_in) V_Ob := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, hiK, hvi⟩
        rcases Finset.mem_image.mp hv2 with ⟨j, hjOb, hEq⟩
        have hfst : ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = v := by
          rcases Finset.mem_insert.mp hvi with rfl | h2
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨l1, h1⟩ := hfst
        have hij : i = j := congrArg Sigma.fst (c.injective (h1.trans hEq.symm))
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hjOb).1).2 (hij ▸ hiK)
      have hsub : I_K.biUnion V_in ∪ V_Ob ⊆ K_star :=
        Finset.union_subset hV_sub (fun v hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
      have hVOb_card : V_Ob.card = I_Ob.card :=
        Finset.card_image_of_injective _ (fun i₁ i₂ h => congrArg Sigma.fst (c.injective h))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_KO, Finset.card_biUnion hV_disj, hVOb_card] at hle
      have hsum_eq : ∑ i ∈ I_K, (V_in i).card = ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) := Finset.sum_congr rfl hV_card
      omega
    have hbdry_ge : (∑ i ∈ I_K, (usedE i).card) + I_Ob.card ≤ bdryEdgeCount H_R K_star := by
      have hsub : (I_K ∪ I_Ob).biUnion usedE ⊆ H_R.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
        intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
        rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2, ?_⟩
        rcases Finset.mem_union.mp hi with hiK | hiOb
        · exact ⟨c ⟨i, 0⟩, (Finset.mem_filter.mp hiK).2, Sym2.mem_mk_left _ _⟩
        · have ha1 := hIO_eq1 i (Finset.mem_filter.mp hiOb).1
          have hl0 : l.succ = ⟨1, by have := isValidSeq_pos ha i; omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; have := l.isLt; omega)
          exact ⟨c ⟨i, l.succ⟩, hl0 ▸ (Finset.mem_filter.mp hiOb).2, Sym2.mem_mk_right _ _⟩
      have hdisj_sub : ((I_K ∪ I_Ob : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint usedE := fun i hi j hj hij =>
        hused_disj (by rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with h | h; exact (Finset.mem_filter.mp h).1; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
          (by rcases Finset.mem_union.mp (Finset.mem_coe.mp hj) with h | h; exact (Finset.mem_filter.mp h).1; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1) hij
      have hdisj_KO : Disjoint I_K I_Ob := Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj_sub, Finset.sum_union hdisj_KO] at hle
      have hOb_sum : ∑ i ∈ I_Ob, (usedE i).card = I_Ob.card := by
        calc ∑ i ∈ I_Ob, (usedE i).card = ∑ _i ∈ I_Ob, 1 := Finset.sum_congr rfl (fun i hi => by
              rw [hIO_all i (Finset.mem_filter.mp hi).1, hIO_eq1 i (Finset.mem_filter.mp hi).1])
          _ = I_Ob.card := by simp
      unfold bdryEdgeCount; omega
    have hout_le : I_Oo.card ≤ H_R.edgeSet.ncard - bdryEdgeCount H_R K_star := by
      have hsub : I_Oo.biUnion usedE ⊆ H_R.edgeFinset.filter (fun e => ¬ ∃ v ∈ K_star, v ∈ e) := by
        intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
        rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
        have hiO := (Finset.mem_sdiff.mp hi).1; have hi_rem := (Finset.mem_sdiff.mp hiO).1
        have hnotK0 : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hiO).2 (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
        have ha1 := hIO_eq1 i hiO
        have hl0 : l.succ = ⟨1, by have := isValidSeq_pos ha i; omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; have := l.isLt; omega)
        have hnotK1 : c ⟨i, l.succ⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiO, hl0 ▸ h⟩)
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2, ?_⟩
        rintro ⟨v, hvK, hve⟩; rcases Sym2.mem_iff.mp hve with rfl | rfl; exact hnotK0 hvK; exact hnotK1 hvK
      have hdisj_sub : (I_Oo : Set (Fin a.length)).PairwiseDisjoint usedE := fun i hi j hj hij =>
        hused_disj (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1 hij
      have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj_sub] at hle
      have hOo_sum : ∑ i ∈ I_Oo, (usedE i).card = I_Oo.card := by
        calc ∑ i ∈ I_Oo, (usedE i).card = ∑ _i ∈ I_Oo, 1 := Finset.sum_congr rfl (fun i hi => by
              rw [hIO_all i (Finset.mem_sdiff.mp hi).1, hIO_eq1 i (Finset.mem_sdiff.mp hi).1])
          _ = I_Oo.card := by simp
      have hpart := Finset.card_filter_add_card_filter_not (s := H_R.edgeFinset) (p := fun e => ∃ v ∈ K_star, v ∈ e)
      have heq : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
      unfold bdryEdgeCount; omega
    have hsum_rem_split : ∑ i ∈ I_rem, (1 + a[i]) = (∑ i ∈ I_K, (1 + a[i])) + 2 * I_Ob.card + 2 * I_Oo.card := by
      have h1 : ∑ i ∈ I_K, (1 + a[i]) + ∑ i ∈ I_O, (1 + a[i]) = ∑ i ∈ I_rem, (1 + a[i]) := by
        rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
      have h2 : ∑ i ∈ I_O, (1 + a[i]) = 2 * I_O.card := by
        calc ∑ i ∈ I_O, (1 + a[i]) = ∑ _i ∈ I_O, 2 := Finset.sum_congr rfl (fun i hi => by have := hIO_eq1 i hi; omega)
          _ = 2 * I_O.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hOb_sub : I_Ob ⊆ I_O := Finset.filter_subset _ I_O
      have h3 : I_Oo.card + I_Ob.card = I_O.card := Finset.card_sdiff_add_card_eq_card hOb_sub
      omega
    have hIK_add : ∑ i ∈ I_K, (1 + a[i] - (usedE i).card) + ∑ i ∈ I_K, (usedE i).card = ∑ i ∈ I_K, (1 + a[i]) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by have := hle1 i hi; omega)
    have hbdry_le_e : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
      have heq : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
      unfold bdryEdgeCount; exact le_trans (Finset.card_filter_le _ _) (le_of_eq heq)
    omega

/-- **Zero-Loss Vertex-Isolation Bound**:
If `G → (a, b)` and `U₂.card + (deleteVertsEdges H U₂).edgeSet.ncard < b.length - (W₂ + X.card)`,
coloring `E(Ks₁) ∪ E(K*)` Red and everything else Blue forces `a' = a.drop W₁` wholly inside `K*`,
yielding **`excessSum a' + 2 * a'.length ≤ K*.card`**! -/
theorem vertex_isolation_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U₂ : Finset (Fin N)}
    (htau_lt : U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard <
      b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    excessSum a' + 2 * a'.length ≤ K_star.card := by
  intro W₁ a'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U₂
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := (⊥ : SimpleGraph (Fin N))) (Ks₁ := Ks₁) (K_star := K_star)
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    rw [hb0, he0] at h
    dsimp only [a', W₁] at h ⊢; omega
  · exfalso
    obtain ⟨c⟩ := hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∨ y ∈ U₂ ∨ H₂.Adj x y := by
      intro x y ⟨hG, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K_star
        · exact absurd ⟨hG, Or.inr ⟨hEq ▸ hxK, hEq ▸ hyK⟩⟩ hnotR
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
          · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y := by
          have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (x ∈ K ∧ y ∈ K)) →
              ∀ G₀ : SimpleGraph (Fin N), G₀.Adj x y → (delIntEdgesList G₀ L).Adj x y := by
            intro L; induction L with
            | nil => intro _ G₀ h; exact h
            | cons K L' ih =>
              intro hnot G₀ h; refine ih (fun C hC => hnot C (List.mem_cons_of_mem _ hC)) (delIntEdges G₀ K) ?_
              rw [delIntEdges_adj]; exact ⟨h, hnot K (List.mem_cons_self ..)⟩
          exact haux Ks (fun K hKm hxy => hexK ⟨K, hKm, hxy⟩) G hG
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
        by_cases hyU : y ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U₂) (H₂ := H₂) hb hB_cov c
    omega

/-! ### 3. Smart Non-Boundary-First `U_1` Matching Bound & `Δ(H) ≤ 2` Matching-Drop -/

/-- **Smart Non-Boundary-First `U_1` Selection**:
Given a matching graph `H₂ ≤ G` (`Δ(H₂) ≤ 1`), `K*` with `matchingNum (inducedOn G K*) = K*.card / 2`,
and `k₁ ≤ H₂.edgeSet.ncard`: there exists `U₁` (`|U₁| = k₁`) such that `H_R := deleteVertsEdges H₂ U₁`
has `e(H_R) + k₁ = e(H₂)` and EITHER:
- `K*.card / 2 + k₁ + e(H_R) - bdryEdgeCount H_R K* ≤ matchingNum G`, OR
- `bdryEdgeCount H_R K* = e(H_R)` (every edge of `H_R` touches `K*`)! -/
theorem smart_u1_matching_bound {N : ℕ} {G H₂ : SimpleGraph (Fin N)}
    (hH₂_le : H₂ ≤ G) (hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1)
    {K_star : Finset (Fin N)} (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    {k₁ : ℕ} (hk₁ : k₁ ≤ H₂.edgeSet.ncard) :
    ∃ U₁ : Finset (Fin N),
      U₁.card = k₁ ∧
      (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard ∧
      (K_star.card / 2 + k₁ + (deleteVertsEdges H₂ U₁).edgeSet.ncard -
          bdryEdgeCount (deleteVertsEdges H₂ U₁) K_star ≤ matchingNum G ∨
        bdryEdgeCount (deleteVertsEdges H₂ U₁) K_star = (deleteVertsEdges H₂ U₁).edgeSet.ncard) := by
  let E_out := H₂.edgeFinset.filter (fun e => ¬ ∃ v ∈ K_star, v ∈ e)
  let E_bdry := H₂.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e)
  have hE_part : E_bdry.card + E_out.card = H₂.edgeSet.ncard := by
    have h1 := Finset.card_filter_add_card_filter_not (s := H₂.edgeFinset) (p := fun e => ∃ v ∈ K_star, v ∈ e)
    have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
    change E_bdry.card + E_out.card = H₂.edgeFinset.card at h1; omega
  have hpick_del : ∀ (E₁ : Finset (Sym2 (Fin N))), E₁ ⊆ H₂.edgeFinset →
      ∃ U₁ : Finset (Fin N), U₁.card = E₁.card ∧
        (deleteVertsEdges H₂ U₁).edgeFinset = H₂.edgeFinset \ E₁ := by
    intro E₁ hE₁
    have hex_end : ∀ e : {e // e ∈ E₁}, ∃ v : Fin N, v ∈ e.1 := fun e => by
      rcases e.1 with ⟨u, v⟩; exact ⟨u, Sym2.mem_mk_left u v⟩
    choose fv hfv using hex_end
    have hfv_inj : Function.Injective fv := fun e₁ e₂ hEq => by
      by_contra hne
      have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
      have hm2 : e₂.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₂.2)
      obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
      obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (hfv e₂)
      have hadj1 : H₂.Adj (fv e₁) w₁ := by rw [hw₁, mem_edgeSet] at hm1; exact hm1
      have hadj2 : H₂.Adj (fv e₁) w₂ := by rw [hw₂, ← hEq, mem_edgeSet] at hm2; exact hm2
      have hw12 : w₁ ≠ w₂ := fun h => hne (Subtype.ext (hw₁.trans (by rw [h, hEq, ← hw₂])))
      have h2le : 2 ≤ H₂.degree (fv e₁) := by
        rw [← H₂.card_neighborFinset_eq_degree]
        have hsub : ({w₁, w₂} : Finset (Fin N)) ⊆ H₂.neighborFinset (fv e₁) := by
          intro z hz; rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact hadj1
          · rw [Finset.mem_singleton.mp hz2]; exact hadj2
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hw12] at hle; exact hle
      have := hH₂_deg (fv e₁); omega
    let U₁ := (Finset.univ : Finset {e // e ∈ E₁}).image fv
    refine ⟨U₁, by rw [Finset.card_image_of_injective _ hfv_inj, Finset.card_univ, Fintype.card_coe], ?_⟩
    ext e; simp only [mem_edgeFinset, Finset.mem_sdiff]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, deleteVertsEdges]
      constructor
      · rintro ⟨hH, hxU, hyU⟩
        refine ⟨hH, fun hE => ?_⟩
        have hmemU : fv ⟨s(x, y), hE⟩ ∈ U₁ := Finset.mem_image.mpr ⟨⟨s(x, y), hE⟩, Finset.mem_univ _, rfl⟩
        rcases Sym2.mem_iff.mp (hfv ⟨s(x, y), hE⟩) with h1 | h2
        · exact hxU (h1 ▸ hmemU)
        · exact hyU (h2 ▸ hmemU)
      · rintro ⟨hH, hnotE⟩
        refine ⟨hH, fun hxU => ?_, fun hyU => ?_⟩
        · rcases Finset.mem_image.mp hxU with ⟨e₁, _, hxEq⟩
          obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
          have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
          have hadj1 : H₂.Adj x w₁ := by rw [hw₁, hxEq, mem_edgeSet] at hm1; exact hm1
          have hwy : w₁ = y := by
            by_contra hne
            have h2le : 2 ≤ H₂.degree x := by
              rw [← H₂.card_neighborFinset_eq_degree]
              have hsub : ({w₁, y} : Finset (Fin N)) ⊆ H₂.neighborFinset x := by
                intro z hz; rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · exact hadj1
                · rw [Finset.mem_singleton.mp hz2]; exact hH
              have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; exact hle
            have := hH₂_deg x; omega
          have heq : e₁.1 = s(x, y) := hw₁.trans (by rw [hxEq, hwy])
          exact hnotE (heq ▸ e₁.2)
        · rcases Finset.mem_image.mp hyU with ⟨e₁, _, hyEq⟩
          obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
          have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
          have hadj1 : H₂.Adj y w₁ := by rw [hw₁, hyEq, mem_edgeSet] at hm1; exact hm1
          have hwx : w₁ = x := by
            by_contra hne
            have h2le : 2 ≤ H₂.degree y := by
              rw [← H₂.card_neighborFinset_eq_degree]
              have hsub : ({w₁, x} : Finset (Fin N)) ⊆ H₂.neighborFinset y := by
                intro z hz; rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · exact hadj1
                · rw [Finset.mem_singleton.mp hz2]; exact hH.symm
              have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; exact hle
            have := hH₂_deg y; omega
          have heq : e₁.1 = s(x, y) := hw₁.trans (by rw [hyEq, hwx, Sym2.eq_swap])
          exact hnotE (heq ▸ e₁.2)
  -- Matching lower bound: `K*.card / 2 + E_out.card ≤ matchingNum G`!
  have hnu_ge : K_star.card / 2 + E_out.card ≤ matchingNum G := by
    obtain ⟨MK, hMKle, hMKdeg, hMKcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G K_star)
    let M_out : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_out : Set (Sym2 (Fin N)))
    have hMout_adj : ∀ u v, M_out.Adj u v ↔ s(u, v) ∈ E_out := fun u v => by
      simp only [M_out, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, H₂.ne_of_adj (mem_edgeFinset.mp (Finset.mem_filter.mp h).1)⟩⟩
    have hMout_le : M_out ≤ G := fun u v h => hH₂_le (mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj u v).mp h)).1)
    let M := MK ⊔ M_out
    have hMle : M ≤ G := sup_le (fun u v h => (hMKle h).2.2) hMout_le
    have hMdeg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
      by_cases hvK : v ∈ K_star
      · have hno : ∀ w, ¬ M_out.Adj v w := fun w h =>
          (Finset.mem_filter.mp ((hMout_adj v w).mp h)).2 ⟨v, hvK, Sym2.mem_mk_left v w⟩
        have heq : M.neighborFinset v = MK.neighborFinset v := by
          ext w; simp only [mem_neighborFinset, M, SimpleGraph.sup_adj]; exact ⟨fun h => h.elim id (fun h2 => absurd h2 (hno w)), Or.inl⟩
        rw [← M.card_neighborFinset_eq_degree, heq, MK.card_neighborFinset_eq_degree]; exact hMKdeg v
      · have hno : ∀ w, ¬ MK.Adj v w := fun w h => hvK (hMKle h).1
        have hsub : M.neighborFinset v ⊆ H₂.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with h1 | h2
          · exact absurd h1 (hno w)
          · exact mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj v w).mp h2)).1
        rw [← M.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [H₂.card_neighborFinset_eq_degree]; exact hH₂_deg v)
    have hdisjE : Disjoint MK.edgeSet M_out.edgeSet := Set.disjoint_left.mpr (fun e h1 h2 => by
      induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at h1 h2
        exact (Finset.mem_filter.mp ((hMout_adj u v).mp h2)).2 ⟨u, (hMKle h1).1, Sym2.mem_mk_left u v⟩)
    have hMout_e : M_out.edgeSet = (E_out : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hMout_adj]
    have hMe : M.edgeSet.ncard = MK.edgeSet.ncard + E_out.card := by
      rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisjE (Set.toFinite _) (Set.toFinite _), hMout_e, Set.ncard_coe_finset]
    have hhas : HasMatchingOfSize G (K_star.card / 2 + E_out.card) :=
      ⟨M, hMle, fun v => by convert hMdeg v, by rw [hMe, hMKcard, hnuK]⟩
    exact le_matchingNum_of_hasMatchingOfSize hhas
  by_cases hcase : k₁ ≤ E_out.card
  · obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq hcase
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ (Subset.trans hE₁sub (Finset.filter_subset _ _))
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset (Subset.trans hE₁sub (Finset.filter_subset _ _)), hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_eq : bdryEdgeCount (deleteVertsEdges H₂ U₁) K_star = E_bdry.card := by
      unfold bdryEdgeCount; rw [hU₁ef]
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, E_bdry]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun he1 => (Finset.mem_filter.mp (hE₁sub he1)).2 h2⟩, h2⟩⟩
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inl (by omega)⟩
  · have hrem : k₁ - E_out.card ≤ E_bdry.card := by omega
    obtain ⟨E₂, hE₂sub, hE₂card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj12 : Disjoint E_out E₂ :=
      Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hE₂sub h2)).2)
    let E₁ := E_out ∪ E₂
    have hE₁sub : E₁ ⊆ H₂.edgeFinset := Finset.union_subset (Finset.filter_subset _ _) (Subset.trans hE₂sub (Finset.filter_subset _ _))
    have hE₁card : E₁.card = k₁ := by rw [Finset.card_union_of_disjoint hdisj12, hE₂card]; omega
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ hE₁sub
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset hE₁sub, hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_all : bdryEdgeCount (deleteVertsEdges H₂ U₁) K_star = (deleteVertsEdges H₂ U₁).edgeSet.ncard := by
      unfold bdryEdgeCount
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset]
      congr 1; rw [Finset.filter_eq_self]
      intro e he; rw [hU₁ef] at he
      rcases Finset.mem_sdiff.mp he with ⟨heH, hnotE1⟩
      by_contra hno
      exact hnotE1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hno⟩))
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inr hbdry_all⟩

private lemma tauK_one_add_matchingNum_le_edges {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    tauK H 1 + matchingNum H ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ m (G : SimpleGraph (Fin N)), (∀ v, G.degree v ≤ 2) → G.edgeSet.ncard ≤ m →
      tauK G 1 + matchingNum G ≤ G.edgeSet.ncard from hmain H.edgeSet.ncard H hdeg le_rfl
  intro m; induction m with
  | zero =>
    intro G _ h0
    have hdeg0 : ∀ v : Fin N, G.degree v ≤ 1 := fun v => by
      have := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v; omega
    have htau0 : tauK G 1 = 0 := tauK_eq_zero_of_deg_le hdeg0
    have hnu0 : matchingNum G = 0 := by
      obtain ⟨M, hMG, _, hMcard⟩ := hasMatchingOfSize_matchingNum G
      have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMG) (Set.toFinite _); omega
    omega
  | succ m ih =>
    intro G hG hm
    by_cases hex2 : ∃ v : Fin N, G.degree v = 2
    · obtain ⟨v, hv⟩ := hex2
      have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hdeg' : ∀ w, (deleteVertexEdges G v).degree w ≤ 2 := fun w =>
        le_trans (degree_le_of_le (deleteVertexEdges_le G v)) (hG w)
      have hih := ih (deleteVertexEdges G v) hdeg' (by omega)
      have htau_le := tauK_deleteVertex_le G v 1
      have hnu_le := matchingNum_le_deleteVertexEdges_succ G v
      omega
    · have hdeg1 : ∀ v, G.degree v ≤ 1 := fun v => by
        have hv2 := hG v; have hne : G.degree v ≠ 2 := fun h => hex2 ⟨v, h⟩; omega
      have htau0 : tauK G 1 = 0 := tauK_eq_zero_of_deg_le hdeg1
      obtain ⟨M, hMG, _, hMcard⟩ := hasMatchingOfSize_matchingNum G
      have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMG) (Set.toFinite _)
      omega

/-- **15-Line Universal Matching-Drop Inequality for `Δ(H) ≤ 2`**:
For EVERY graph `H` with `Δ(H) ≤ 2` and EVERY `p : ℕ`, there exists `W ⊆ V(H)` with `|W| ≤ p`
such that EITHER `matchingNum (H - W) = 0` OR `tauK H 1 + matchingNum (H - W) + p ≤ H.edgeSet.ncard`! -/
theorem deg_le_two_matching_drop {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) (p : ℕ) :
    ∃ W : Finset (Fin N), W.card ≤ p ∧
      (matchingNum (deleteVertsEdges H W) = 0 ∨
        tauK H 1 + matchingNum (deleteVertsEdges H W) + p ≤ H.edgeSet.ncard) := by
  induction p generalizing H with
  | zero =>
    refine ⟨∅, le_rfl, Or.inr ?_⟩
    simpa [deleteVertsEdges_empty] using tauK_one_add_matchingNum_le_edges H hdeg
  | succ p ih =>
    by_cases he0 : H.edgeSet.ncard = 0
    · refine ⟨∅, Nat.zero_le _, Or.inl ?_⟩
      obtain ⟨M, hMG, _, hMcard⟩ := hasMatchingOfSize_matchingNum (deleteVertsEdges H ∅)
      have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (le_trans hMG (deleteVertsEdges_le H ∅))) (Set.toFinite _)
      omega
    · by_cases hex2 : ∃ v : Fin N, H.degree v = 2
      · obtain ⟨v, hv⟩ := hex2
        have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
        have hdeg' : ∀ w, (deleteVertexEdges H v).degree w ≤ 2 := fun w =>
          le_trans (degree_le_of_le (deleteVertexEdges_le H v)) (hdeg w)
        obtain ⟨W', hW'c, hW'⟩ := ih (deleteVertexEdges H v) hdeg'
        refine ⟨insert v W', le_trans (Finset.card_insert_le v W') (by omega), ?_⟩
        rw [deleteVertsEdges_insert_left]
        rcases hW' with h0 | hle
        · exact Or.inl h0
        · right; have := tauK_deleteVertex_le H v 1; omega
      · have hdeg1 : ∀ v, H.degree v ≤ 1 := fun v => by
          have hv2 := hdeg v; have hne : H.degree v ≠ 2 := fun h => hex2 ⟨v, h⟩; omega
        have hex1 : ∃ v : Fin N, H.degree v = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∀ v, H.degree v = 0 := fun v => by have := hdeg1 v; have := hall v; omega
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hz : ∑ v : Fin N, H.degree v = 0 := Finset.sum_eq_zero (fun v _ => h0 v)
          have heq : H.edgeFinset.card = H.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
          omega
        obtain ⟨v, hv⟩ := hex1
        have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
        have hdeg' : ∀ w, (deleteVertexEdges H v).degree w ≤ 2 := fun w =>
          le_trans (degree_le_of_le (deleteVertexEdges_le H v)) (hdeg w)
        obtain ⟨W', hW'c, hW'⟩ := ih (deleteVertexEdges H v) hdeg'
        refine ⟨insert v W', le_trans (Finset.card_insert_le v W') (by omega), ?_⟩
        rw [deleteVertsEdges_insert_left]
        rcases hW' with h0 | hle
        · exact Or.inl h0
        · right; have htau0 : tauK H 1 = 0 := tauK_eq_zero_of_deg_le hdeg1; omega

end Erdos561
