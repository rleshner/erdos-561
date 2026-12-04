module

public import Erdos561.Engine.ShiftFamExtract
public import Erdos561.Step3.LayerBounds

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure `k = 0` strong induction hypothesis for `shiftFam n m d S 0`. -/
abbrev IH_shift_k0 (L_bound : ℕ) : Prop :=
  IH_shift_le 0 L_bound

/-- Whenever `G` arrows a valid family `F` and `lenFam F ≤ matchingNum G`,
`targetLFam F ≤ G.edgeSet.ncard`. -/
theorem step2_close_of_nu_ge_lenFam {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hmatch : lenFam F ≤ matchingNum G) :
    targetLFam F ≤ G.edgeSet.ncard := by
  rw [targetLFam_eq_sum_layerW hF]
  by_cases h0 : ellFam F 2 = 0
  · rw [h0]; simp
  · have hge1 : 1 ≤ ellFam F 2 := by omega
    have hsplit : Finset.Icc 1 (ellFam F 2) = insert 1 (Finset.Icc 2 (ellFam F 2)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := layerW_one_le_lenFam F
    have h2 := arrowsFam_nu_add_sum_layerW_le_edges hF hG (ellFam F 2)
    omega

/-- Proves `targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard` for all `n, m, d, S`,
discharging Base `ℓ₂ ≤ 3`, Step 1 (`Δ(G) ≥ ℓ₂`), and Step 2 (`ν(G) ≥ lenFam`)
while keeping `k = 0` identically throughout the entire induction. -/
theorem shiftFam_k0_edge_lower_bound_of_step3
    (hStep3 : ∀ (L_bound : ℕ), IH_shift_k0 L_bound →
      ∀ {N D : ℕ}, 3 ≤ D → ∀ {G : SimpleGraph (Fin N)}
        {n m : List ℕ}, IsValidSeq n → IsValidSeq m →
        ∀ {d : ℕ} {S : Finset ℕ}, (∀ x ∈ S, x ≤ d) →
        ArrowsFam G (shiftFam n m d S 0) →
        ellFam (shiftFam n m d S 0) 2 = D + 1 →
        targetLFam (shiftFam n m d S 0) = L_bound →
        (∀ v : Fin N, G.degree v ≤ D) →
        matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1 →
        targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S 0) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ (L_bound : ℕ) {N : ℕ} {G : SimpleGraph (Fin N)}
      {n m : List ℕ} {d : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S 0) →
      targetLFam (shiftFam n m d S 0) = L_bound →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard from
    fun {N G n m d S} hn hm hS hG => hmain _ hn hm hS hG rfl
  intro L_bound
  induction L_bound using Nat.strong_induction_on with
  | h L_bound ih =>
    intro N G n m d S hn hm hS hG hL
    have hIH : IH_shift_k0 L_bound := fun {N' G' n' m' d' k' S'} hk0 hn' hm' hS' hG' hlt => by
      have hk_eq : k' = 0 := Nat.le_zero.mp hk0
      subst hk_eq
      exact ih _ hlt hn' hm' hS' hG' rfl
    set F := shiftFam n m d S 0
    have hF : IsValidFam F := isValidFam_shiftFam hn hm d S 0
    by_cases hle1 : ellFam F 2 ≤ 1
    · exact base_ell2_le_one hF hG hle1
    have hne : F.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ellFam F 2 = 0 := by simp [hemp, ellFam]
      omega
    by_cases hdeg : ∃ v : Fin N, ellFam F 2 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      let S' := S ∪ S.image (· + 1)
      have hS' : ∀ x ∈ S', x ≤ d + 1 := fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2
        · have := hS x h1; omega
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩; have := hS y hy; omega
      have hArr1 : ArrowsFam (deleteVertexEdges G v) (shiftFam n m (d + 1) S' 0) := by
        rw [← step1Fam_shiftFam hn hm hS]; exact arrowsFam_deleteVertexEdges_step1 hF hG v
      have hT1 : ellFam F 2 + targetLFam (shiftFam n m (d + 1) S' 0) = targetLFam F := by
        rw [← step1Fam_shiftFam hn hm hS]; exact targetLFam_step1Fam hF hne
      have hih1 := hIH le_rfl hn hm hS' hArr1 (by omega)
      have he1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      omega
    push Not at hdeg
    by_cases heq2 : ellFam F 2 = 2
    · exact absurd (base_ell2_eq_two_deg_le_one hF hG heq2 (fun v => by have := hdeg v; omega)) False.elim
    by_cases heq3 : ellFam F 2 = 3
    · exact base_ell2_eq_three_shiftFam hn hm hS hG heq3 (fun v => by have := hdeg v; omega)
    set D := ellFam F 2 - 1
    have hD : 3 ≤ D := by omega
    have hellD : ellFam F 2 = D + 1 := by omega
    by_cases hmatch : lenFam F ≤ matchingNum G
    · exact step2_close_of_nu_ge_lenFam hF hG hmatch
    exact hStep3 L_bound hIH hD hn hm hS hG hellD hL
      (fun v => by have := hdeg v; omega) (by dsimp only [F] at hmatch; omega)

/-- **Gap 1 Closure for Admissible Sublists (`shiftFam_vd_shift_close_of_wtop_le`)**:
Identical to `shiftFam_vd_shift_close_le`, requiring only `layerW F (D + 1) ≤ e_const(Ks)`
instead of `D * tauAB G 1 (D - 1) ≤ 2 * e_const(Ks)` (used on `Ks_min ⊆ Ks`). -/
theorem shiftFam_vd_shift_close_of_wtop_le {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  exact shiftFam_close_of_full_effective_shifts hD hn hm hS hG hell hIH Ks hnd hdisj hKne hcomp
    he_del hWtop_le X he_X (by dsimp only; rw [achievableSet_eq_range_of_hshift Ks hnd X hshift])

/-- **Gap 1 Unconditional Closure under `IH_shift_le`** (at `k = 0`, requires only `IH_shift_k0`). -/
theorem shiftFam_vd_shift_close_le {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (hW_tau : layerW (shiftFam n m d S k) (D + 1) ≤ tauAB G 1 (D - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_tau : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  apply shiftFam_vd_shift_close_of_wtop_le hD hn hm hS hG hell hIH Ks hnd hdisj hKne hcomp
    he_del _ X he_X hshift
  have upper := (Nat.mul_le_mul_left D hW_tau).trans he_tau
  have lower := Nat.mul_le_mul_right (layerW (shiftFam n m d S k) (D+1)) (show 2 ≤ D by omega)
  omega

end Erdos561
