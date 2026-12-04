module

public import Erdos561.Gap2.CaseII.Gap2CaseIIPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 3. Inductive Max-Degree Peels (`degree_peel_sum_tau0` & `degree_peel_sum_tauAB`) -/

lemma layerW_shiftFam_drop1_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    layerW (shiftFam n m d S k) h ≤
      1 + layerW (shiftFam n m (d + 1) (finsetAdd S (Finset.range 2)) k) h := by
  rw [layerW_shiftFam_full_shift hn hm hS 1 hh]
  omega

/-- Any `(α, β)` with `α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)` admits an `(α, β)`-coloring
whenever `Δ(G) ≤ α + β`. -/
lemma hasABColoring_zeroOffset {N α β : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hzo : α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) :
    HasABColoring G α β := by
  rcases hzo with rfl | rfl | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  · exact hasABColoring_zero_left (fun v => by have := hdeg v; omega)
  · exact hasABColoring_zero_right (fun v => by have := hdeg v; omega)
  · have hcol := hasABColoring_even_even G p q (fun v => by have := hdeg v; omega)
    have hα : 2 * p = α := by omega
    have hβ : 2 * q = β := by omega
    rwa [hα, hβ] at hcol

private lemma tauAB_sum_delete_max {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N)
    (l u offset : ℕ) (a b : ℕ → ℕ)
    (vanishes : ∀ h ∈ Icc l u, G.degree v + offset < h → tauAB G (a h) (b h) = 0) :
    ∑ h ∈ Icc l u, tauAB G (a h) (b h) ≤
      (∑ h ∈ Icc l u, tauAB (deleteVertexEdges G v) (a h) (b h)) +
        (min u (G.degree v + offset) + 1 - l) := by
  have step (h) (hh : h ∈ Icc l u) : tauAB G (a h) (b h) ≤
      tauAB (deleteVertexEdges G v) (a h) (b h) + (if h ≤ G.degree v + offset then 1 else 0) := by
    split_ifs with fits
    · exact tauAB_le_deleteVertexEdges_succ G v _ _
    · rw [vanishes h hh (Nat.lt_of_not_ge fits)]
      exact Nat.zero_le _
  have bound := Finset.sum_le_sum step
  have cut : (Icc l u).filter (fun h => h ≤ G.degree v + offset) = Icc l (min u (G.degree v + offset)) := by
    ext h
    simp only [mem_filter, mem_Icc, le_min_iff]
    tauto
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, cut, Nat.card_Icc] using bound

private lemma sum_split_deleteVertex_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (caps : List (ℕ × ℕ)) :
    (caps.map (fun p => tauAB G p.1 p.2)).sum ≤
      (caps.map (fun p => tauAB (deleteVertexEdges G v) p.1 p.2)).sum + caps.length := by
  induction caps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := tauAB_le_deleteVertexEdges_succ G v p.1 p.2
    omega

/-- Lift a bounded-degree estimate through successive maximum-degree deletions. Each chosen width
and each fixed split can fall by one. Above those terms, a split can fall only if its layer
is at most the deleted degree, or one higher after the skipped layer. -/
theorem degree_peel_with_tail {N D M q s slack L k : ℕ} {n m : List ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m)
    (A : Finset ℕ) (hA : ∀ h ∈ A, 1 ≤ h) (caps : List (ℕ × ℕ))
    (count : A.card + caps.length = q) (lower : M ≤ q) (upper : q ≤ M + 1)
    (gap : s ≤ D → q + 1 ≤ s) (a b : ℕ → ℕ)
    (mid : ∀ h ∈ Icc (q + 1) (s - 1), a h + b h = h - 1 ∧
      (a h = 0 ∨ b h = 0 ∨ (Even (a h) ∧ Even (b h))))
    (hi : ∀ h ∈ Icc (s + 1) D, a h + b h = h - 1)
    (base : ∀ (G : SimpleGraph (Fin N)) d S, (∀ v, G.degree v ≤ M) → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S k) → targetLFam (shiftFam n m d S k) < L →
      (∑ h ∈ A, layerW (shiftFam n m d S k) h) + (caps.map (fun p => tauAB G p.1 p.2)).sum ≤
        G.edgeSet.ncard + slack)
    {H : SimpleGraph (Fin N)} {d : ℕ} {S : Finset ℕ} (hs : ∀ x ∈ S, x ≤ d)
    (arr : ArrowsFam H (shiftFam n m d S k)) (small : targetLFam (shiftFam n m d S k) < L) :
    (∑ h ∈ A, layerW (shiftFam n m d S k) h) + (caps.map (fun p => tauAB H p.1 p.2)).sum +
      (∑ h ∈ Icc (q + 1) (s - 1), tauAB H (a h) (b h)) +
      (∑ h ∈ Icc (s + 1) D, tauAB H (a h) (b h)) ≤ H.edgeSet.ncard + slack := by
  generalize he : H.edgeSet.ncard = e
  induction e using Nat.strong_induction_on generalizing H d S with
  | h e ih =>
    have mid_zero {h t : ℕ} (hh : h ∈ Icc (q + 1) (s - 1)) (deg : ∀ v, H.degree v ≤ t) (lt : t < h) :
        tauAB H (a h) (b h) = 0 := by
      obtain ⟨sum, zo⟩ := mid h hh
      exact tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset
        (fun v => (deg v).trans (by omega)) zo)
    have hi_zero {h t : ℕ} (hh : h ∈ Icc (s + 1) D) (deg : ∀ v, H.degree v ≤ t) (lt : t + 1 < h) :
        tauAB H (a h) (b h) = 0 := by
      have sum := hi h hh
      exact tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add
        (fun v => (deg v).trans_lt (by omega)))
    by_cases bounded : ∀ v, H.degree v ≤ M
    · have low0 := Finset.sum_eq_zero (s := Icc (q + 1) (s - 1)) (fun h hh =>
        mid_zero hh bounded (by have := (mem_Icc.mp hh).1; omega))
      have high0 := Finset.sum_eq_zero (s := Icc (s + 1) D) (fun h hh =>
        hi_zero hh bounded (by have ⟨h1, h2⟩ := mem_Icc.mp hh; have := gap (by omega); omega))
      rw [low0, high0, Nat.add_zero, Nat.add_zero, ← he]
      exact base H d S bounded hs arr small
    · obtain ⟨w, hw⟩ := not_forall.mp bounded
      obtain ⟨v, _, maxv⟩ := Finset.exists_max_image univ (fun u => H.degree u) ⟨w, mem_univ _⟩
      have deg (u) : H.degree u ≤ H.degree v := maxv u (mem_univ _)
      have large : M < H.degree v := (Nat.lt_of_not_ge hw).trans_le (deg w)
      let H' := deleteVertexEdges H v
      let S' := finsetAdd S (range 2)
      have edges : H.edgeSet.ncard = H.degree v + H'.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
      have single : deleteVertsEdges H {v} = H' := by ext x y; simp [deleteVertsEdges, H', deleteVertexEdges]
      have arr' : ArrowsFam H' (shiftFam n m (d + 1) S' k) := by
        simpa only [Finset.card_singleton, single] using arrowsFam_shiftFam_deleteVertsEdges hn hm hs arr {v}
      have smaller := ih H'.edgeSet.ncard (by omega) (S := S') (finsetAdd_range_le (Δ := 1) hs) arr'
        ((targetLFam_shiftFam_full_shift_le hn hm hs 1).trans_lt small) rfl
      have widths : ∑ h ∈ A, layerW (shiftFam n m d S k) h ≤
          A.card + ∑ h ∈ A, layerW (shiftFam n m (d + 1) S' k) h := by
        simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using
          (Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le (k := k) hn hm hs h (hA h hh)))
      have fixed := sum_split_deleteVertex_le H v caps
      have mid_drop := tauAB_sum_delete_max H v (q + 1) (s - 1) 0 a b
        (fun _ hh lt => mid_zero hh deg (by simpa using lt))
      have hi_drop := tauAB_sum_delete_max H v (s + 1) D 1 a b
        (fun _ hh lt => hi_zero hh deg lt)
      have slots : q + (min (s - 1) (H.degree v + 0) + 1 - (q + 1)) +
          (min D (H.degree v + 1) + 1 - (s + 1)) ≤ H.degree v := by
        by_cases s ≤ D <;> omega
      dsimp only [H'] at smaller edges
      linarith only [widths, fixed, mid_drop, hi_drop, smaller, slots, count, edges, he]

/-- General 1-skip degree peel: skips a single layer `s ∈ Icc (M + 1) D`, requiring
zero-offset only on `Icc (M + 1) (s - 1)` and allowing arbitrary `(αf, βf)` on `Icc (s + 1) D`. -/
theorem degree_peel_sum_skip_one {N D M s L_bound : ℕ} :
    (hM1 : 1 ≤ M) → (hMs : M + 1 ≤ s) → (_hsD : s ≤ D) →
    {H : SimpleGraph (Fin N)} →
    {n m : List ℕ} → (hn : IsValidSeq n) → (hm : IsValidSeq m) → {d' k : ℕ} →
    {S' : Finset ℕ} → (hS' : ∀ x ∈ S', x ≤ d') →
    (hH : ArrowsFam H (shiftFam n m d' S' k)) →
    (hIH : IH_shift_le k L_bound) →
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound) →
    (αf βf : ℕ → ℕ) →
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) →
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) →
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  intro _ hMs _ H n m hn hm d' k S' hS' hH hIH hLlt αf βf hzo hhi
  have bound := degree_peel_with_tail (M := M) (q := M) (slack := 0) hn hm
    (Icc 1 M) (fun _ hh => (mem_Icc.mp hh).1) [] (by simp [Nat.card_Icc]) le_rfl
    (Nat.le_succ M) (fun _ => hMs) αf βf hzo hhi
    (fun G d S _ hs arr small => by
      simpa using (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d S k) M).trans
        (hIH le_rfl hn hm hs arr small)) hS' hH hLlt
  simpa using bound

/-- **General `(α_h, β_h)` Max-Degree Inductive Peel (`degree_peel_sum_tauAB`)**:
For any `H` arrowing `F' = shiftFam n m d' S' k` with `targetLFam F' < L_bound` and `IH_shift L_bound`,
any `1 ≤ M` with `M + 1 ≤ D`, and any `αf βf : ℕ → ℕ` with `∀ h ∈ Icc (M + 2) D, αf h + βf h = h - 1`:
`(∑ h ∈ Icc 1 M, W_h(F')) + ∑ h ∈ Icc (M + 2) D, tauAB H (αf h) (βf h) ≤ e(H)`! -/
theorem degree_peel_sum_tauAB {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    {M : ℕ} (hM1 : 1 ≤ M) (_hMD : M + 1 ≤ D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      ∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard := by
  have bound := degree_peel_sum_skip_one hM1 (s := M + 1) le_rfl _hMD hn hm hS' hH hIH hLlt
    αf βf (by simp) hsum
  simpa using bound

end Erdos561
