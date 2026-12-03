module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common
public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma targetLFam_eq_sum_Icc_add_top {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d D : ℕ} (hD : 1 ≤ D) {S : Finset ℕ}
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1) :
    targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) +
        layerW (shiftFam n m d S 0) (D + 1) := by
  have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
  rw [hell] at h1
  have hIcc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm] at h1
  exact h1

/-- Any `OddDegDComp G D K` with `3 ≤ D` satisfies `SmallBdryComp G D 1 K`. -/
lemma OddDegDComp.toSmallBdryComp_one {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {K : Finset (Fin N)} (hK : OddDegDComp G D K) : SmallBdryComp G D 1 K :=
  { hconn := hK.hconn
    hodd := hK.hodd
    hge := hK.hge
    hge_odd := hK.hge_odd
    hdeg_G := hK.hdeg_G
    hb_le := hK.hb_le
    hb_par := hK.hb_par
    hab_lt := by have := hK.hb_le; omega }

/-- Close `targetLFam F ≤ G.edgeSet.ncard` via `F'` + `degree_peel_sum_zeroOffset` (`close_by_dpZ`). -/
lemma leaf3_close_by_dpZ {N D M : ℕ} (hD : 3 ≤ D) (hM1 : 1 ≤ M) (hMD : M ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) +
        layerW (shiftFam n m d S 0) (D + 1) ≤
      D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc 1 M, layerW
        (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h) +
      ∑ h ∈ Finset.Icc (M + 1) D,
        tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (αf h) (βf h)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set S' := finsetAdd S (achievableSet Ks X)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  rw [targetLFam_eq_sum_Icc_add_top hn hm (by omega) hell]
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hKm => by
      have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hS' : ∀ z ∈ S', z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd hw
    dsimp only [Δ]; omega
  have hH_arr : ArrowsFam H (shiftFam n m (d + Δ) S' 0) := by
    have h := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    dsimp only at h; rw [hw_eq] at h; exact h
  have hF'_lt : targetLFam (shiftFam n m (d + Δ) S' 0) < targetLFam (shiftFam n m d S 0) :=
    targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcomp hΔ_pos
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤
      G.edgeSet.ncard := by
    have hmul : D * Δ = D * (Ks.map (fun K => (K.card - 1) / 2)).sum + D * X.card := Nat.mul_add ..
    change D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard
    linarith only [he_del, he_X, hmul]
  exact close_by_dpZ hM1 hMD hn hm hS' hH_arr hIH hF'_lt he_tot αf βf hspec hgoal

end Erdos561
