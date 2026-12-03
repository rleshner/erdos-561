module

public import Erdos561.Engine.StarForestBridge
public import Erdos561.Gap2
public import Erdos561.Gap3

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma D5_of_b1_sf {D x y : ℕ} (hD : 3 ≤ D) (hsum : x + y = D + 2)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hnot4 : D ≠ 4) : 5 ≤ D := by
  omega

/-- Pure `k = 0` Step 3 dispatcher on `shiftFam n m d S 0` (`D ≥ 3, Δ ≤ D, ν ≤ len - 1`). -/
theorem shiftFam_step3_k0
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0))) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  obtain ⟨a_top, b_top, hmem, hsum, ha2, haD, hb2, hbD, hW_cg, hW_tau⟩ :=
    exists_top_layer_achiever_fam hD hF_val hG hell hdeg
  by_cases ha3 : 3 ≤ a_top[0]'(isValidSeq_length_pos (hF_val _ hmem).1) ∧
      3 ≤ b_top[0]'(isValidSeq_length_pos (hF_val _ hmem).2)
  · have hDne4 : D ≠ 4 := fun h4 =>
      no_b1_D3_D4_of_arrows_fam (Or.inr h4) hG hdeg (a_top, b_top) hmem
        (isValidSeq_length_pos (hF_val _ hmem).1)
        (isValidSeq_length_pos (hF_val _ hmem).2) hsum ha3
    have hD5 : 5 ≤ D := D5_of_b1_sf hD hsum ha3.1 ha3.2 hDne4
    exact pureBranchI_residual_shift hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
      ha3.1 ha3.2 hsum hW_tau
  · by_cases hb_eq2 : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem).2) = 2
    · have ha_eqD : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = D := by omega
      have hW_cg' : layerW (shiftFam n m d S 0) (D + 1) ≤ countGe a_top D + countGe b_top 2 - 1 := by
        simpa [ha_eqD, hb_eq2] using hW_cg
      have hW_tau' : layerW (shiftFam n m d S 0) (D + 1) ≤ tauAB G 1 (D - 1) := by
        rw [tauAB_comm]; simpa [ha_eqD, hb_eq2] using hW_tau
      exact gap3_nonshift_k0 hD hdeg hn hm hS hG hell hnu hIH
        a_top b_top hmem ha_eqD hb_eq2 hW_cg' hW_tau'
    · have ha_eq2 : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = 2 := by omega
      have hb_eqD : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem).2) = D := by omega
      have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
      have hG_sw : ArrowsFam G (shiftFam m n d (S.image (fun y => d - y)) 0) := by
        rw [shiftFam_swap hS]; exact arrowsFam_image_swap hG
      have hell_sw : ellFam (shiftFam m n d (S.image (fun y => d - y)) 0) 2 = D + 1 := by
        rw [shiftFam_swap hS, ellFam_image_swap]; exact hell
      have hnu_sw : matchingNum G ≤ lenFam (shiftFam m n d (S.image (fun y => d - y)) 0) - 1 := by
        rw [shiftFam_swap hS, lenFam_image_swap]; exact hnu
      have hIH_sw : IH_shift_k0 (targetLFam (shiftFam m n d (S.image (fun y => d - y)) 0)) := by
        rw [shiftFam_swap hS, targetLFam_image_swap]; exact hIH
      have hmem_sw : (b_top, a_top) ∈ shiftFam m n d (S.image (fun y => d - y)) 0 := by
        rw [shiftFam_swap hS]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
      have hW_cg_sw : layerW (shiftFam m n d (S.image (fun y => d - y)) 0) (D + 1) ≤
          countGe b_top D + countGe a_top 2 - 1 := by
        rw [shiftFam_swap hS, layerW_image_swap]
        have h1 : layerW (shiftFam n m d S 0) (D + 1) ≤ countGe a_top 2 + countGe b_top D - 1 := by
          simpa [ha_eq2, hb_eqD] using hW_cg
        omega
      have hW_tau_sw : layerW (shiftFam m n d (S.image (fun y => d - y)) 0) (D + 1) ≤ tauAB G 1 (D - 1) := by
        rw [shiftFam_swap hS, layerW_image_swap]
        simpa [ha_eq2, hb_eqD] using hW_tau
      have hres := gap3_nonshift_k0 hD hdeg hm hn hS_sw hG_sw hell_sw hnu_sw hIH_sw
        b_top a_top hmem_sw hb_eqD ha_eq2 hW_cg_sw hW_tau_sw
      rw [shiftFam_swap hS, targetLFam_image_swap] at hres
      exact hres

/-- Existence of a finite host graph on `Fin N` arrowing `(starForest s n, starForest t m)`. -/
private lemma exists_arrows_starForest_k0 {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), Arrows H (starForest s n) (starForest t m) := by
  let K := s + t - 1
  let L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  let H0 := starForest K L
  let V0 := Σ idx : Fin K, Fin (L idx + 1)
  let N := Fintype.card V0
  let e : V0 ≃ Fin N := Fintype.equivFin V0
  let H : SimpleGraph (Fin N) := H0.comap e.symm
  refine ⟨N, H, ?_⟩
  intro R hRH
  let R0 : SimpleGraph V0 := R.comap e
  have hR0 : R0 ≤ H0 := fun u v huv => by simpa [H] using hRH huv
  rcases starForest_arrows_host s t hs ht n m hn hm R0 hR0 with h1 | h2
  · left; obtain ⟨c⟩ := h1
    let f : R0.Copy R := ⟨⟨e, fun {u v} h => h⟩, e.injective⟩
    exact ⟨f.comp c⟩
  · right; obtain ⟨c⟩ := h2
    let f : (H0 \ R0).Copy (H \ R) :=
      ⟨⟨e, fun {u v} h => ⟨by simpa [H] using h.1, h.2⟩⟩, e.injective⟩
    exact ⟨f.comp c⟩

/-- **Erdős Problem #561 (`Erdos561.erdos_561`)**:
Matches `Erdos561.erdos_561` in `FormalConjectures/ErdosProblems/561.lean` verbatim. -/
theorem erdos_561 :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey
        (fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0)))
        (fromRel (fun (u v : Σ i : Fin t, Fin (m i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))) =
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  intro s t hs ht n m hn hm hn1 hm1
  change sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0
  apply le_antisymm
  · exact erdos_561_upper_bound s t hs ht n m hn hm
  · refine le_sizeRamsey_of_forall_arrows (exists_arrows_starForest_k0 hs ht hn hm) ?_
    intro N F hF
    have hvn := isValidSeq_ofFn hs hn hn1
    have hvm := isValidSeq_ofFn ht hm hm1
    have hArrFam : ArrowsFam F (shiftFam (List.ofFn n) (List.ofFn m) 0 (Finset.range (0 + 1)) 0) := by
      rw [shiftFam_range_eq_dkFam]
      intro p hp
      rw [dkFam_zero_zero hvn hvm, Finset.mem_singleton] at hp
      rw [hp]
      exact arrows_starForestL_of_starForest hF
    have hbound := shiftFam_k0_edge_lower_bound_of_step3
      (fun L_bound hIH {N D} hD {G n' m'} hn' hm' {d S} hS hG hell hL hdeg hnu => by
        subst hL
        exact shiftFam_step3_k0 hD hn' hm' hS hG hell hdeg hnu hIH)
      hvn hvm (fun x hx => by have := Finset.mem_range.mp hx; omega) hArrFam
    rw [shiftFam_range_eq_dkFam, targetLFam_dkFam_zero_zero_eq_targetL hs ht hn hm hn1 hm1] at hbound
    exact hbound

end Erdos561
