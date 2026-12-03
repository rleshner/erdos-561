module

public import Erdos561.Step3.Step3ClosedForm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### Part 2A: Strong Induction Hypothesis & Core Wrappers -/

/-- Strong induction hypothesis for `dkFam n m d k` with `targetLFam < L_bound`. -/
def IH_dk (L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ},
    IsValidSeq n → IsValidSeq m →
    ArrowsFam G (dkFam n m d k) →
    targetLFam (dkFam n m d k) < L_bound →
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard

/-- Symmetry of `HasABColoring`. -/
lemma hasABColoring_symm {N : ℕ} {G : SimpleGraph (Fin N)} {α β : ℕ}
    (h : HasABColoring G α β) : HasABColoring G β α := by
  rcases h with ⟨R, hRle, hRdeg, hBdeg⟩
  refine ⟨G \ R, sdiff_le, hBdeg, ?_⟩
  have hEq : G \ (G \ R) = R := by
    ext u v
    simp only [sdiff_adj]
    exact ⟨fun ⟨hG, hnot⟩ => by by_contra hR; exact hnot ⟨hG, hR⟩,
           fun hR => ⟨hRle hR, fun h => h.2 hR⟩⟩
  rw [hEq]
  intro _ v; convert hRdeg v

/-- Symmetry of `tauAB`. -/
lemma tauAB_symm {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    tauAB G α β = tauAB G β α := by
  have hle : ∀ a b, tauAB G a b ≤ tauAB G b a := fun a b => by
    obtain ⟨U, hcol, hcard⟩ := exists_min_tauAB G b a
    rw [← hcard]
    exact tauAB_le_of_coloring (hasABColoring_symm hcol)
  exact le_antisymm (hle α β) (hle β α)

/-- Single-pair application of `IH_dk` using `dkFam a b 0 0 = {(a, b)}`. -/
lemma single_pair_ih_bound {L_bound N : ℕ} (hIH : IH_dk L_bound)
    {H : SimpleGraph (Fin N)} {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows H (starForestL a) (starForestL b))
    (hlt : targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) < L_bound) :
    targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) ≤ H.edgeSet.ncard := by
  have hdk : dkFam a b 0 0 = {(a, b)} := dkFam_zero_zero ha hb
  have hArrF : ArrowsFam H (dkFam a b 0 0) := by
    intro p hp
    rw [hdk, Finset.mem_singleton] at hp
    rw [hp]
    exact hArr
  rw [← hdk] at hlt ⊢
  exact hIH ha hb hArrF hlt

/-- If `ellFam F 2 = D + 1`, then `targetLFam F = ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h`. -/
lemma targetLFam_eq_sum_layerW_D {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) {D : ℕ}
    (hell : ellFam F 2 = D + 1) :
    targetLFam F = ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h := by
  rw [targetLFam_eq_sum_layerW hF, hell]

/-- For `h ≥ 1`, if `layerW F h = 0` or every pair `(a, b) ∈ F` with `1 ≤ layerW {(a, b)} h`
has `layerW {(a, b)} h ≤ B`, then `layerW F h ≤ B`. -/
lemma layerW_le_of_forall_mem {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {h B : ℕ} (hh : 1 ≤ h)
    (hbound : ∀ p ∈ F, layerW ({p} : Finset (List ℕ × List ℕ)) h ≤ B) :
    layerW F h ≤ B := by
  rw [layerW_eq_sup_singleton hF h hh]
  exact Finset.sup_le hbound

/-- In Branch II (`D ≥ 3`, `Δ(G) ≤ D`, `ellFam F 2 = D + 1`, and no pair in `F` has `3 ≤ a[0] ∧ 3 ≤ b[0]`
with `a[0] + b[0] = D + 2`), we have `layerW F (D + 1) ≤ tauAB G 1 (D - 1)`. -/
lemma layerW_top_le_tauAB_branch2 {N D : ℕ} (hD : 3 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hell : ellFam F 2 = D + 1)
    (hno_b1 : ∀ p ∈ F, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2)) :
    layerW F (D + 1) ≤ tauAB G 1 (D - 1) := by
  refine layerW_le_of_forall_mem hF (by omega) (fun p hp => ?_)
  by_cases hpos : 1 ≤ layerW ({p} : Finset (List ℕ × List ℕ)) (D + 1)
  · have hp1 := (hF p hp).1; have hp2 := (hF p hp).2
    have h01 := isValidSeq_length_pos hp1; have h02 := isValidSeq_length_pos hp2
    obtain ⟨hhead1, hhead2⟩ := head_le_of_arrows_deg_le hp1 hp2 hdeg (hG p hp)
    have hsum_le : p.1[0]'h01 + p.2[0]'h02 - 1 ≤ D + 1 := by
      have h1 : p.1[0]'h01 + p.2[0]'h02 - 1 ≤ ellPair p.1 p.2 2 := by
        simpa [ellPair] using le_ell_of_add (n := fun i => p.1[i]) (m := fun j => p.2[j]) ⟨0, h01⟩ ⟨0, h02⟩ rfl
      have h2 : ellPair p.1 p.2 2 ≤ ellFam F 2 := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hp
      omega
    obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ := layerW_singleton_achieved hp1 hp2 (by omega) hpos
    have hu_le : u ≤ p.1[0]'h01 := by
      rw [countGe_eq_card_fin] at hAu
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hAu
      exact le_trans (Finset.mem_filter.mp hi).2
        (isValidSeq_antitone hp1 (show (⟨0, h01⟩ : Fin p.1.length) ≤ i from Nat.zero_le _))
    have hv_le : v ≤ p.2[0]'h02 := by
      rw [countGe_eq_card_fin] at hBv
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hBv
      exact le_trans (Finset.mem_filter.mp hj).2
        (isValidSeq_antitone hp2 (show (⟨0, h02⟩ : Fin p.2.length) ≤ j from Nat.zero_le _))
    have hsum_eq : p.1[0]'h01 + p.2[0]'h02 = D + 2 := by omega
    have hnot3 : ¬ (3 ≤ p.1[0]'h01 ∧ 3 ≤ p.2[0]'h02) := hno_b1 p hp h01 h02 hsum_eq
    have htau := tauAB_ge_of_arrows (hG p hp) hu1 hv1 hAu hBv
    rw [hWeq]
    have huv_cases : (u = 2 ∧ v = D) ∨ (u = D ∧ v = 2) := by omega
    rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using htau
    · rw [tauAB_symm G]; simpa using htau
  · omega

/-- Cardinality of the disjoint union of Lovász components: `|⋃ Ks| = 2 * w_tot + Ks.length`. -/
lemma lovasz_biUnion_card {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    (Ks.toFinset.biUnion id).card =
      2 * (Ks.map (fun K => (K.card - 1) / 2)).sum + Ks.length := by
  have hpd : Set.PairwiseDisjoint (Ks.toFinset : Set (Finset (Fin N))) id := by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ K₁ ∈ L, ∀ K₂ ∈ L, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons K L' ih =>
        intro hP K₁ h₁ K₂ h₂ hne
        rw [List.pairwise_cons] at hP
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · exact hP.1 K₂ h₂'
        · exact (hP.1 K₁ h₁').symm
        · exact ih hP.2 K₁ h₁' K₂ h₂' hne
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hK₁ hK₂
    exact haux Ks hdisj K₁ hK₁ K₂ hK₂ hne
  rw [Finset.card_biUnion hpd]
  have hsum_eq : ∑ K ∈ Ks.toFinset, (id K).card = (Ks.map (fun K => K.card)).sum := by
    simpa using (List.sum_toFinset (fun K : Finset (Fin N) => K.card) hnd)
  rw [hsum_eq]
  clear hpd hsum_eq hnd hdisj
  induction Ks with
  | nil => simp
  | cons K L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hK := lovaszComp_card_eq (hcomp K (List.mem_cons_self ..))
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    omega

/-- Notice `K.card / 2 = (K.card - 1) / 2` for every odd-order Lovász component `K`. -/
lemma lovasz_sum_half_eq {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
  congr 1
  refine List.map_congr_left (fun K hK => ?_)
  have := lovaszComp_card_eq (hcomp K hK)
  omega

/-- Lower bound on `e_const`: `Ks.length ≤ e_const` always, and `(D / 2) * Ks.length ≤ e_const` when `b_tot = 0`. -/
lemma lovasz_e_const_bounds {N D α β : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    ((Ks.map (bdryDef G D)).sum = 0 →
      (D / 2) * Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := hcomp K (List.mem_cons_self ..)
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    have h1 : 1 ≤ (D - bdryDef G D K) / 2 := by have := hK.hb_le; have := hK.hb_par; omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, fun hb0 => ?_⟩
    have hbK : bdryDef G D K = 0 := by omega
    have hbL : (L.map (bdryDef G D)).sum = 0 := by omega
    have h2 := hih.2 hbL
    rw [hbK, Nat.sub_zero]
    have hmul : D / 2 * (L.length + 1) = D / 2 * L.length + D / 2 := by ring
    omega

/-- Upper bound on the shift sum:
`∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤ (D - 1) * Δ + min (layerW F D) Δ + min (layerW F (D + 1)) Δ`,
and also `≤ D * Δ + min (layerW F (D + 1)) Δ`. -/
lemma sum_layerW_min_bounds {F : Finset (List ℕ × List ℕ)} {D Δ : ℕ} (hD : 2 ≤ D) :
    (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤
      (D - 1) * Δ + min (layerW F D) Δ + min (layerW F (D + 1)) Δ) ∧
    (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤
      D * Δ + min (layerW F (D + 1)) Δ) := by
  have hsplit1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : D + 1 ∉ Finset.Icc 1 D := by simp
  have hsplit2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot2 : D ∉ Finset.Icc 1 (D - 1) := by simp; omega
  have hle_D : ∑ h ∈ Finset.Icc 1 D, min (layerW F h) Δ ≤ D * Δ := by
    calc ∑ h ∈ Finset.Icc 1 D, min (layerW F h) Δ
        ≤ ∑ _h ∈ Finset.Icc 1 D, Δ := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = D * Δ := by simp [Nat.card_Icc]
  have hle_Dm1 : ∑ h ∈ Finset.Icc 1 (D - 1), min (layerW F h) Δ ≤ (D - 1) * Δ := by
    calc ∑ h ∈ Finset.Icc 1 (D - 1), min (layerW F h) Δ
        ≤ ∑ _h ∈ Finset.Icc 1 (D - 1), Δ := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = (D - 1) * Δ := by simp [Nat.card_Icc]
  rw [hsplit1, Finset.sum_insert hnot1]
  constructor
  · rw [hsplit2, Finset.sum_insert hnot2]; omega
  · omega

/-- **Shift IH Wrapper (`shift_ih_bound`)**:
Whenever `hshift` holds and `1 ≤ w_tot + X.card`, applying `shift_dkFam_w1_w2` + `IH_dk` gives
`D * (w_tot + X.card) + e_const + (targetLFam F - ∑_{h=1}^{D+1} min(W_h, w_tot + X.card)) ≤ G.edgeSet.ncard`. -/
lemma shift_ih_bound {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    let F := dkFam n m d k
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let Δ := w_tot + X.card
    D * Δ + e_const + (targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ) ≤
      G.edgeSet.ncard := by
  intro F w_tot e_const Δ
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := lovasz_sum_half_eq Ks hcomp
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) (dkFam n m (d + Δ) k) := by
    have h := shift_dkFam_w1_w2 hn hm hG Ks hnd hdisj X hshift
    rw [hw_eq, add_assoc] at h
    exact h
  have hL_shift := targetLFam_dkFam_shift hn hm d k Δ
  rw [hell] at hL_shift
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    dsimp only [F] at this; omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_dkFam hn hm d k
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hlen : 1 ≤ lenFam F := by
      have : p.1.length + p.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    have hell2 : 1 ≤ ellFam F 2 := by dsimp only [F]; omega
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hell2⟩⟩
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ) (fun _ _ => Nat.zero_le _) hmem
    dsimp only [Δ, w_tot] at hle ⊢; omega
  have hL_pos : 1 ≤ targetLFam F := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans hW1_pos (Finset.single_le_sum (f := fun h => layerW F h) (fun _ _ => Nat.zero_le _) hmem)
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ)) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ) = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [F]; omega)
  have hL_sub : targetLFam (dkFam n m (d + Δ) k) = targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ := by
    dsimp only [F, Δ] at hL_shift hsum_add ⊢; omega
  have hlt : targetLFam (dkFam n m (d + Δ) k) < targetLFam F := by
    dsimp only [F, Δ] at hL_sub hmin1_pos hL_pos ⊢; omega
  have hH_lb : targetLFam (dkFam n m (d + Δ) k) ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard :=
    hIH hn hm hArrH hlt
  have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
  dsimp only [F, w_tot, e_const, Δ] at hL_sub hH_lb hDmul ⊢
  omega

/-- **Matching Conservation Wrapper on Lovász Components `Ks` + Greedy Vertices `X`**:
Applies `edges_ge_matching_conservation` with `V_K := Ks.toFinset.biUnion id` and `X`, using
`delIntEdges G V_K ≤ delIntEdgesList G Ks` and `Disjoint X V_K` (since every `v ∈ V_K` has
`G_rem.degree v ≤ b_K ≤ D - 2 < D ≤ G_rem.degree x` for `x ∈ X`)! -/
theorem edges_ge_matching_conservation_Ks {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (ha2 : 2 ≤ a[0]'(isValidSeq_length_pos ha))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (X : Finset (Fin N))
    (hX_deg : ∀ v ∈ X, D ≤ (delIntEdgesList G Ks).degree v)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) :
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let a1 := a[0]'(isValidSeq_length_pos ha)
    let p := countGe a a1
    let t := b.length
    let b1 := b[0]'(isValidSeq_length_pos hb)
    let Sb := ∑ j : Fin b.length, (b[j] - 1)
    let rR := min X.card (p - 1)
    let rB := X.card - rR
    let iOut := t - (2 * w_tot + Ks.length) / 2 - rB
    D * w_tot + e_const + D * X.card +
      (2 * t + Sb - (2 * w_tot + Ks.length) - (b1 + 1) * rB) +
      (a1 - 2) * iOut + min (p - 1 - rR) iOut ≤ G.edgeSet.ncard := by
  intro w_tot e_const a1 p t b1 Sb rR rB iOut
  set V_K : Finset (Fin N) := Ks.toFinset.biUnion id
  have hVK_card : V_K.card = 2 * w_tot + Ks.length := lovasz_biUnion_card Ks hnd hdisj hcomp
  have hmc := edges_ge_matching_conservation ha hb hArr ha2 V_K X
  dsimp only at hmc
  rw [hVK_card] at hmc
  -- Show `G.edgeSet.ncard - (deleteVertsEdges (delIntEdges G V_K) X).edgeSet.ncard ≥ D * w_tot + e_const + D * X.card`!
  -- Because `delIntEdges G V_K ≤ delIntEdgesList G Ks`, hence `deleteVertsEdges (delIntEdges G V_K) X ≤ deleteVertsEdges (delIntEdgesList G Ks) X`!
  have hle_rem : delIntEdges G V_K ≤ delIntEdgesList G Ks := by
    have hnot_in : ∀ (L : List (Finset (Fin N))) (G₀ : SimpleGraph (Fin N)),
        (∀ K ∈ L, K ⊆ V_K) → delIntEdges G₀ V_K ≤ delIntEdgesList G₀ L := by
      intro L; induction L with
      | nil => intro G₀ _ x y hxy; exact hxy.1
      | cons K L' ihL =>
        intro G₀ hsub x y hxy
        have hstep : (delIntEdges (G₀ \ inducedOn G₀ K) V_K).Adj x y := by
          refine ⟨⟨hxy.1, fun hK => hxy.2 ⟨hsub K (List.mem_cons_self ..) hK.1,
            hsub K (List.mem_cons_self ..) hK.2.1, hK.2.2⟩⟩,
            fun h => hxy.2 ⟨h.1, h.2.1, h.2.2.1⟩⟩
        exact ihL (G₀ \ inducedOn G₀ K) (fun C hC => hsub C (List.mem_cons_of_mem _ hC)) hstep
    exact hnot_in Ks G (fun K hK x hx => Finset.mem_biUnion.mpr ⟨K, List.mem_toFinset.mpr hK, hx⟩)
  have hle_H : deleteVertsEdges (delIntEdges G V_K) X ≤ deleteVertsEdges (delIntEdgesList G Ks) X :=
    fun u v huv => ⟨hle_rem huv.1, huv.2.1, huv.2.2⟩
  have hnc_H : (deleteVertsEdges (delIntEdges G V_K) X).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle_H) (Set.toFinite _)
  have hnc_rem : (delIntEdges G V_K).edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (fun _ _ h => h.1)) (Set.toFinite _)
  have hnc_HX : (deleteVertsEdges (delIntEdges G V_K) X).edgeSet.ncard ≤ (delIntEdges G V_K).edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (fun _ _ h => h.1)) (Set.toFinite _)
  have hdel_ge : D * w_tot + e_const + D * X.card ≤
      (G.edgeSet.ncard - (delIntEdges G V_K).edgeSet.ncard) +
        ((delIntEdges G V_K).edgeSet.ncard - (deleteVertsEdges (delIntEdges G V_K) X).edgeSet.ncard) := by
    dsimp only [w_tot, e_const] at he_del ⊢; omega
  dsimp only [w_tot, e_const, a1, p, t, b1, Sb, rR, rB, iOut] at hdel_ge hmc ⊢
  omega

/-! ### Part 2B: Branch II Shift Regime (`D = 3`, `b_tot = 0`, `W_D ≤ E_D`) -/

/-- **Branch II Shift (`D = 3`)**: Closed in 5 lines since `e_const = Ks.length ≥ W_4 + 1`! -/
theorem dkFam_step3_branch2_shift_D3 {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = 4)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 3)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G 3 1 2 K)
    (he_del : G.edgeSet.ncard = 3 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (htau_D3 : tauAB G 1 2 + 1 ≤ Ks.length ∧ (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = Ks.length)
    (X : Finset (Fin N))
    (he_X : 3 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del X he_X hpos hshift
  dsimp only at hsh
  have hW4 : layerW (dkFam n m d k) 4 ≤ tauAB G 1 2 :=
    layerW_top_le_tauAB_branch2 (D := 3) le_rfl hdeg (isValidFam_dkFam hn hm d k) hG hell
      (fun p _ h1 h2 hsum => by omega)
  have hsum_le := (sum_layerW_min_bounds (F := dkFam n m d k) (D := 3)
    (Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (by omega)).2
  have hmin_le : min (layerW (dkFam n m d k) 4) ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      layerW (dkFam n m d k) 4 := min_le_left _ _
  have h31 : (3 : ℕ) + 1 = 4 := rfl
  rw [h31] at hsh hsum_le
  omega

/-- **Branch II Shift (`b_tot = 0`, ALL `D ≥ 3`)**: Closed in 5 lines since `e_const ≥ Ks.length ≥ W_{D+1}`! -/
theorem dkFam_step3_branch2_shift_b0 {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hno_b1 : ∀ p ∈ dkFam n m d k, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2))
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (htau_b0 : tauAB G 1 (D - 1) ≤ Ks.length)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del X he_X hpos hshift
  dsimp only at hsh
  have hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G 1 (D - 1) :=
    layerW_top_le_tauAB_branch2 hD hdeg (isValidFam_dkFam hn hm d k) hG hell hno_b1
  have hec_ge : Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum :=
    (lovasz_e_const_bounds (by omega) Ks hcomp).1
  have hsum_le := (sum_layerW_min_bounds (F := dkFam n m d k) (D := D)
    (Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (by omega)).2
  have hmin_le : min (layerW (dkFam n m d k) (D + 1)) ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      layerW (dkFam n m d k) (D + 1) := min_le_left _ _
  omega

/-- **Branch II Shift (`D ≥ 4`, `W_D ≤ E_D`)**: Closed in 5 lines by `exact_hitting_deg_D_uncond` + USD! -/
theorem dkFam_step3_branch2_shift_WD_le_ED {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hno_b1 : ∀ p ∈ dkFam n m d k, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2))
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d k)
    (hBq : 1 ≤ countGe b_star D)
    (hWD_le : layerW (dkFam n m d k) D ≤ a_star.length + countGe b_star D - 1)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (husd : tauAB G 1 (D - 1) + 1 ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ((Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum))
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_ih_bound hn hm hG hell hIH Ks hnd hdisj hcomp he_del X he_X hpos hshift
  dsimp only at hsh
  have ha_star := (isValidFam_dkFam hn hm d k (a_star, b_star) hmem_star).1
  have hhit : a_star.length + countGe b_star D - 1 ≤ X.card + (Ks.map (domNumOn G)).sum :=
    exact_hitting_deg_D_uncond (by omega) ha_star (hG (a_star, b_star) hmem_star) hBq Ks hcomp X hHdeg
  have hWtop : layerW (dkFam n m d k) (D + 1) ≤ tauAB G 1 (D - 1) :=
    layerW_top_le_tauAB_branch2 (by omega) hdeg (isValidFam_dkFam hn hm d k) hG hell hno_b1
  have hsum_le := (sum_layerW_min_bounds (F := dkFam n m d k) (D := D)
    (Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (by omega)).1
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  have hmD : min (layerW (dkFam n m d k) D) Δ ≤ layerW (dkFam n m d k) D := min_le_left _ _
  have hmD1 : min (layerW (dkFam n m d k) (D + 1)) Δ ≤ layerW (dkFam n m d k) (D + 1) := min_le_left _ _
  have hDmul : D * Δ = (D - 1) * Δ + Δ := by
    have : (D - 1) + 1 = D := by omega
    conv_lhs => rw [← this, Nat.add_mul, one_mul]
  omega

end Erdos561
