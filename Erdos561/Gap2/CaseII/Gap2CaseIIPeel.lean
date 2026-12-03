module

public import Erdos561.Gap3.Core.ShiftFamK0

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Basic `layerW` & Pure Vertex-Set Shift Helpers -/

lemma layerW_eq_zero_of_ellFam_lt {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) {h : ℕ}
    (hlt : ellFam F 2 < h) : layerW F h = 0 := by
  unfold layerW
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hle : ellFam F j ≤ ellFam F 2 := ellFam_antitone hF le_rfl hj2
  omega

lemma layerW_le_tauAB_of_arrowsFam {N : ℕ} {H : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hH : ArrowsFam H F)
    {h : ℕ} (hh : 2 ≤ h) (hpos : 1 ≤ layerW F h) :
    ∃ α β, α + β = h - 1 ∧ layerW F h ≤ tauAB H α β := by
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have h0 : layerW ∅ h = 0 := by
      unfold layerW; simp [lenFam]
    omega
  obtain ⟨⟨a, b⟩, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hFne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  have hWh_eq : layerW F h = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF h (by omega), hpmax]
  have hWh_pos' : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by omega
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hF (a, b) hp).1 (hF (a, b) hp).2 (h := h) (by omega) hWh_pos'
  refine ⟨u - 1, v - 1, by omega, ?_⟩
  rw [hWh_eq, hWeq]
  exact tauAB_ge_of_arrows (hH (a, b) hp) hu1 hv1 hAu hBv

lemma arrowsFam_shiftFam_deleteVertsEdges {N : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hH : ArrowsFam H (shiftFam n m d S k)) (U : Finset (Fin N)) :
    ArrowsFam (deleteVertsEdges H U)
      (shiftFam n m (d + U.card) (finsetAdd S (Finset.range (U.card + 1))) k) := by
  have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hH [] List.nodup_nil
    List.Pairwise.nil U
  have hdel : delIntEdgesList H [] = H := rfl
  have hach : achievableSet ([] : List (Finset (Fin N))) U = Finset.range (U.card + 1) := by
    ext w
    rw [mem_achievableSet_iff, Finset.mem_range]
    constructor
    · rintro ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
      have hKs0 : Ks_R = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      subst hKs0; simp; omega
    · intro hw
      exact ⟨∅, Finset.empty_subset _, w, by omega, by simp⟩
  simpa only [hdel, List.map_nil, List.sum_nil, zero_add, hach] using h1

lemma targetLFam_shiftFam_full_shift_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (Δ : ℕ) :
    targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) ≤
      targetLFam (shiftFam n m d S k) := by
  rw [targetLFam_shiftFam_full_shift hn hm d k hS Δ]
  have hF := isValidFam_shiftFam hn hm d S k
  rw [targetLFam_eq_sum_layerW hF]
  exact Finset.sum_le_sum (fun h _ => Nat.sub_le _ _)

lemma finsetAdd_range_le {d Δ : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    ∀ z ∈ finsetAdd S (Finset.range (Δ + 1)), z ≤ d + Δ := by
  intro z hz
  rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
  have := hS x hx; have := Finset.mem_range.mp hw; omega

/-! ### 2. `golden_peel_tauAB` (Pure Vertex-Set Greedy Degree Peel) -/

/-- **Pure Vertex-Set Golden Peel (`golden_peel_tauAB`)**:
For any `H` arrowing `F' = shiftFam n m d' S' k` with `targetLFam F' < L_bound` and `IH_shift L_bound`:
for any subset `A ⊆ Icc 1 D`, any `h_star ∈ Icc 2 D` with `A.card ≤ h_star - 1`, and any
`α' + β' = h_star - 1`:
`(∑ h ∈ A, layerW F' h) + (h_star - 1 - A.card) * tauAB H α' β' ≤ H.edgeSet.ncard`! -/
theorem golden_peel_tauAB {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 D)
    {h_star α' β' : ℕ} (hh2 : 2 ≤ h_star) (hA_card : A.card ≤ h_star - 1)
    (hαβ : α' + β' = h_star - 1) :
    (∑ h ∈ A, layerW (shiftFam n m d' S' k) h) +
      (h_star - 1 - A.card) * tauAB H α' β' ≤ H.edgeSet.ncard := by
  set F' := shiftFam n m d' S' k
  obtain ⟨U, hUdeg, _, he_U⟩ := greedy_deg_extract H (h_star - 1) (by omega)
  have hcol : HasABColoring (deleteVertsEdges H U) α' β' :=
    hasABColoring_of_deg_lt_add (fun v => by have := hUdeg v; omega)
  have htau_le : tauAB H α' β' ≤ U.card := tauAB_le_of_coloring hcol
  set F'' := shiftFam n m (d' + U.card) (finsetAdd S' (Finset.range (U.card + 1))) k
  have hArr'' : ArrowsFam (deleteVertsEdges H U) F'' :=
    arrowsFam_shiftFam_deleteVertsEdges hn hm hS' hH U
  have hS'' : ∀ z ∈ finsetAdd S' (Finset.range (U.card + 1)), z ≤ d' + U.card :=
    finsetAdd_range_le hS'
  have hL''_lt : targetLFam F'' < L_bound :=
    lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS' U.card) hLlt
  have he_rem : targetLFam F'' ≤ (deleteVertsEdges H U).edgeSet.ncard :=
    hIH le_rfl hn hm hS'' hArr'' hL''_lt
  have hL''_eq : targetLFam F'' = ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm d' k hS' U.card
  -- For every `h ∈ A`, `layerW F' h ≤ U.card + (layerW F' h - U.card)` (and if `ellFam F' 2 < h`, `layerW F' h = 0`)
  set A₁ := A.filter (fun h => h ≤ ellFam F' 2)
  have hA₁_sub_A : A₁ ⊆ A := Finset.filter_subset ..
  have hA₁_sub_I : A₁ ⊆ Finset.Icc 1 (ellFam F' 2) := fun h hh => by
    rw [Finset.mem_filter] at hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub hh.1)).1, hh.2⟩
  have hsum_A_eq : ∑ h ∈ A, layerW F' h = ∑ h ∈ A₁, layerW F' h := by
    rw [Finset.sum_subset hA₁_sub_A]
    intro h hh hnot
    have hgt : ellFam F' 2 < h := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨hh, hle⟩)
    exact layerW_eq_zero_of_ellFam_lt (isValidFam_shiftFam hn hm d' S' k) hgt
  have hsum_A₁_le : ∑ h ∈ A₁, layerW F' h ≤ A₁.card * U.card + targetLFam F'' := by
    calc ∑ h ∈ A₁, layerW F' h
        ≤ ∑ h ∈ A₁, (U.card + (layerW F' h - U.card)) :=
          Finset.sum_le_sum (fun _ _ => by omega)
      _ = A₁.card * U.card + ∑ h ∈ A₁, (layerW F' h - U.card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ A₁.card * U.card + ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) := by
          exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset hA₁_sub_I) _
      _ = A₁.card * U.card + targetLFam F'' := by rw [hL''_eq]
  have hA₁_card_le : A₁.card ≤ A.card := Finset.card_le_card hA₁_sub_A
  have hmul1 : A₁.card * U.card ≤ A.card * U.card := Nat.mul_le_mul_right _ hA₁_card_le
  have hmul2 : (h_star - 1 - A.card) * tauAB H α' β' ≤ (h_star - 1 - A.card) * U.card :=
    Nat.mul_le_mul_left _ htau_le
  have hadd_mul : A.card * U.card + (h_star - 1 - A.card) * U.card = (h_star - 1) * U.card := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hA_card]
  omega


end Erdos561
