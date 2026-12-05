module

public import Erdos561.Engine.VDTutteBergeCore
public import Erdos561.Step3.Step3ClosedForm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Inclusion and full-range shifts -/

lemma shiftFam_range_eq_dkFam (n m : List ℕ) (d k : ℕ) :
    shiftFam n m d (Finset.range (d + 1)) k = dkFam n m d k := rfl

lemma shiftFam_mono_S {n m : List ℕ} {d k : ℕ} {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) :
    shiftFam n m d S₁ k ⊆ shiftFam n m d S₂ k := by
  intro p hp
  rcases mem_shiftFam_iff.mp hp with ⟨hne, x, hx, c, hc, h1, h2⟩
  exact mem_shiftFam_iff.mpr ⟨hne, x, hsub hx, c, hc, h1, h2⟩

lemma shiftFam_zero_singleton {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) :
    shiftFam n m 0 {0} 0 = {(n, m)} := by
  have hrange : ({0} : Finset ℕ) = Finset.range 1 := by ext x; simp
  rw [hrange, shiftFam_range_eq_dkFam]
  exact dkFam_zero_zero hn hm

/-! ### 2. Iterated full shifts and strong induction -/

/-- Minkowski sum `S + T := {x + w | x ∈ S, w ∈ T}`. -/
def finsetAdd (S T : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun x => T.image (fun w => x + w))

lemma mem_finsetAdd_iff {S T : Finset ℕ} {z : ℕ} :
    z ∈ finsetAdd S T ↔ ∃ x ∈ S, ∃ w ∈ T, x + w = z := by
  unfold finsetAdd; simp only [Finset.mem_biUnion, Finset.mem_image]

lemma finsetAdd_range_one (S : Finset ℕ) : finsetAdd S (Finset.range 1) = S := by
  ext z; simp only [mem_finsetAdd_iff, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    have hw0 : w = 0 := by omega
    subst hw0; simpa using hx
  · intro hz; exact ⟨z, hz, 0, by omega, by omega⟩

lemma finsetAdd_range_succ (S : Finset ℕ) (Δ : ℕ) :
    finsetAdd S (Finset.range (Δ + 2)) =
      finsetAdd S (Finset.range (Δ + 1)) ∪ (finsetAdd S (Finset.range (Δ + 1))).image (· + 1) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_image, mem_finsetAdd_iff, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    by_cases hw0 : w = 0
    · left; exact ⟨x, hx, 0, by omega, by omega⟩
    · right; exact ⟨x + (w - 1), ⟨x, hx, w - 1, by omega, rfl⟩, by omega⟩
  · rintro (⟨x, hx, w, hw, rfl⟩ | ⟨y, ⟨x, hx, w, hw, rfl⟩, rfl⟩)
    · exact ⟨x, hx, w, by omega, rfl⟩
    · exact ⟨x, hx, w + 1, by omega, by omega⟩

lemma ellFam_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (t : ℕ) :
    ∀ i, 2 ≤ i → ellFam (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) i =
      ellFam (shiftFam n m d S k) (i + t) := by
  have hS_t : ∀ t, ∀ z ∈ finsetAdd S (Finset.range (t + 1)), z ≤ d + t := by
    intro t z hz
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := Finset.mem_range.mp hw; omega
  induction t with
  | zero => intro r _; simp only [Nat.add_zero, Nat.zero_add, finsetAdd_range_one]
  | succ t iht =>
    intro r hr
    have hstep := step1Fam_shiftFam hn hm (k := k) (hS_t t)
    have hval := isValidFam_shiftFam hn hm (d + t) (finsetAdd S (Finset.range (t + 1))) k
    rw [show d + (t + 1) = (d + t) + 1 by omega, finsetAdd_range_succ, ← hstep,
        ellFam_step1Fam hval hr, iht (r + 1) (by omega)]
    congr 1; omega

/-- A full shift subtracts its size from every positive layer width. -/
lemma layerW_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (t : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) h =
      layerW (shiftFam n m d S k) h - t :=
  layerW_of_shifted_rows (isValidFam_shiftFam hn hm _ _ _) (isValidFam_shiftFam hn hm _ _ _)
    (ellFam_shiftFam_full_shift hn hm hS t) hh

/-- Exact layer-width shift identity for `shiftFam` under full shift `S + [0..Δ]`. -/
theorem targetLFam_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (d k : ℕ) {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (Δ : ℕ) :
    targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (ellFam (shiftFam n m d S k) 2),
        (layerW (shiftFam n m d S k) h - Δ) :=
  targetLFam_of_shifted_rows (isValidFam_shiftFam hn hm _ _ _) (isValidFam_shiftFam hn hm _ _ _)
    (ellFam_shiftFam_full_shift hn hm hS Δ)

/-- Strong induction hypothesis for arbitrary `shiftFam n m d S k` with `∀ x ∈ S, x ≤ d`. -/
def IH_shift (L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
    IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S k) →
    targetLFam (shiftFam n m d S k) < L_bound →
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard

lemma ih_shift_single_pair {L_bound N : ℕ} (hIH : IH_shift L_bound)
    {H : SimpleGraph (Fin N)} {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows H (starForestL a) (starForestL b))
    (hlt : targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) < L_bound) :
    targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) ≤ H.edgeSet.ncard := by
  have h0 := shiftFam_zero_singleton ha hb
  have hArrF : ArrowsFam H (shiftFam a b 0 {0} 0) := fun p hp => by
    rw [h0, Finset.mem_singleton] at hp; rw [hp]; exact hArr
  rw [← h0] at hlt ⊢
  exact hIH ha hb (fun x hx => by simp at hx; omega) hArrF hlt

/-- **Master Strong Induction Skeleton for `shiftFam`**:
Handles Base `ℓ₂ ≤ 1`, Base `ℓ₂ = 2`, Base `ℓ₂ = 3`, Step 1 (`Δ(G) ≥ ℓ₂`), and Step 2 (`ν(G) ≥ lenFam`),
delegating ONLY Step 3 (`3 ≤ D`, `Δ(G) ≤ D`, `ν(G) ≤ lenFam - 1`). -/
theorem shiftFam_edge_lower_bound_of_step3
    (hStep3 : ∀ (L_bound : ℕ), IH_shift L_bound →
      ∀ {N D : ℕ}, 3 ≤ D → ∀ {G : SimpleGraph (Fin N)}
        {n m : List ℕ}, IsValidSeq n → IsValidSeq m →
        ∀ {d k : ℕ} {S : Finset ℕ}, (∀ x ∈ S, x ≤ d) →
        ArrowsFam G (shiftFam n m d S k) →
        ellFam (shiftFam n m d S k) 2 = D + 1 →
        targetLFam (shiftFam n m d S k) = L_bound →
        (∀ v : Fin N, G.degree v ≤ D) →
        matchingNum G ≤ lenFam (shiftFam n m d S k) - 1 →
        targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard) :
    ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S k) →
      targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ (L_bound : ℕ) {N : ℕ} {G : SimpleGraph (Fin N)}
      {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S k) →
      targetLFam (shiftFam n m d S k) = L_bound →
      targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard from
    fun {N G n m d k S} hn hm hS hG => hmain _ hn hm hS hG rfl
  intro L_bound
  induction L_bound using Nat.strong_induction_on with
  | h L_bound ih =>
    intro N G n m d k S hn hm hS hG hL
    have hIH : IH_shift L_bound := fun hn' hm' hS' hG' hlt => ih _ hlt hn' hm' hS' hG' rfl
    set F := shiftFam n m d S k
    have hF : IsValidFam F := isValidFam_shiftFam hn hm d S k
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
      have hArr1 : ArrowsFam (deleteVertexEdges G v) (shiftFam n m (d + 1) S' k) := by
        rw [← step1Fam_shiftFam hn hm hS]; exact arrowsFam_deleteVertexEdges_step1 hF hG v
      have hT1 : ellFam F 2 + targetLFam (shiftFam n m (d + 1) S' k) = targetLFam F := by
        rw [← step1Fam_shiftFam hn hm hS]; exact targetLFam_step1Fam hF hne
      have hih1 := hIH hn hm hS' hArr1 (by omega)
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
    · obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
      have hArr2 : ArrowsFam (G \ M) (shiftFam n m d S (k + 1)) := by
        rw [← step2Fam_shiftFam d S k]; exact arrowsFam_deleteMatching_step2 hF hG hMG hMdeg
      have hT2 := targetLFam_step2Fam hF hne
      rw [step2Fam_shiftFam d S k] at hT2
      have hih2 := hIH hn hm hS hArr2 (by omega)
      have he2 := (edgeSet_ncard_add_sdiff hMG).symm
      omega
    exact hStep3 L_bound hIH hD hn hm hS hG hellD hL
      (fun v => by have := hdeg v; omega) (by dsimp only [F] at hmatch; omega)

/-- Final Lemma B for `shiftFam`: `targetLFam F - (lenFam F - matchingNum G) ≤ G.edgeSet.ncard`. -/
theorem shiftFam_final_lemma_B {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hne : (shiftFam n m d S k).Nonempty)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift (targetLFam (shiftFam n m d S k))) :
    targetLFam (shiftFam n m d S k) - (lenFam (shiftFam n m d S k) - matchingNum G) ≤
      G.edgeSet.ncard := by
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  have hF := isValidFam_shiftFam hn hm d S k
  have hArr2 : ArrowsFam (G \ M) (shiftFam n m d S (k + 1)) := by
    rw [← step2Fam_shiftFam d S k]; exact arrowsFam_deleteMatching_step2 hF hG hMG hMdeg
  have hT2 := targetLFam_step2Fam hF hne
  rw [step2Fam_shiftFam d S k] at hT2
  have hih2 := hIH hn hm hS hArr2 hT2.2
  have he2 := (edgeSet_ncard_add_sdiff hMG).symm
  omega

end Erdos561
