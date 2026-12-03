module

public import Erdos561.Gap3.Leaf3.Gap3MixedRowShape
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- Full extraction induction only needs the sum of the row bounds. -/
theorem gap3_mixed_full_area {N D d : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hg : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) {Δ : ℕ}
    (hΔ : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card = Δ) (hpos : 0 < Δ)
    (harea : (∑ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h) +
        layerW (shiftFam n m d S 0) (D + 1) ≤
      D * Δ + prefixCredit G D Ks + ∑ h ∈ Icc 1 D,
        layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  apply multi_K_sum_drop_IH_close hD hn hm hS hg hell ih hnd hd (fun _ h => h) hc heX (by rwa [hΔ])
  rw [hΔ]
  have sum := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [Finset.sum_Icc_succ_top (by omega)] at sum
  have post := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) D
  change _ ≤ D * Δ + prefixCredit G D Ks + _
  omega

/-- The red length bounds the total number of blue stars counted above height two. -/
theorem gap3_mixed_blue_tail {N D : ℕ} {G : SimpleGraph (Fin N)} {l z : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hl : IsValidSeq l) (hz : IsValidSeq z)
    (arr : Arrows G (starForestL l) (starForestL z))
    (hnu : matchingNum G ≤ z.length + l.length - 2)
    (A : Finset ℕ) (hc : ∀ h ∈ A, 3 ≤ h) : (∑ h ∈ A, countGe z h) ≤ l.length := by
  have h := w1_excess_after_twos hD hdeg hz hl (arrows_symm arr) hnu
  have hnot : 2 ∉ A := fun h => by
    have := hc 2 h
    omega
  have hsum : (∑ j ∈ insert 2 A, countGe z j) ≤ excessSum z := by
    simp_rw [countGe_eq_card_fin, card_filter]
    rw [Finset.sum_comm]
    apply sum_le_sum
    intro i _
    rw [← card_filter]
    have sub : (insert 2 A).filter (fun h => h ≤ z[i]) ⊆ Icc 2 z[i] := by
      intro j hj
      obtain ⟨hj, le⟩ := mem_filter.mp hj
      refine mem_Icc.mpr ⟨?_, le⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact Nat.le_trans (by decide : 2 ≤ 3) (hc j hj)
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  rw [sum_insert hnot] at hsum
  omega

/-- In the prefix from c through g - 1, the total blue count is at most the red length p.
The spare mass at g covers the excess when its width is at most twice m. Otherwise
the rows at g and D together cover the excess when both widths are at most p / 2. -/
theorem gap3_mixed_prefix_area {D c g p m Δ : ℕ} {W post q : ℕ → ℕ}
    (hc : 3 ≤ c) (hg : g ∈ Icc 1 D) (hpm : p + m ≤ Δ)
    (hsmall : W g ≤ 2 * m ∨ (g < D ∧ 2 * W g ≤ p))
    (hlow : ∀ h ∈ Icc 1 D, h < c → W h ≤ Δ + post h)
    (hpre : ∀ h ∈ Icc 1 D, c ≤ h → h < g → W h ≤ p + q h)
    (hhi : ∀ h ∈ Icc 1 D, g ≤ h → W h ≤ W g)
    (hq : ∀ A : Finset ℕ, (∀ h ∈ A, 3 ≤ h) → ∑ h ∈ A, q h ≤ p)
    (hmg : m ≤ p) :
    (∑ h ∈ Icc 1 D, W h) ≤ D * Δ + ∑ h ∈ Icc 1 D, post h := by
  let I := Icc 1 D
  -- Only prefix rows wider than the full extraction contribute a positive loss.
  let A := I.filter fun h => c ≤ h ∧ h < g ∧ Δ < W h
  let B := if W g ≤ 2 * m then {g} else ({g, D} : Finset ℕ)
  let bonus := Δ - W g
  have hg' := mem_Icc.mp hg
  have hgc : W g ≤ Δ := by rcases hsmall with hh | ⟨_, hh⟩ <;> omega
  have hrows (h) (hh : h ∈ I) :
      W h + (if h ∈ B then bonus else 0) ≤ Δ + post h + (if h ∈ A then W h - Δ else 0) := by
    by_cases hB : h ∈ B
    · have hge : g ≤ h := by
        by_cases hs : W g ≤ 2 * m
        · have heq : h = g := by simpa [B, hs] using hB
          omega
        · have hgd : h = g ∨ h = D := by simpa [B, hs] using hB
          omega
      have := hhi h hh hge
      simp only [if_pos hB, bonus]
      omega
    · rw [if_neg hB, Nat.add_zero]
      by_cases hA : h ∈ A
      · rw [if_pos hA]; omega
      · rw [if_neg hA, Nat.add_zero]
        by_cases hc' : h < c
        · exact hlow h hh hc'
        by_cases hg'' : g ≤ h
        · have := hhi h hh hg''; omega
        have : ¬ Δ < W h := fun hgt => hA (mem_filter.mpr ⟨hh, by omega, by omega, hgt⟩)
        omega
  have hA3 (h) (hh : h ∈ A) := (mem_filter.mp hh).2.1
  have hsum := hq A (fun h hh => hc.trans (hA3 h hh))
  have hcharge : (∑ h ∈ A, (W h - Δ)) ≤ B.card * bonus := by
    by_cases ha : A.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
    -- Every positive loss consumes at least m additional blue stars at its height.
    have per (h) (hh : h ∈ A) : (W h - Δ) + m ≤ q h := by
      obtain ⟨hi, h₁, h₂, h₃⟩ := mem_filter.mp hh
      have := hpre _ hi h₁ h₂
      omega
    have ht := sum_le_sum per
    rw [sum_add_distrib, sum_const, smul_eq_mul] at ht
    have hcard := Finset.card_pos.mpr ha
    have hcm := Nat.mul_le_mul_right m (show 1 ≤ A.card by omega)
    by_cases hs : W g ≤ 2 * m
    · simp [B, hs, bonus]; omega
    · obtain ⟨hlt, hp⟩ := hsmall.resolve_left hs
      simp [B, hs, hlt.ne, bonus]; omega
  have hBI : B ⊆ I := by
    intro j hj
    by_cases hs : W g ≤ 2 * m
    · have : j = g := by simpa [B, hs] using hj
      simpa [this, I] using hg
    · have hgd : j = g ∨ j = D := by simpa [B, hs] using hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hAI : A ⊆ I := filter_subset ..
  have total := sum_le_sum hrows
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at total
  have eqA : I.filter (· ∈ A) = A := by
    ext h
    exact mem_filter.trans ⟨And.right, fun hh => ⟨hAI hh, hh⟩⟩
  have eqB : I.filter (· ∈ B) = B := by
    ext h
    exact mem_filter.trans ⟨And.right, fun hh => ⟨hBI hh, hh⟩⟩
  rw [eqA, eqB] at total
  change (∑ h ∈ I, W h) ≤ D * Δ + ∑ h ∈ I, post h
  have cardI : I.card = D := by simp [I, Nat.card_Icc]
  rw [cardI] at total
  omega

end Erdos561
