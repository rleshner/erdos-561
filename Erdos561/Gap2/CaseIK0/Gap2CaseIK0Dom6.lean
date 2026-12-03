module

public import Erdos561.Gap3.Core.Gap3CaseITools
public import Erdos561.Gap2.Core.Gap2LPDual
public import Erdos561.Gap2.Core.Gap2Tools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Every `OddDegDComp G D K` with `5 ≤ D` and `3 * bdryDef G D K ≤ D - 1` has `domNumOn G K ≤ K.card / 2`. -/
theorem domNumOn_oddDegDComp_le_half {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {K : Finset (Fin N)} (_hK : OddDegDComp G D K) (hb : 3 * bdryDef G D K ≤ D - 1) :
    domNumOn G K ≤ K.card / 2 := by
  apply domNumOn_le_div_two G K
  intro v hv
  have hdef : D - degIn G K v ≤ bdryDef G D K :=
    Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
  have hpos : 0 < (nbrIn G K v).card := by rw [← degIn_eq_card_nbrIn]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩

/-- **Ore + `p = 1/4` Domination Bound for `D = 6`**:
For `OddDegDComp G 6 K` with `bdryDef G 6 K ≤ 1`:
`1000 * domNumOn G K ≤ 736 * (K.card / 2) + 368 + 45 * bdryDef G 6 K`. -/
theorem domNumOn_oddDegDComp_D6 {N : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G 6 K) (hb : bdryDef G 6 K ≤ 1) :
    1000 * domNumOn G K ≤ 736 * (K.card / 2) + 368 + 45 * bdryDef G 6 K := by
  set w := K.card / 2
  set b := bdryDef G 6 K
  have hcard : K.card = 2 * w + 1 := by have := oddDegDComp_card_eq hK; omega
  have hKge : 7 ≤ K.card := hK.hge
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ 6 := fun v hv => by
    have h1 : degIn G K v ≤ G.degree v := by
      rw [degIn_eq_card_nbrIn, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun u hu => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hu).2)
    have := hK.hdeg_G v hv; omega
  have hdeg_ge5 : ∀ v ∈ K, 5 ≤ degIn G K v := fun v hv => by
    have hdef : 6 - degIn G K v ≤ b :=
      Finset.single_le_sum (f := fun x => 6 - degIn G K x) (fun _ _ => Nat.zero_le _) hv
    omega
  have hnbr_ex : ∀ v : {v // v ∈ K}, ∃ u ∈ K, G.Adj v.1 u := fun v => by
    have hpos : 0 < (nbrIn G K v.1).card := by
      rw [← degIn_eq_card_nbrIn]; have := hdeg_ge5 v.1 v.2; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  choose nb hnbK hnbAdj using hnbr_ex
  let Ncl : Fin N → Finset (Fin N) := fun v => insert v (nbrIn G K v)
  have hNcl_sub : ∀ v ∈ K, Ncl v ⊆ K := fun v hv => Finset.insert_subset hv (nbrIn_subset G K v)
  have hNcl_card : ∀ v ∈ K, (Ncl v).card = degIn G K v + 1 := fun v _ => by
    rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K v)]; rfl
  let Pair : Fin N → Finset (Fin N) := fun v =>
    if hv : v ∈ K then Ncl v ∪ Ncl (nb ⟨v, hv⟩) else ∅
  have hPair_sub : ∀ v ∈ K, Pair v ⊆ K := fun v hv => by
    dsimp only [Pair]; rw [dif_pos hv]
    exact Finset.union_subset (hNcl_sub v hv) (hNcl_sub _ (hnbK ⟨v, hv⟩))
  have hPair_card : ∀ v ∈ K, (Pair v).card ≤ 12 := fun v hv => by
    dsimp only [Pair]; rw [dif_pos hv]
    have h1 := Finset.card_union_add_card_inter (Ncl v) (Ncl (nb ⟨v, hv⟩))
    have hne : v ≠ nb ⟨v, hv⟩ := G.ne_of_adj (hnbAdj ⟨v, hv⟩)
    have hsub2 : ({v, nb ⟨v, hv⟩} : Finset (Fin N)) ⊆ Ncl v ∩ Ncl (nb ⟨v, hv⟩) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hx2
      · rw [hxv]
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv, (hnbAdj ⟨v, hv⟩).symm⟩)⟩
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hnbK ⟨v, hv⟩, hnbAdj ⟨v, hv⟩⟩), Finset.mem_insert_self ..⟩
    have hc2 : 2 ≤ (Ncl v ∩ Ncl (nb ⟨v, hv⟩)).card := by
      have := Finset.card_le_card hsub2; rwa [Finset.card_pair hne] at this
    have hcA := hNcl_card v hv; have hdv := hdeg_le v hv
    have hcB := hNcl_card (nb ⟨v, hv⟩) (hnbK ⟨v, hv⟩); have hdu := hdeg_le _ (hnbK ⟨v, hv⟩)
    omega
  -- Pointwise Ore inequality for every `A ⊆ K`!
  have hpoint : ∀ A ∈ K.powerset,
      2 * domNumOn G K + (K.filter (fun v => Disjoint A (Pair v))).card ≤
        2 * A.card + 2 * (K.filter (fun v => Disjoint A (Ncl v))).card := by
    intro A hA
    have hAK : A ⊆ K := Finset.mem_powerset.mp hA
    set U := K.filter (fun v => Disjoint A (Ncl v))
    set Iso := U.filter (fun v => ∀ u ∈ U, ¬ G.Adj v u)
    set NonIso := U \ Iso
    have hNonIso_noIso : ∀ v ∈ NonIso, ∃ u ∈ NonIso, G.Adj v u := by
      intro v hv
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
      have hvNot : ¬ ∀ u ∈ U, ¬ G.Adj v u := fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvU, h⟩)
      push Not at hvNot
      obtain ⟨u, huU, hvu⟩ := hvNot
      exact ⟨u, Finset.mem_sdiff.mpr ⟨huU, fun h => (Finset.mem_filter.mp h).2 v hvU hvu.symm⟩, hvu⟩
    have hore : 2 * domNumOn G NonIso ≤ NonIso.card := ore_domination_le_half G NonIso hNonIso_noIso
    obtain ⟨Q, hQ, hQc⟩ := exists_min_domSet G NonIso
    have hdom : IsDomSet G K (A ∪ (Iso ∪ Q)) := by
      refine ⟨Finset.union_subset hAK (Finset.union_subset
        (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.Subset.trans hQ.1 (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)))),
        fun v hvK => ?_⟩
      by_cases hdisj : Disjoint A (Ncl v)
      · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvK, hdisj⟩
        by_cases hvI : v ∈ Iso
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _ hvI))
        · rcases hQ.2 v (Finset.mem_sdiff.mpr ⟨hvU, hvI⟩) with hvQ | ⟨u, huQ, huv⟩
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_right _ hvQ))
          · exact Or.inr ⟨u, Finset.mem_union_right _ (Finset.mem_union_right _ huQ), huv⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨u, huA, huN⟩
        rcases Finset.mem_insert.mp huN with rfl | huNbr
        · exact Or.inl (Finset.mem_union_left _ huA)
        · exact Or.inr ⟨u, Finset.mem_union_left _ huA, (Finset.mem_filter.mp huNbr).2.symm⟩
    have hdom_le : domNumOn G K ≤ A.card + Iso.card + domNumOn G NonIso := by
      have h1 := domNumOn_le_of_isDomSet G hdom
      have h2 := Finset.card_union_le A (Iso ∪ Q)
      have h3 := Finset.card_union_le Iso Q
      omega
    have hU_eq : NonIso.card + Iso.card = U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hPair_sub_NonIso : K.filter (fun v => Disjoint A (Pair v)) ⊆ NonIso := by
      intro v hv
      have hvK : v ∈ K := (Finset.mem_filter.mp hv).1
      have hdp : Disjoint A (Ncl v ∪ Ncl (nb ⟨v, hvK⟩)) := by
        have h := (Finset.mem_filter.mp hv).2; dsimp only [Pair] at h; rwa [dif_pos hvK] at h
      have hdv : Disjoint A (Ncl v) := (Finset.disjoint_union_right.mp hdp).1
      have hdu : Disjoint A (Ncl (nb ⟨v, hvK⟩)) := (Finset.disjoint_union_right.mp hdp).2
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvK, hdv⟩
      have huU : nb ⟨v, hvK⟩ ∈ U := Finset.mem_filter.mpr ⟨hnbK ⟨v, hvK⟩, hdu⟩
      exact Finset.mem_sdiff.mpr ⟨hvU, fun hI => (Finset.mem_filter.mp hI).2 _ huU (hnbAdj ⟨v, hvK⟩)⟩
    have hc_pair : (K.filter (fun v => Disjoint A (Pair v))).card ≤ NonIso.card :=
      Finset.card_le_card hPair_sub_NonIso
    omega
  -- Weight `W A = 1^|A| * 3^(|K| - |A|)` summed over `A ∈ K.powerset`!
  let W : Finset (Fin N) → ℕ := fun A => 1 ^ A.card * 3 ^ (K.card - A.card)
  have hsum : (∑ A ∈ K.powerset, 2 * domNumOn G K * W A) +
      (∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Pair v))).card * W A) ≤
      (∑ A ∈ K.powerset, 2 * A.card * W A) +
      (∑ A ∈ K.powerset, 2 * (K.filter (fun v => Disjoint A (Ncl v))).card * W A) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun A hA => by
      have hp := hpoint A hA
      have := Nat.mul_le_mul_right (W A) hp
      linarith)
  have hL1 : ∑ A ∈ K.powerset, 2 * domNumOn G K * W A = 2 * domNumOn G K * 4 ^ K.card := by
    rw [← Finset.mul_sum]; have := sum_powerset_weight K 1 3; simpa [W] using congrArg (2 * domNumOn G K * ·) this
  have hR1 : ∑ A ∈ K.powerset, 2 * A.card * W A = 2 * K.card * 4 ^ (K.card - 1) := by
    have h1 : ∑ A ∈ K.powerset, A.card * W A = K.card * 4 ^ (K.card - 1) := by
      have ha : ∑ A ∈ K.powerset, A.card * W A = ∑ A ∈ K.powerset, ∑ v ∈ K, if v ∈ A then W A else 0 :=
        Finset.sum_congr rfl (fun A hA => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          have hflt : K.filter (fun v => v ∈ A) = A := by
            ext v; simp only [Finset.mem_filter]
            exact ⟨And.right, fun hv => ⟨Finset.mem_powerset.mp hA hv, hv⟩⟩
          rw [hflt])
      rw [ha, Finset.sum_comm]
      calc ∑ v ∈ K, ∑ A ∈ K.powerset, (if v ∈ A then W A else 0)
          = ∑ v ∈ K, ∑ A ∈ K.powerset.filter (fun A => v ∈ A), W A :=
            Finset.sum_congr rfl (fun v _ => (Finset.sum_filter _ _).symm)
        _ = ∑ _v ∈ K, 4 ^ (K.card - 1) :=
            Finset.sum_congr rfl (fun v hv => by simpa [W] using sum_powerset_weight_mem hv 1 3)
        _ = K.card * 4 ^ (K.card - 1) := by simp
    have h2 : ∑ A ∈ K.powerset, 2 * A.card * W A = 2 * ∑ A ∈ K.powerset, A.card * W A := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h2, h1]; ring
  have hFsum : ∀ (F : Fin N → Finset (Fin N)), (∀ v ∈ K, F v ⊆ K) →
      ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (F v))).card * W A =
        ∑ v ∈ K, 3 ^ (F v).card * 4 ^ (K.card - (F v).card) := fun F hF => by
    have h1 : ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (F v))).card * W A =
        ∑ A ∈ K.powerset, ∑ v ∈ K, if Disjoint A (F v) then W A else 0 :=
      Finset.sum_congr rfl (fun A _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul])
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [← Finset.sum_filter]; simpa [W] using sum_powerset_weight_disjoint (hF v hv) 1 3
  have hL2 := hFsum Pair hPair_sub
  have hR2 : ∑ A ∈ K.powerset, 2 * (K.filter (fun v => Disjoint A (Ncl v))).card * W A =
      2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)) := by
    calc ∑ A ∈ K.powerset, 2 * (K.filter (fun v => Disjoint A (Ncl v))).card * W A
        = 2 * ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 2 * ∑ v ∈ K, 3 ^ (Ncl v).card * 4 ^ (K.card - (Ncl v).card) := by rw [hFsum Ncl hNcl_sub]
      _ = 2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)) := by
          congr 1; exact Finset.sum_congr rfl (fun v hv => by rw [hNcl_card v hv])
  rw [hL1, hL2, hR1, hR2] at hsum
  -- Multiply by `4^12` and cancel `4^K.card`!
  have hmul : 2 * domNumOn G K * 4 ^ 12 + K.card * 3 ^ 12 ≤
      2 * K.card * 4 ^ 11 + 2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) := by
    have h4pos : 0 < 4 ^ K.card := pow_pos (by norm_num) K.card
    refine Nat.le_of_mul_le_mul_left ?_ h4pos
    have h1 := Nat.mul_le_mul_left (4 ^ 12) hsum
    have hL2_ge : 4 ^ K.card * (K.card * 3 ^ 12) ≤
        4 ^ 12 * ∑ v ∈ K, 3 ^ (Pair v).card * 4 ^ (K.card - (Pair v).card) := by
      rw [Finset.mul_sum]
      calc 4 ^ K.card * (K.card * 3 ^ 12)
          = ∑ _v ∈ K, 4 ^ K.card * 3 ^ 12 := by simp [Nat.mul_left_comm]
        _ ≤ ∑ v ∈ K, 4 ^ 12 * (3 ^ (Pair v).card * 4 ^ (K.card - (Pair v).card)) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hp12 : (Pair v).card ≤ 12 := hPair_card v hv
            have hpK : (Pair v).card ≤ K.card := Finset.card_le_card (hPair_sub v hv)
            have h34 : 3 ^ (12 - (Pair v).card) ≤ 4 ^ (12 - (Pair v).card) := Nat.pow_le_pow_left (by omega) _
            have hpow3 : 3 ^ 12 = 3 ^ (Pair v).card * 3 ^ (12 - (Pair v).card) := by
              rw [← pow_add]; congr 1; omega
            have hpow4 : 4 ^ 12 * 4 ^ (K.card - (Pair v).card) = 4 ^ K.card * 4 ^ (12 - (Pair v).card) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc 4 ^ K.card * 3 ^ 12
                = 4 ^ K.card * 3 ^ (Pair v).card * 3 ^ (12 - (Pair v).card) := by rw [hpow3]; ring
              _ ≤ 4 ^ K.card * 3 ^ (Pair v).card * 4 ^ (12 - (Pair v).card) :=
                  Nat.mul_le_mul_left _ h34
              _ = 3 ^ (Pair v).card * (4 ^ K.card * 4 ^ (12 - (Pair v).card)) := by ring
              _ = 3 ^ (Pair v).card * (4 ^ 12 * 4 ^ (K.card - (Pair v).card)) := by rw [hpow4]
              _ = 4 ^ 12 * (3 ^ (Pair v).card * 4 ^ (K.card - (Pair v).card)) := by ring
    have hR1_eq : 4 ^ 12 * (2 * K.card * 4 ^ (K.card - 1)) = 4 ^ K.card * (2 * K.card * 4 ^ 11) := by
      have hp : 4 ^ 12 * 4 ^ (K.card - 1) = 4 ^ K.card * 4 ^ 11 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc 4 ^ 12 * (2 * K.card * 4 ^ (K.card - 1))
          = 2 * K.card * (4 ^ 12 * 4 ^ (K.card - 1)) := by ring
        _ = 2 * K.card * (4 ^ K.card * 4 ^ 11) := by rw [hp]
        _ = 4 ^ K.card * (2 * K.card * 4 ^ 11) := by ring
    have hR2_eq : 4 ^ 12 * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) =
        4 ^ K.card * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by
      have hterm : ∑ v ∈ K, 4 ^ 12 * (3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) =
          ∑ v ∈ K, 4 ^ K.card * (3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have hdv := hdeg_le v hv
        have hpow : 4 ^ 12 * 4 ^ (K.card - (degIn G K v + 1)) = 4 ^ K.card * 4 ^ (11 - degIn G K v) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc 4 ^ 12 * (3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)))
            = 3 ^ (degIn G K v + 1) * (4 ^ 12 * 4 ^ (K.card - (degIn G K v + 1))) := by ring
          _ = 3 ^ (degIn G K v + 1) * (4 ^ K.card * 4 ^ (11 - degIn G K v)) := by rw [hpow]
          _ = 4 ^ K.card * (3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by ring
      calc 4 ^ 12 * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)))
          = 2 * (4 ^ 12 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) := by ring
        _ = 2 * ∑ v ∈ K, 4 ^ 12 * (3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) := by rw [Finset.mul_sum]
        _ = 2 * ∑ v ∈ K, 4 ^ K.card * (3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by rw [hterm]
        _ = 2 * (4 ^ K.card * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by rw [← Finset.mul_sum]
        _ = 4 ^ K.card * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by ring
    have hL1_eq : 4 ^ 12 * (2 * domNumOn G K * 4 ^ K.card) = 4 ^ K.card * (2 * domNumOn G K * 4 ^ 12) := by ring
    rw [Nat.mul_add, Nat.mul_add, hL1_eq, hR1_eq, hR2_eq] at h1
    rw [Nat.mul_add, Nat.mul_add]; linarith
  -- Split `∑ v ∈ K, 3^(degIn v + 1) * 4^(11 - degIn v)` into `degIn = 6` and `degIn = 5` (`≤ b` vertices)!
  set K_bdry := K.filter (fun v => degIn G K v < 6)
  have hKb_le : K_bdry.card ≤ b := by
    calc K_bdry.card = ∑ _v ∈ K_bdry, 1 := by simp
      _ ≤ ∑ v ∈ K_bdry, (6 - degIn G K v) := Finset.sum_le_sum (fun v hv => by
          have := (Finset.mem_filter.mp hv).2; omega)
      _ ≤ ∑ v ∈ K, (6 - degIn G K v) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = b := rfl
  have hsum_deg : ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) ≤
      K.card * (3 ^ 7 * 4 ^ 5) + b * (3 ^ 6 * 4 ^ 6 - 3 ^ 7 * 4 ^ 5) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not K (fun v => degIn G K v < 6)
      (fun v => 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v))).symm
    have h1 : ∑ v ∈ K_bdry, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) = K_bdry.card * (3 ^ 6 * 4 ^ 6) := by
      calc ∑ v ∈ K_bdry, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)
          = ∑ _v ∈ K_bdry, (3 ^ 6 * 4 ^ 6) := Finset.sum_congr rfl (fun v hv => by
              have hlt := (Finset.mem_filter.mp hv).2
              have hge := hdeg_ge5 v (Finset.mem_filter.mp hv).1
              have hEq : degIn G K v = 5 := by omega
              rw [hEq])
        _ = K_bdry.card * (3 ^ 6 * 4 ^ 6) := by simp
    have h2 : ∑ v ∈ K.filter (fun v => ¬ degIn G K v < 6), 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) =
        (K.filter (fun v => ¬ degIn G K v < 6)).card * (3 ^ 7 * 4 ^ 5) := by
      calc ∑ v ∈ K.filter (fun v => ¬ degIn G K v < 6), 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)
          = ∑ _v ∈ K.filter (fun v => ¬ degIn G K v < 6), (3 ^ 7 * 4 ^ 5) := Finset.sum_congr rfl (fun v hv => by
              have hge := (Finset.mem_filter.mp hv).2
              have hle := hdeg_le v (Finset.mem_filter.mp hv).1
              have hEq : degIn G K v = 6 := by omega
              rw [hEq])
        _ = _ := by simp
    have hcard_split : K_bdry.card + (K.filter (fun v => ¬ degIn G K v < 6)).card = K.card := by
      have h := Finset.sum_filter_add_sum_filter_not K (fun v => degIn G K v < 6) (fun _ => (1 : ℕ))
      simpa [K_bdry] using h
    rw [hsplit, h1, h2]
    have hA : (3 : ℕ) ^ 7 * 4 ^ 5 = 2239488 := by norm_num
    have hB : (3 : ℕ) ^ 6 * 4 ^ 6 = 2985984 := by norm_num
    rw [hA, hB]; nlinarith
  have h4_12 : (4 : ℕ) ^ 12 = 16777216 := by norm_num
  have h4_11 : (4 : ℕ) ^ 11 = 4194304 := by norm_num
  have h3_12 : (3 : ℕ) ^ 12 = 531441 := by norm_num
  have hA : (3 : ℕ) ^ 7 * 4 ^ 5 = 2239488 := by norm_num
  have hB : (3 : ℕ) ^ 6 * 4 ^ 6 = 2985984 := by norm_num
  rw [h4_12, h4_11, h3_12] at hmul
  rw [hA, hB] at hsum_deg
  omega

/-- **Universal Domination Upper Bound on `ax.length` (`5 ≤ D`)**:
Whenever `G → (ax, bx)` and `1 ≤ countGe bx D`, coloring `Ks₁ ∪ X ∪ dom(Ks₂) ∪ dom(K*)` Red
eliminates every `D`-star in Blue, hence `ax.length ≤ W₁ + W₂ + X.card + domNumOn G K*`! -/
theorem arrows_dom_ax_upper {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    (hbxD : 1 ≤ countGe bx D)
    {Ks : List (Finset (Fin N))} (_hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    ax.length ≤ W₁ + W₂ + X.card + domNumOn G K_star := by
  intro W₁ W₂
  set Ks_dom := Ks.toFinset \ Ks₁
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hex_dom : ∀ K : {K // K ∈ Ks_dom}, ∃ Q, IsDomSet G K.1 Q ∧ Q.card = domNumOn G K.1 :=
    fun K => exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hex_dom
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧
        ((∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨
         (u ∈ X ∨ v ∈ X) ∨
         (∃ K : {K // K ∈ Ks_dom}, u ∈ K.1 ∧ v ∈ K.1 ∧ (u ∈ fQ K ∨ v ∈ fQ K)))
      symm := ⟨fun _ _ h => ⟨h.1.symm, by
        rcases h.2 with ⟨K, hK1, hu, hv⟩ | (hu | hv) | ⟨K, hu, hv, huq | hvq⟩
        · exact Or.inl ⟨K, hK1, hv, hu⟩
        · exact Or.inr (Or.inl (Or.inr hu))
        · exact Or.inr (Or.inl (Or.inl hv))
        · exact Or.inr (Or.inr ⟨K, hv, hu, Or.inr huq⟩)
        · exact Or.inr (Or.inr ⟨K, hv, hu, Or.inl hvq⟩)⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let B : SimpleGraph (Fin N) := G \ R
  rcases hArr R (fun _ _ h => h.1) with hc | hc
  · obtain ⟨c⟩ := hc
    -- Red copy `c` of `starForestL ax`: every star uses a vertex of `X`, a vertex of `fQ K`, or an edge of `Ks₁`!
    set I_X := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ X)
    set I_dom := Finset.univ.filter (fun i : Fin ax.length =>
      ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ Ks_dom.attach.biUnion fQ)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIdom_le : I_dom.card ≤ ∑ K ∈ Ks_dom, domNumOn G K := by
      calc I_dom.card ≤ (Ks_dom.attach.biUnion fQ).card := stars_touching_le_card c _
        _ ≤ ∑ K ∈ Ks_dom.attach, (fQ K).card := Finset.card_biUnion_le
        _ = ∑ K ∈ Ks_dom.attach, domNumOn G K.1 := Finset.sum_congr rfl (fun K _ => hfQ_card K)
        _ = ∑ K ∈ Ks_dom, domNumOn G K := Finset.sum_attach Ks_dom (fun K => domNumOn G K)
    set I_rem := (Finset.univ \ I_X) \ I_dom
    have hrem_in : ∀ i ∈ I_rem, ∃ K ∈ Ks₁, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K := by
      intro i hi
      have hpos : 1 ≤ ax[i] := isValidSeq_pos hax i
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) i ⟨0, by omega⟩)
      rcases hRadj.2 with ⟨K, hK1, hu, hv⟩ | (hu | hv) | ⟨K, _, _, huq | hvq⟩
      · exact ⟨K, hK1, hu, hv⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hu⟩) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hv⟩) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0,
          Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach .., huq⟩⟩) (Finset.mem_sdiff.mp hi).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩,
          Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach .., hvq⟩⟩) (Finset.mem_sdiff.mp hi).2
    have hrem_le : I_rem.card ≤ W₁ := by
      have hsub_u : I_rem ⊆ Ks₁.biUnion (fun K =>
          I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)) := by
        intro i hi; obtain ⟨K, hK1, hu, hv⟩ := hrem_in i hi
        exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
      refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
      set S_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)
      set img0 := S_K.image (fun i => c ⟨i, 0⟩)
      set img1 := S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩)
      have hinj0 : Function.Injective (fun i : Fin ax.length => c ⟨i, 0⟩) :=
        fun _ _ h => congrArg Sigma.fst (c.injective h)
      have hinj1 : Function.Injective (fun i : Fin ax.length => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) :=
        fun _ _ h => congrArg Sigma.fst (c.injective h)
      have hdisj01 : Disjoint img0 img1 := Finset.disjoint_left.mpr (fun v h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
        have hsig := c.injective hEq
        have hi : i1 = i0 := congrArg Sigma.fst hsig
        subst hi; have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
      have hsubK : img0 ∪ img1 ⊆ K := Finset.union_subset
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.1)
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2)
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
          Finset.card_image_of_injective _ hinj1] at hc
      omega
    have hax_le : ax.length ≤ W₁ + X.card + ∑ K ∈ Ks_dom, domNumOn G K := by
      have h1 : (Finset.univ : Finset (Fin ax.length)).card ≤ I_rem.card + I_X.card + I_dom.card := by
        have hs1 := Finset.card_sdiff_add_card_inter (Finset.univ \ I_X) I_dom
        have hs2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin ax.length)) I_X
        have hi1 : ((Finset.univ \ I_X) ∩ I_dom).card ≤ I_dom.card := Finset.card_le_card Finset.inter_subset_right
        have hi2 : ((Finset.univ : Finset (Fin ax.length)) ∩ I_X).card ≤ I_X.card := Finset.card_le_card Finset.inter_subset_right
        dsimp only [I_rem]; omega
      rw [Finset.card_univ, Fintype.card_fin] at h1; omega
    have hKs_dom_eq : Ks_dom = insert K_star ((Ks.toFinset.erase K_star) \ Ks₁) := by
      ext K; simp only [Ks_dom, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hKf, hnot⟩
        by_cases hEq : K = K_star; exact Or.inl hEq; exact Or.inr ⟨⟨hEq, hKf⟩, hnot⟩
      · rintro (hEq | ⟨⟨_, hKf⟩, hnot⟩)
        · rw [hEq]; exact ⟨List.mem_toFinset.mpr hK, fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ h)⟩
        · exact ⟨hKf, hnot⟩
    have hK_not2 : K_star ∉ (Ks.toFinset.erase K_star) \ Ks₁ := fun h =>
      (Finset.notMem_erase K_star Ks.toFinset) (Finset.mem_sdiff.mp h).1
    rw [hKs_dom_eq, Finset.sum_insert hK_not2] at hax_le
    have hsum2 : ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, domNumOn G K ≤ W₂ :=
      Finset.sum_le_sum (fun K hK2 => by
        have hKl : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
        exact domNumOn_oddDegDComp_le_half hD (hcomp K hKl) (hbdry_le K hKl))
    omega
  · obtain ⟨c⟩ := hc
    -- Blue copy `c` of `starForestL bx` is IMPOSSIBLE because every vertex in `B` has `B.degree v ≤ D - 1`!
    exfalso
    have hbx_pos : 0 < bx.length := isValidSeq_length_pos hbx
    have hbx0 : D ≤ bx[0]'hbx_pos := (getElem_ge_iff_lt_countGe hbx.2.2 hbx_pos D).mpr (by omega)
    set i0 : Fin bx.length := ⟨0, hbx_pos⟩
    have hdegB : D ≤ B.degree (c ⟨i0, 0⟩) := by
      rw [← B.card_neighborFinset_eq_degree]
      have hsub : (Finset.univ : Finset (Fin bx[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆
          B.neighborFinset (c ⟨i0, 0⟩) := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 l))
      have hinj : Function.Injective (fun l : Fin bx[i0] => c ⟨i0, l.succ⟩) := fun _ _ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; exact le_trans hbx0 hc
    have hnotX : ∀ l : Fin (bx[i0] + 1), c ⟨i0, l⟩ ∉ X := fun l hl => by
      by_cases hl0 : l = 0
      · subst hl0
        have hBadj : B.Adj (c ⟨i0, 0⟩) (c ⟨i0, ⟨1, by change 1 < bx[0] + 1; omega⟩⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 ⟨0, by change 0 < bx[0]; omega⟩)
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inl hl))⟩
      · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin bx[i0]).succ := Fin.ext (by simp; omega)
        have hBadj : B.Adj (c ⟨i0, 0⟩) (c ⟨i0, l⟩) := by
          rw [hl']; exact c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 ⟨l.val - 1, by have := l.isLt; omega⟩)
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inr hl))⟩
    have hnotK : ∀ K ∈ Ks, c ⟨i0, 0⟩ ∉ K := fun K hKm hc0 => by
      have hKb := hbdry_le K hKm
      have hdv : 1 ≤ degIn G K (c ⟨i0, 0⟩) := by
        have hdef : D - degIn G K (c ⟨i0, 0⟩) ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hc0
        omega
      have hexR : ∃ u : Fin N, R.Adj (c ⟨i0, 0⟩) u := by
        by_cases hK1 : K ∈ Ks₁
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K (c ⟨i0, 0⟩)).card)
          exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inl ⟨K, hK1, hc0, (Finset.mem_filter.mp hu).1⟩⟩
        · have hKd : K ∈ Ks_dom := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hK1⟩
          rcases (hfQ_dom ⟨K, hKd⟩).2 _ hc0 with hvQ | ⟨u, huQ, huv⟩
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K (c ⟨i0, 0⟩)).card)
            exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inr (Or.inr ⟨⟨K, hKd⟩, hc0, (Finset.mem_filter.mp hu).1, Or.inl hvQ⟩)⟩
          · exact ⟨u, huv.symm, Or.inr (Or.inr ⟨⟨K, hKd⟩, hc0, (hfQ_dom ⟨K, hKd⟩).1 huQ, Or.inr huQ⟩)⟩
      obtain ⟨u, huR⟩ := hexR
      have hGdeg : G.degree (c ⟨i0, 0⟩) = D := (hcomp K hKm).hdeg_G _ hc0
      have hsub : B.neighborFinset (c ⟨i0, 0⟩) ⊆ (G.neighborFinset (c ⟨i0, 0⟩)).erase u := fun w hw => by
        have hBadj := (mem_neighborFinset ..).mp hw
        exact Finset.mem_erase.mpr ⟨fun hEq => hBadj.2 (hEq ▸ huR), (mem_neighborFinset ..).mpr hBadj.1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr huR.1),
          B.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      omega
    -- Otherwise `c ⟨i0, 0⟩ ∉ ⋃ Ks` and star `i0` avoids `X`, contradicting `hH_deg`!
    set H := deleteVertsEdges (delIntEdgesList G Ks) X
    have hsubH : (Finset.univ : Finset (Fin bx[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆ H.neighborFinset (c ⟨i0, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hBadj : B.Adj (c ⟨i0, 0⟩) (c ⟨i0, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 l)
      exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hKm ⟨hc0, _⟩ => hnotK K hKm hc0⟩,
             hnotX 0, hnotX l.succ⟩
    have hinj : Function.Injective (fun l : Fin bx[i0] => c ⟨i0, l.succ⟩) := fun _ _ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsubH
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H.card_neighborFinset_eq_degree] at hc
    have hH := hH_deg (c ⟨i0, 0⟩)
    have hbx_eq : bx[i0] = bx[0] := rfl
    omega

/-- Small helper: `7 * JK.card ≤ U.card + bdryDef G 6 K` when every `i ∈ JK` has `6 ≤ bx[i]`,
center in `U ⊆ K`, and every leaf in `K` lies in `U`. -/
private lemma star6_count_on_subset {N : ℕ} {G B : SimpleGraph (Fin N)} (hBG : B ≤ G)
    {bx : List ℕ} (c : (starForestL bx).Copy B)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K U : Finset (Fin N)} (hKl : K ∈ Ks) (hUK : U ⊆ K)
    (hbdry_deg : ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G 6 K)
    (JK : Finset (Fin bx.length))
    (hJK_deg : ∀ i ∈ JK, 6 ≤ bx[i])
    (hJK_ctr : ∀ i ∈ JK, c ⟨i, 0⟩ ∈ U)
    (hJK_leaf : ∀ i ∈ JK, ∀ l : Fin bx[i], c ⟨i, l.succ⟩ ∈ K → c ⟨i, l.succ⟩ ∈ U) :
    7 * JK.card ≤ U.card + bdryDef G 6 K := by
  let V_in : Fin bx.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin (bx[i] + 1))).image (fun l => c ⟨i, l⟩)).filter (· ∈ U)
  let E_out : Fin bx.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩)).filter (· ∉ K)
  have hdisj_V : Set.PairwiseDisjoint (↑JK : Set (Fin bx.length)) V_in := fun i₁ _ i₂ _ hne =>
    Finset.disjoint_left.mpr (fun _ h1 h2 => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l1, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l2, _, hEq⟩
      exact hne (congrArg Sigma.fst (c.injective hEq)).symm)
  have hper : ∀ i ∈ JK, 7 ≤ (V_in i).card + (E_out i).card := fun i hi => by
    have hbi := hJK_deg i hi
    have hall : (Finset.univ : Finset (Fin (bx[i] + 1))).image (fun l => c ⟨i, l⟩) ⊆ V_in i ∪ E_out i := fun _ hv => by
      rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
      by_cases hl0 : l = 0
      · subst hl0
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hJK_ctr i hi⟩)
      · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin bx[i]).succ := Fin.ext (by simp; omega)
        by_cases hvK : c ⟨i, l⟩ ∈ K
        · have hvU : c ⟨i, l⟩ ∈ U := by rw [hl'] at hvK ⊢; exact hJK_leaf i hi _ hvK
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hvU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by rw [hl']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), hvK⟩)
    have hinj : Function.Injective (fun l : Fin (bx[i] + 1) => c ⟨i, l⟩) := fun _ _ h =>
      eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hV_sum : ∑ i ∈ JK, (V_in i).card ≤ U.card := by
    rw [← Finset.card_biUnion hdisj_V]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ _ hv => (Finset.mem_filter.mp hv).2))
  have hdisj_mem : ∀ K' ∈ Ks, K' ≠ K → Disjoint K' K := fun K' hK' hne => by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ A ∈ L, ∀ C ∈ L, A ≠ C → Disjoint A C := by
      intro L hL; induction hL with
      | nil => intro _ h; cases h
      | @cons X xs hX _ ih =>
        intro A hA C hC hneAC
        rcases List.mem_cons.mp hA with rfl | hA'
        · rcases List.mem_cons.mp hC with rfl | hC'
          · exact absurd rfl hneAC
          · exact hX C hC'
        · rcases List.mem_cons.mp hC with rfl | hC'
          · exact (hX A hA').symm
          · exact ih A hA' C hC' hneAC
    exact haux Ks hdisj K' hK' K hKl hne
  have hE_sum : ∑ i ∈ JK, (E_out i).card ≤ bdryDef G 6 K := by
    have hper_e : ∀ i ∈ JK, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := fun i hi => by
      rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun v hv => ?_)
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨l, _, rfl⟩
      have hvNotK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hv).2
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
      exact (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBG hBadj, fun K' hK' ⟨h0, h1⟩ => by
        by_cases hEq' : K' = K
        · exact hvNotK (hEq' ▸ h1)
        · exact Finset.disjoint_left.mp (hdisj_mem K' hK' hEq') h0 (hUK (hJK_ctr i hi))⟩)
    have hinj0 : Function.Injective (fun i : Fin bx.length => c ⟨i, 0⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
    calc ∑ i ∈ JK, (E_out i).card
        ≤ ∑ i ∈ JK, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hper_e
      _ = ∑ v ∈ JK.image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (fun _ _ _ _ h => hinj0 h)]
      _ ≤ ∑ v ∈ K, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun _ hv => by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact hUK (hJK_ctr i hi))
      _ ≤ bdryDef G 6 K := hbdry_deg
  have htot := Finset.sum_le_sum hper
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at htot; omega

/-- **Small-`ax` Layer-`6` Bound (`D = 6`, `ax.length ≤ W₁`)**:
At `D = 6`, if `ax.length ≤ W₁`, then `ax.length + countGe bx 6 - 1 ≤ Δ' + gap2Q w bstar 6 - 1`! -/
theorem shiftFam_k0_D_Cb_D6_small_ax {N w : ℕ} {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (_hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 6 K)
    (hbdry6 : ∀ K ∈ Ks, bdryDef G 6 K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G 6 K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 5)
    (hax_le_W1 : ax.length ≤ ∑ K ∈ Ks₁, K.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    ax.length + countGe bx 6 - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G 6 K_star) 6 - 1 := by
  intro W₁ W₂
  have hK_mem : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hW1_W2_sum : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := by
    dsimp only [W₁, W₂]; rw [add_comm, Finset.sum_sdiff hKs₁]
  set cands := Ks₁.powerset.filter (fun A => ∑ K ∈ A, K.card / 2 < ax.length)
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
    simp; exact isValidSeq_length_pos hax⟩⟩
  obtain ⟨Ks₁', hKs₁'_mem, hKs₁'_max⟩ := Finset.exists_max_image cands (fun A => ∑ K ∈ A, K.card / 2) hcne
  have hKs₁'_sub : Ks₁' ⊆ Ks₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hKs₁'_mem).1
  have hW1'_lt : ∑ K ∈ Ks₁', K.card / 2 < ax.length := (Finset.mem_filter.mp hKs₁'_mem).2
  have hrem_ne : (Ks₁ \ Ks₁').Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hEq : Ks₁' = Ks₁ := Finset.Subset.antisymm hKs₁'_sub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [hEq] at hW1'_lt; omega
  obtain ⟨K₀, hK₀_rem⟩ := hrem_ne
  have hK₀_1 : K₀ ∈ Ks₁ := (Finset.mem_sdiff.mp hK₀_rem).1
  have hK₀_not : K₀ ∉ Ks₁' := (Finset.mem_sdiff.mp hK₀_rem).2
  have hK₀_ge : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + K₀.card / 2 := by
    by_contra hlt; push Not at hlt
    have hins : insert K₀ Ks₁' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK₀_1 hKs₁'_sub), by rw [Finset.sum_insert hK₀_not]; omega⟩
    have hmax := hKs₁'_max _ hins
    rw [Finset.sum_insert hK₀_not] at hmax
    have hK₀_pos : 1 ≤ K₀.card / 2 := by
      have := (hcomp K₀ (List.mem_toFinset.mp (hKs₁_sub hK₀_1))).hge; omega
    omega
  have hK₀_ne : K₀ ≠ K_star := Finset.ne_of_mem_erase (hKs₁ hK₀_1)
  have hK₀_f : K₀ ∈ Ks.toFinset := hKs₁_sub hK₀_1
  have hK₀_l : K₀ ∈ Ks := List.mem_toFinset.mp hK₀_f
  have hKs₁'_f : Ks₁' ⊆ Ks.toFinset := Finset.Subset.trans hKs₁'_sub hKs₁_sub
  have hKstar_not1' : K_star ∉ Ks₁' := fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ (hKs₁'_sub h))
  set Rest := ((Ks.toFinset \ Ks₁').erase K₀).erase K_star
  have hRest_sum : (∑ K ∈ Ks₁', K.card / 2) + K₀.card / 2 + ∑ K ∈ Rest, K.card / 2 = W₁ + W₂ := by
    have hEq_set : Ks.toFinset.erase K_star = insert K₀ (Ks₁' ∪ Rest) := by
      ext K; simp only [Rest, Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨hne, hKf⟩
        by_cases hEq0 : K = K₀; exact Or.inl hEq0
        by_cases h1' : K ∈ Ks₁'; exact Or.inr (Or.inl h1')
        exact Or.inr (Or.inr ⟨hne, hEq0, hKf, h1'⟩)
      · rintro (rfl | h1' | ⟨hne, _, hKf, _⟩)
        · exact ⟨hK₀_ne, hK₀_f⟩
        · exact ⟨fun hEq => hKstar_not1' (hEq ▸ h1'), hKs₁'_f h1'⟩
        · exact ⟨hne, hKf⟩
    have hnot0 : K₀ ∉ Ks₁' ∪ Rest := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hK₀_not h1
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
    have hdisj_1R : Disjoint Ks₁' Rest := Finset.disjoint_left.mpr (fun K h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2).2 h1)
    rw [hW1_W2_sum, hEq_set, Finset.sum_insert hnot0, Finset.sum_union hdisj_1R]; omega
  have hq_le_half : ∀ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G 6 K) 6 ≤ K.card / 2 := fun K hKf => by
    have hKl := List.mem_toFinset.mp hKf
    have hb1 := hbdry6 K hKl
    have hge := (hcomp K hKl).hge
    unfold gap2Q; omega
  have hRest_q : ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 ≤ ∑ K ∈ Rest, K.card / 2 :=
    Finset.sum_le_sum (fun K hKR =>
      hq_le_half K (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).2).1)
  set r := ax.length - ∑ K ∈ Ks₁', K.card / 2
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ K₀.card / 2 := by omega
  -- Helper: given a set `R_K0 ⊆ K₀` whose incident edges in `K₀` are colored Red (together with `Ks₁'`),
  -- if Red has no `ax`, then Blue gives `countGe bx 6 ≤ X.card + ...`!
  have hcolor : ∀ (S0 : Finset (Fin N)), S0 ⊆ K₀ →
      (∑ K ∈ Ks₁', K.card / 2) + S0.card < ax.length →
      (IsDomSet G K₀ S0 ∨ True) →
      countGe bx 6 ≤ X.card +
        (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7) +
        gap2Q w (bdryDef G 6 K_star) 6 + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 := by
    intro S0 hS0K hS0_lt _
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => G.Adj u v ∧
          ((∃ K ∈ Ks₁', u ∈ K ∧ v ∈ K) ∨ (u ∈ K₀ ∧ v ∈ K₀ ∧ (u ∈ S0 ∨ v ∈ S0)))
        symm := ⟨fun _ _ h => ⟨h.1.symm, by
          rcases h.2 with ⟨K, hK1, hu, hv⟩ | ⟨hu, hv, huS | hvS⟩
          · exact Or.inl ⟨K, hK1, hv, hu⟩
          · exact Or.inr ⟨hv, hu, Or.inr huS⟩
          · exact Or.inr ⟨hv, hu, Or.inl hvS⟩⟩⟩
        loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
    let B : SimpleGraph (Fin N) := G \ R
    rcases hArr R (fun _ _ h => h.1) with hc | hc
    · obtain ⟨c⟩ := hc
      exfalso
      set I_S := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ S0)
      have hIS_le : I_S.card ≤ S0.card := stars_touching_le_card c S0
      set I_rem := Finset.univ \ I_S
      have hrem_in : ∀ i ∈ I_rem, ∃ K ∈ Ks₁', c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K := by
        intro i hi
        have hpos : 1 ≤ ax[i] := isValidSeq_pos hax i
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) i ⟨0, by omega⟩)
        rcases hRadj.2 with ⟨K, hK1, hu, hv⟩ | ⟨_, _, huS | hvS⟩
        · exact ⟨K, hK1, hu, hv⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, huS⟩) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hvS⟩) (Finset.mem_sdiff.mp hi).2
      have hrem_le : I_rem.card ≤ ∑ K ∈ Ks₁', K.card / 2 := by
        have hsub_u : I_rem ⊆ Ks₁'.biUnion (fun K =>
            I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)) := fun i hi => by
          obtain ⟨K, hK1, hu, hv⟩ := hrem_in i hi
          exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
        refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
        set S_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)
        have hinj0 : Function.Injective (fun i : Fin ax.length => c ⟨i, 0⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
        have hinj1 : Function.Injective (fun i : Fin ax.length => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
        have hdisj01 : Disjoint (S_K.image (fun i => c ⟨i, 0⟩))
            (S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩)) :=
          Finset.disjoint_left.mpr (fun _ h0 h1 => by
            rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
            rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
            have hsig := c.injective hEq; have hi : i1 = i0 := congrArg Sigma.fst hsig
            subst hi; have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
        have hsubK : S_K.image (fun i => c ⟨i, 0⟩) ∪ S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) ⊆ K :=
          Finset.union_subset
            (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.1)
            (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2)
        have hc := Finset.card_le_card hsubK
        rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
            Finset.card_image_of_injective _ hinj1] at hc; omega
      have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin ax.length)) I_S
      have hi : ((Finset.univ : Finset (Fin ax.length)) ∩ I_S).card ≤ I_S.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      dsimp only [I_rem] at hrem_le; omega
    · obtain ⟨c⟩ := hc
      -- Blue copy `c` of `starForestL bx`: count `6`-stars!
      set Big := (Finset.univ : Finset (Fin bx.length)).filter (fun i => 6 ≤ bx[i])
      set I_X := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X)
      have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
      set J := Big \ I_X
      have hdegB_lt : ∀ v : Fin N, (∃ K ∈ Ks₁', v ∈ K) ∨ v ∈ S0 ∨ (IsDomSet G K₀ S0 ∧ v ∈ K₀) → B.degree v ≤ 5 := by
        intro v hv
        have hexR : ∃ K ∈ Ks, v ∈ K ∧ ∃ u, R.Adj v u := by
          rcases hv with ⟨K, hK1', hvK⟩ | hvS | ⟨hdom, hvK0⟩
          · have hKl := List.mem_toFinset.mp (hKs₁'_f hK1')
            have hb1 := hbdry6 K hKl
            have hdv : 1 ≤ degIn G K v := by
              have hdef : 6 - degIn G K v ≤ bdryDef G 6 K :=
                Finset.single_le_sum (f := fun x => 6 - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K v).card)
            exact ⟨K, hKl, hvK, u, (Finset.mem_filter.mp hu).2, Or.inl ⟨K, hK1', hvK, (Finset.mem_filter.mp hu).1⟩⟩
          · have hvK0 := hS0K hvS
            have hb1 := hbdry6 K₀ hK₀_l
            have hdv : 1 ≤ degIn G K₀ v := by
              have hdef : 6 - degIn G K₀ v ≤ bdryDef G 6 K₀ :=
                Finset.single_le_sum (f := fun x => 6 - degIn G K₀ x) (fun _ _ => Nat.zero_le _) hvK0
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K₀ v).card)
            exact ⟨K₀, hK₀_l, hvK0, u, (Finset.mem_filter.mp hu).2, Or.inr ⟨hvK0, (Finset.mem_filter.mp hu).1, Or.inl hvS⟩⟩
          · rcases hdom.2 v hvK0 with hvS | ⟨u, huS, huv⟩
            · have hb1 := hbdry6 K₀ hK₀_l
              have hdv : 1 ≤ degIn G K₀ v := by
                have hdef : 6 - degIn G K₀ v ≤ bdryDef G 6 K₀ :=
                  Finset.single_le_sum (f := fun x => 6 - degIn G K₀ x) (fun _ _ => Nat.zero_le _) hvK0
                omega
              obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K₀ v).card)
              exact ⟨K₀, hK₀_l, hvK0, u, (Finset.mem_filter.mp hu).2, Or.inr ⟨hvK0, (Finset.mem_filter.mp hu).1, Or.inl hvS⟩⟩
            · exact ⟨K₀, hK₀_l, hvK0, u, huv.symm, Or.inr ⟨hvK0, hS0K huS, Or.inr huS⟩⟩
        obtain ⟨K, hKl, hvK, u, huR⟩ := hexR
        have hGdeg : G.degree v = 6 := (hcomp K hKl).hdeg_G v hvK
        have hsub : B.neighborFinset v ⊆ (G.neighborFinset v).erase u := fun w hw => by
          have hBadj := (mem_neighborFinset ..).mp hw
          exact Finset.mem_erase.mpr ⟨fun hEq => hBadj.2 (hEq ▸ huR), (mem_neighborFinset ..).mpr hBadj.1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr huR.1),
            B.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc; omega
      have hJ_ctr : ∀ i ∈ J, ∃ K ∈ Ks.toFinset \ Ks₁', c ⟨i, 0⟩ ∈ K := fun i hi => by
        have hbi : 6 ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hnotX : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X := fun l hl =>
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
        have hdegB : 6 ≤ B.degree (c ⟨i, 0⟩) := by
          rw [← B.card_neighborFinset_eq_degree]
          have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ B.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
            rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
          have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
        by_contra hno; push Not at hno
        have hnotK : ∀ K ∈ Ks, c ⟨i, 0⟩ ∉ K := fun K hKm hc0 => by
          by_cases h1 : K ∈ Ks₁'
          · have := hdegB_lt _ (Or.inl ⟨K, h1, hc0⟩); omega
          · exact hno K (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, h1⟩) hc0
        set H := deleteVertsEdges (delIntEdgesList G Ks) X
        have hsubH : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
          exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hKm ⟨hc0, _⟩ => hnotK K hKm hc0⟩,
                 hnotX 0, hnotX l.succ⟩
        have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsubH
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, H.card_neighborFinset_eq_degree] at hc
        have := hH_deg (c ⟨i, 0⟩); omega
      -- Per-component count on `Ks.toFinset \ Ks₁'`:
      have hperK : ∀ K ∈ Ks.toFinset \ Ks₁',
          (J.filter (fun i => c ⟨i, 0⟩ ∈ K)).card ≤
            if K = K₀ then (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7)
            else gap2Q (K.card / 2) (bdryDef G 6 K) 6 := by
        intro K hKm
        have hKl : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hKm).1
        set JK := J.filter (fun i => c ⟨i, 0⟩ ∈ K)
        by_cases hEq0 : K = K₀
        · rw [if_pos hEq0]
          have hJK_K0 : ∀ i ∈ JK, c ⟨i, 0⟩ ∈ K₀ := fun i hi => hEq0 ▸ (Finset.mem_filter.mp hi).2
          split_ifs with hdom
          · apply Nat.le_zero.mpr; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have hc0 : c ⟨i, 0⟩ ∈ K₀ := hJK_K0 i hi
            have hbi : 6 ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
            have hdegB : 6 ≤ B.degree (c ⟨i, 0⟩) := by
              rw [← B.card_neighborFinset_eq_degree]
              have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ B.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
                rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
              have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
                Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
            have := hdegB_lt _ (Or.inr (Or.inr ⟨hdom, hc0⟩)); omega
          · -- Every star `i ∈ JK` has center in `K₀ \ S0`, and every leaf in `K₀` must also be in `K₀ \ S0`!
            have h7 : 7 * JK.card ≤ (K₀ \ S0).card + bdryDef G 6 K₀ :=
              star6_count_on_subset (B := B) (fun _ _ h => h.1) c hdisj hK₀_l Finset.sdiff_subset (hbdry_deg K₀ hK₀_l) JK
                (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2)
                (fun i hi => Finset.mem_sdiff.mpr ⟨hJK_K0 i hi, fun hS => by
                  have hbi : 6 ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
                  have hdegB : 6 ≤ B.degree (c ⟨i, 0⟩) := by
                    rw [← B.card_neighborFinset_eq_degree]
                    have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ B.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
                      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
                      exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
                    have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
                      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
                  have := hdegB_lt _ (Or.inr (Or.inl hS)); omega⟩)
                (fun i hi l hvK => Finset.mem_sdiff.mpr ⟨hvK, fun hvS => by
                  have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
                    c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
                  exact hBadj.2 ⟨hBadj.1, Or.inr ⟨hJK_K0 i hi, hvK, Or.inr hvS⟩⟩⟩)
            omega
        · rw [if_neg hEq0]
          have h7 : 7 * JK.card ≤ K.card + bdryDef G 6 K :=
            star6_count_on_subset (B := B) (fun _ _ h => h.1) c hdisj hKl Finset.Subset.rfl (hbdry_deg K hKl) JK
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2)
              (fun _ _ _ hvK => hvK)
          have hcardK : K.card = 2 * (K.card / 2) + 1 := by have := oddDegDComp_card_eq (hcomp K hKl); omega
          unfold gap2Q; omega
      have hJ_le : J.card ≤ (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7) +
          gap2Q w (bdryDef G 6 K_star) 6 + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 := by
        have hsub : J ⊆ (Ks.toFinset \ Ks₁').biUnion (fun K => J.filter (fun i => c ⟨i, 0⟩ ∈ K)) := fun i hi => by
          obtain ⟨K, hKm, hc0⟩ := hJ_ctr i hi
          exact Finset.mem_biUnion.mpr ⟨K, hKm, Finset.mem_filter.mpr ⟨hi, hc0⟩⟩
        have hsum_K := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hperK))
        have hK₀_in : K₀ ∈ Ks.toFinset \ Ks₁' := Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩
        have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
          Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
        rw [← Finset.add_sum_erase _ _ hK₀_in, if_pos rfl, ← Finset.add_sum_erase _ _ hKstar_in,
            if_neg hK₀_ne.symm, hw_eq] at hsum_K
        have hRest_eq : ∑ K ∈ Rest, (if K = K₀ then (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7)
            else gap2Q (K.card / 2) (bdryDef G 6 K) 6) = ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 :=
          Finset.sum_congr rfl (fun K hKR => if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).1)
        rw [hRest_eq] at hsum_K; omega
      have hBig_eq : Big.card = countGe bx 6 := (countGe_eq_card_fin bx 6).symm
      have hpart := Finset.card_sdiff_add_card_inter Big I_X
      have hi : (Big ∩ I_X).card ≤ I_X.card := Finset.card_le_card Finset.inter_subset_right
      dsimp only [J] at hJ_le; omega
  -- Split on `r ≤ domNumOn G K₀` vs `domNumOn G K₀ < r`!
  by_cases hdom0 : r ≤ domNumOn G K₀
  · have hr_lt_K0 : r - 1 ≤ K₀.card := by have := (hcomp K₀ hK₀_l).hge; omega
    obtain ⟨S0, hS0K, hS0c⟩ := Finset.exists_subset_card_eq hr_lt_K0
    have hc := hcolor S0 hS0K (by omega) (Or.inr trivial)
    have hK₀_odd : K₀.card = 2 * (K₀.card / 2) + 1 := by have := oddDegDComp_card_eq (hcomp K₀ hK₀_l); omega
    have hS0_sdiff : (K₀ \ S0).card = K₀.card - S0.card := Finset.card_sdiff_of_subset hS0K
    have hd6 := domNumOn_oddDegDComp_D6 (hcomp K₀ hK₀_l) (hbdry6 K₀ hK₀_l)
    have hb0 := hbdry6 K₀ hK₀_l
    split_ifs at hc
    · omega
    · omega
  · obtain ⟨Q0, hQ0_dom, hQ0_card⟩ := exists_min_domSet G K₀
    have hc := hcolor Q0 hQ0_dom.1 (by omega) (Or.inl hQ0_dom)
    rw [if_pos hQ0_dom] at hc
    omega

end Erdos561
