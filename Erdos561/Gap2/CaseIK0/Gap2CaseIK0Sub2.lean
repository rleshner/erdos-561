module

public import Erdos561.Gap2.Arith.Gap2CaseIK0MixedArith
public import Erdos561.Gap2.Single.Gap2SingleA2II
public import Erdos561.Gap2.Core.Gap2CaseA2III

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 0. General Abel Decomposition (`C_a ∪ C_b` Allowed) & Antitone Subset Sum -/

/-- Grid Abel decomposition on `Icc 1 D` allowing `u h = 0` (`C_a`) or `v h = 0` (`C_b`). -/
theorem k0m_grid_abel_decomp {D a₁ b₁ : ℕ} (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁))
    (x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ a₁ → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, a₁ < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ b₁ → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, b₁ < j → y j = 0) :
    let I := Finset.Icc 1 D
    let Pa : ℕ → ℕ := fun k => (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
    let Pb : ℕ → ℕ := fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
    let Ma := (Finset.Icc 1 a₁).sup (fun k => Pa k - k)
    let Mb := (Finset.Icc 1 b₁).sup (fun ℓ => Pb ℓ - ℓ)
    let Abad := ∑ k ∈ (Finset.Icc 1 a₁).filter (fun k => Pa k - k < Ma), (x k - x (k + 1))
    let Bbad := ∑ ℓ ∈ (Finset.Icc 1 b₁).filter (fun ℓ => Pb ℓ - ℓ < Mb), (y ℓ - y (ℓ + 1))
    Ma + Mb ≤ D - 1 ∧
    (∑ h ∈ I, (x (u h) + y (v h))) + Abad + Bbad ≤
      Ma * x 1 + Mb * y 1 + (∑ k ∈ Finset.Icc 1 a₁, x k) + (∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ) := by
  intro I Pa Pb Ma Mb Abad Bbad
  have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have hMsum : Ma + Mb ≤ D - 1 := by
    obtain ⟨k0, hk0, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a₁)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun k => Pa k - k)
    obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b₁)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => Pb ℓ - ℓ)
    change Ma = Pa k0 - k0 at hMa_eq
    change Mb = Pb ℓ0 - ℓ0 at hMb_eq
    have hpref := gap2_prefix_sum_le (δ := 0) I Subset.rfl u v
      (fun h hh => by
        rcases huv h hh with h1 | h2 | h3
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (Or.inl h2.2.2))
        · exact Or.inl (Or.inl h3.1))
      (Finset.mem_Icc.mp hk0).2 (Finset.mem_Icc.mp hℓ0).2
    change Pa k0 + Pb ℓ0 ≤ I.card + (k0 + ℓ0 - 1 - 0) at hpref
    have hPaD : Pa k0 ≤ D := hIcard ▸ Finset.card_filter_le _ _
    have hPbD : Pb ℓ0 ≤ D := hIcard ▸ Finset.card_filter_le _ _
    have hk01 := (Finset.mem_Icc.mp hk0).1; have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
    omega
  have hsum_a : (∑ h ∈ I, x (u h)) + Abad ≤ Ma * x 1 + ∑ k ∈ Finset.Icc 1 a₁, x k := by
    rw [gap2_sum_x_at_u_eq I u hx_ant hx0 hx_gt]
    change (∑ k ∈ Finset.Icc 1 a₁, Pa k * (x k - x (k + 1))) + Abad ≤ Ma * x 1 + ∑ k ∈ Finset.Icc 1 a₁, x k
    have h1 := gap2_sum_P_le_excess_add_S Pa hx_ant (hx_gt (a₁ + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := a₁) (M := Ma) (x := x) (P := Pa)
      (fun k hk => Finset.le_sup (f := fun j => Pa j - j) hk) hx_ant (hx_gt (a₁ + 1) (by omega))
    change (∑ k ∈ Finset.Icc 1 a₁, (Pa k - k) * (x k - x (k + 1))) + Abad ≤ Ma * x 1 at h2
    omega
  have hsum_b : (∑ h ∈ I, y (v h)) + Bbad ≤ Mb * y 1 + ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ := by
    rw [gap2_sum_x_at_u_eq I v hy_ant hy0 hy_gt]
    change (∑ ℓ ∈ Finset.Icc 1 b₁, Pb ℓ * (y ℓ - y (ℓ + 1))) + Bbad ≤ Mb * y 1 + ∑ ℓ ∈ Finset.Icc 1 b₁, y ℓ
    have h1 := gap2_sum_P_le_excess_add_S Pb hy_ant (hy_gt (b₁ + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := b₁) (M := Mb) (x := y) (P := Pb)
      (fun ℓ hℓ => Finset.le_sup (f := fun j => Pb j - j) hℓ) hy_ant (hy_gt (b₁ + 1) (by omega))
    change (∑ ℓ ∈ Finset.Icc 1 b₁, (Pb ℓ - ℓ) * (y ℓ - y (ℓ + 1))) + Bbad ≤ Mb * y 1 at h2
    omega
  rw [Finset.sum_add_distrib]
  exact ⟨hMsum, by omega⟩

/-- For any finite subset `S ⊆ Icc 1 N` with `S.card ≤ r` and antitone `g : ℕ → ℕ`,
`∑ h ∈ S, g h ≤ ∑ j ∈ Icc 1 r, g j`. -/
private lemma k0m_sum_antitone_subset_le_Icc {S : Finset ℕ} {r : ℕ} {g : ℕ → ℕ}
    (hS1 : ∀ h ∈ S, 1 ≤ h) (hcard : S.card ≤ r)
    (hant : ∀ i j, 1 ≤ i → i ≤ j → g j ≤ g i) :
    ∑ h ∈ S, g h ≤ ∑ j ∈ Finset.Icc 1 r, g j := by
  have hS_eq : ∑ h ∈ S, g h = ∑ i : Fin S.card, g ((S.orderEmbOfFin rfl) i) := by
    rw [← Finset.sum_coe_sort S g]
    exact (Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun x => g x.1)).symm
  have hIcc_eq : ∑ j ∈ Finset.Icc 1 S.card, g j = ∑ i : Fin S.card, g (i.val + 1) := by
    refine Finset.sum_bij (fun j hj => ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 hj1 j2 hj2 heq => by
        have h1 := (Finset.mem_Icc.mp hj1).1; have h2 := (Finset.mem_Icc.mp hj2).1
        have := congrArg Fin.val heq; dsimp only at this; omega)
      (fun i _ => ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (Nat.add_sub_cancel i.val 1)⟩)
      (fun j hj => by
        have h1 := (Finset.mem_Icc.mp hj).1
        exact congrArg g (by dsimp only; omega))
  have hpos_emb : ∀ (m : ℕ) (hm : m < S.card), m + 1 ≤ (S.orderEmbOfFin rfl) ⟨m, hm⟩ := fun m => by
    induction m with
    | zero => intro hm; exact hS1 _ (Finset.orderEmbOfFin_mem S rfl _)
    | succ k ih =>
      intro hm
      have hk : k < S.card := Nat.lt_of_succ_lt hm
      have hlt : (S.orderEmbOfFin rfl) ⟨k, hk⟩ < (S.orderEmbOfFin rfl) ⟨k + 1, hm⟩ :=
        (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih hk; omega
  calc ∑ h ∈ S, g h = ∑ i : Fin S.card, g ((S.orderEmbOfFin rfl) i) := hS_eq
    _ ≤ ∑ i : Fin S.card, g (i.val + 1) := Finset.sum_le_sum (fun i _ => hant _ _ (by omega) (hpos_emb i.val i.isLt))
    _ = ∑ j ∈ Finset.Icc 1 S.card, g j := hIcc_eq.symm
    _ ≤ ∑ j ∈ Finset.Icc 1 r, g j := Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hcard)

/-- `r = 2` `zero_bstar_mega_bound` wrapper:
`2 * (t + y₂) + excessSum a' ≤ 2 * H.edgeSet.ncard + 4 * (w - s) + 5`. -/
private lemma k0m_mega_r2 {N w : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
    let b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    2 * (b'.length + countGe b' 2) + excessSum a' ≤ 2 * H.edgeSet.ncard + 4 * (w - a'.length) + 5 := by
  intro a' b' H
  change a'.length ≤ w at hs
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hs_pos ha_fit
  change countGe b' 2 ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (2 - 1) at hiso
  have hmega := zero_bstar_mega_bound ha hb_val hArr hK hKs₁ (X := X) (r := 2) le_rfl hs_pos ht_pos hb_not
  change 2 * (∑ h ∈ Finset.Icc 1 2, countGe b' h) + 2 * a'.length ≤
    2 * H.edgeSet.ncard + 2 * (K_star.card / 2) +
    (∑ h ∈ Finset.Icc 2 2, (countGe b' h - tauAB H 0 (h - 1))) + 3 at hmega
  have hS2 : ∑ h ∈ Finset.Icc 1 2, countGe b' h = b'.length + countGe b' 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hy1]
  have hT2 : ∑ h ∈ Finset.Icc 2 2, (countGe b' h - tauAB H 0 (h - 1)) = countGe b' 2 - tauAB H 0 (2 - 1) := by
    rw [show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton]
  rw [hS2, hT2, show K_star.card / 2 = w by omega] at hmega
  omega

/-- Helper: `x₂ + x₃ ≤ excessSum a'` (for `3 ≤ a₁`). -/
private lemma k0m_x23_le_excess {a' : List ℕ} {a₁ : ℕ} (ha₁ : 3 ≤ a₁) (ha'_val : IsValidSeq a')
    (ha_le : ∀ x ∈ a', x ≤ a₁) :
    countGe a' 2 + countGe a' 3 ≤ excessSum a' := by
  have hSa := sum_countGe_drop_eq (W := 0) ha'_val (ha_le _ (List.getElem_mem _))
  simp only [List.drop_zero] at hSa
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 a₁ := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_Icc]; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => countGe a' k) hsub
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    countGe_one_eq_length ha'_val] at hle
  omega

/-! ### 1. Subcase III.2 with `3 ≤ r ≤ D`: Zero-`b*` `MEGA` Closure at `r_cut = min r b₁` -/

theorem gap2_k0_sub2_mega_close {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (f u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h)
    (hMa_eq : ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1)).card - 1 =
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k))
    (hMsum : (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1)
    (hr3 : 3 ≤ (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) + 1) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard := by
  intro H
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  set s := a'.length; set t := b'.length; set z := w - s
  have hx1 : countGe a' 1 = s := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = t := countGe_one_eq_length hb'_val
  set I := Finset.Icc 1 D
  set A := I.filter (fun h => 1 ≤ u h ∧ u h ≤ 1)
  have h1A : 1 ∈ A := by
    have := h123 1 (by decide)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨1, h1A⟩
  set r := A.card
  have hr_eq : r = (Finset.Icc 1 a₁).sup (fun k => (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) + 1 := by
    change A.card = _ + 1; change A.card - 1 = _ at hMa_eq; omega
  have hr_ge3 : 3 ≤ r := by omega
  have hr_leD : r ≤ D := by
    calc r ≤ I.card := Finset.card_filter_le _ _
      _ = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  set r_cut := min r b₁
  have hrc3 : 3 ≤ r_cut := le_min hr_ge3 hb₁
  have hrcD : r_cut + 1 ≤ D := by dsimp only [r_cut]; omega
  set X2 := ∑ k ∈ Finset.Icc 2 a₁, countGe a' k
  set Sb_rc := ∑ h ∈ Finset.Icc 1 r_cut, countGe b' h
  have hX2_eq : X2 = excessSum a' := by
    have hSa := sum_countGe_drop_eq (W := 0) ha'_val (ha_le _ (List.getElem_mem _))
    simp only [List.drop_zero] at hSa
    have hsp : ∑ k ∈ Finset.Icc 1 a₁, countGe a' k = s + X2 := by
      rw [show Finset.Icc 1 a₁ = insert 1 (Finset.Icc 2 a₁) by ext k; simp; omega,
        Finset.sum_insert (by simp), hx1]
    omega
  -- Zero-`b*` MEGA bound at `r_cut`:
  have hMdef_le : (∑ h ∈ Finset.Icc 2 r_cut, (countGe b' h - tauAB H 0 (h - 1))) ≤
      (r_cut - 1) * (2 * z + 2 - X2) := by
    calc ∑ h ∈ Finset.Icc 2 r_cut, (countGe b' h - tauAB H 0 (h - 1))
        ≤ ∑ _h ∈ Finset.Icc 2 r_cut, (2 * z + 2 - X2) := Finset.sum_le_sum (fun h hh => by
            have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (Finset.mem_Icc.mp hh).1 hs_pos ha_fit
            change countGe b' h ≤ (K_star.card + 1 - (excessSum a' + 2 * s)) + tauAB H 0 (h - 1) at hiso
            omega)
      _ = (r_cut - 1) * (2 * z + 2 - X2) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show r_cut + 1 - 2 = r_cut - 1 by omega]
  have hmega_raw := zero_bstar_mega_bound ha hb_val hArr hK hKs₁ (X := X) (r := r_cut) (by omega) hs_pos ht_pos hb_not
  change 2 * Sb_rc + 2 * s ≤ 2 * H.edgeSet.ncard + 2 * (K_star.card / 2) +
    (∑ h ∈ Finset.Icc 2 r_cut, (countGe b' h - tauAB H 0 (h - 1))) + 3 at hmega_raw
  have hmul_sub : (r_cut - 1) * (2 * z + 2 - X2) + (r_cut - 1) * X2 = (r_cut - 1) * (2 * z + 2) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hmul_rz : (r_cut - 1) * (2 * z + 2) + 2 * z = 2 * r_cut * z + 2 * (r_cut - 1) := by
    have h1 : (r_cut - 1) * (2 * z + 2) = (r_cut - 1) * (2 * z) + (r_cut - 1) * 2 := Nat.mul_add ..
    have h2 : (r_cut - 1) * (2 * z) + 2 * z = r_cut * (2 * z) := by
      rw [show (r_cut - 1) * (2 * z) + 2 * z = ((r_cut - 1) + 1) * (2 * z) by rw [Nat.add_mul, one_mul],
        Nat.sub_add_cancel (by omega)]
    rw [h1]; linarith
  have hmega : 2 * Sb_rc + (r_cut - 1) * X2 ≤ 2 * H.edgeSet.ncard + 2 * r_cut * z + 2 * (r_cut - 1) + 3 := by
    rw [show K_star.card / 2 = w by omega] at hmega_raw; omega
  -- Helper: layer `h ∈ A` bound:
  have hsumA : ∑ h ∈ A, (f h + 1) ≤ r * s + Sb_rc := by
    have hpt : ∀ h ∈ A, f h + 1 ≤ s + (if h ≤ b₁ then countGe b' h else 0) := fun h hh => by
      have hhI := (Finset.mem_filter.mp hh).1
      have hu1 : u h = 1 := by have := (Finset.mem_filter.mp hh).2; omega
      have hfpos := hall h hhI
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, h3⟩)
        rw [hu1, hx1, show v h = h by omega] at t
        rw [if_pos (by omega)]; omega
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hhI).2⟩) with t1 | t2 | t3
        · rw [hu1, hx1, show v h = h by omega] at t1
          rw [if_pos (by omega)]; omega
        · rw [hu1, hx1] at t2; rw [if_neg (by omega)]; omega
        · omega
    have hsub_le : ∑ h ∈ A, (if h ≤ b₁ then countGe b' h else 0) ≤ Sb_rc := by
      rw [← Finset.sum_filter]
      refine k0m_sum_antitone_subset_le_Icc
        (fun h hh => (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).1)
        (le_min (Finset.card_filter_le _ _) ?_)
        (fun i j _ hij => countGe_antitone_nat b' hij)
      calc (A.filter (fun h => h ≤ b₁)).card ≤ (Finset.Icc 1 b₁).card := Finset.card_le_card (fun h hh => by
              have h1 := Finset.mem_filter.mp hh
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1).1, h1.2⟩)
        _ = b₁ := by rw [Nat.card_Icc]; omega
    calc ∑ h ∈ A, (f h + 1) ≤ ∑ h ∈ A, (s + (if h ≤ b₁ then countGe b' h else 0)) := Finset.sum_le_sum hpt
      _ = r * s + ∑ h ∈ A, (if h ≤ b₁ then countGe b' h else 0) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ r * s + Sb_rc := Nat.add_le_add_left hsub_le _
  -- Bound `∑ h ∈ I \ A, (f h + 1) ≤ X2 + (D - r) * w`:
  have hsumRest : ∑ h ∈ I \ A, (f h + 1) ≤ X2 + (D - r) * w := by
    by_cases hrD : r = D
    · have hAeq : A = I := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [show I.card = D by dsimp only [I]; rw [Nat.card_Icc]; omega]; exact le_of_eq hrD.symm)
      rw [hAeq, Finset.sdiff_self]; simp
    · have hMb_pos : 1 ≤ (Finset.Icc 1 b₁).sup (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) := by omega
      obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b₁)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ)
      set B := I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ0)
      have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
      have hB_card : B.card = (D - r) + ℓ0 := by
        have h1 : B.card - ℓ0 = (Finset.Icc 1 b₁).sup (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) := hMb_eq.symm
        omega
      have hinter_sub : A ∩ B ⊆ Finset.Icc 1 ℓ0 := fun h hh => by
        have hA := Finset.mem_filter.mp (Finset.mem_inter.mp hh).1
        have hB := Finset.mem_filter.mp (Finset.mem_inter.mp hh).2
        have hsum : u h + v h = h + 1 := by
          by_cases h3 : h ≤ 3
          · exact (h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hA.1).1, h3⟩)).2.2.2.2.1
          · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hA.1).2⟩) with t1 | t2 | t3
            · exact t1.2.2.2.2.1
            · omega
            · omega
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hA.1).1, by omega⟩
      have hunion_sub : A ∪ B ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hAB := (Finset.card_union_add_card_inter A B).symm
      have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
      have hA_card : A.card = r := rfl
      have hunion_le : (A ∪ B).card ≤ D := hIcard ▸ Finset.card_le_card hunion_sub
      have hinter_le : (A ∩ B).card ≤ ℓ0 := by
        calc (A ∩ B).card ≤ (Finset.Icc 1 ℓ0).card := Finset.card_le_card hinter_sub
          _ = ℓ0 := by rw [Nat.card_Icc]; omega
      have hunion_eq : A ∪ B = I := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
      have hinter_eq : A ∩ B = Finset.Icc 1 ℓ0 := Finset.eq_of_subset_of_card_le hinter_sub
        (by rw [Nat.card_Icc]; omega)
      have hpt : ∀ h ∈ I \ A, f h + 1 ≤ (if 1 ≤ u h then countGe a' (u h) else 0) + w := fun h hh => by
        have hhI := (Finset.mem_sdiff.mp hh).1
        have hfpos := hall h hhI
        by_cases h3 : h ≤ 3
        · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, h3⟩)
          have hyv : countGe b' (v h) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' t.2.2.1) ht
          rw [if_pos t.1]; omega
        · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hhI).2⟩) with t1 | t2 | t3
          · have hyv : countGe b' (v h) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' t1.2.2.1) ht
            rw [if_pos t1.1]; omega
          · have hnotA := (Finset.mem_sdiff.mp hh).2
            have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
            have := (Finset.mem_filter.mp hB).2; omega
          · have hyv : countGe b' (v h) ≤ w := le_trans (by rw [← hy1]; exact countGe_antitone_nat b' t3.2.1) ht
            rw [if_neg (by omega)]; omega
      have hX_le : ∑ h ∈ I \ A, (if 1 ≤ u h then countGe a' (u h) else 0) ≤ X2 := by
        rw [← Finset.sum_filter]
        set S := (I \ A).filter (fun h => 1 ≤ u h)
        have hS_prop : ∀ h ∈ S, 2 ≤ h + 1 - ℓ0 ∧ h + 1 - ℓ0 ≤ u h ∧ u h ≤ a₁ := fun h hh => by
          have hhIA := (Finset.mem_filter.mp hh).1
          have hu1 := (Finset.mem_filter.mp hh).2
          have hhI := (Finset.mem_sdiff.mp hhIA).1
          have hnotA := (Finset.mem_sdiff.mp hhIA).2
          have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
          have hvle := (Finset.mem_filter.mp hB).2
          have hgt_l0 : ℓ0 < h := by
            by_contra hle; push Not at hle
            have hmem : h ∈ A ∩ B := by rw [hinter_eq]; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, hle⟩
            exact hnotA (Finset.mem_inter.mp hmem).1
          have hbox : u h ≤ a₁ ∧ u h + v h = h + 1 := by
            by_cases h3 : h ≤ 3
            · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, h3⟩); exact ⟨t.2.1, t.2.2.2.2.1⟩
            · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hhI).2⟩) with t1 | t2 | t3
              · exact ⟨t1.2.1, t1.2.2.2.2.1⟩
              · omega
              · omega
          exact ⟨by omega, by omega, hbox.1⟩
        calc ∑ h ∈ S, countGe a' (u h)
            ≤ ∑ h ∈ S, countGe a' (h + 1 - ℓ0) := Finset.sum_le_sum (fun h hh => countGe_antitone_nat a' (hS_prop h hh).2.1)
          _ = ∑ k ∈ S.image (fun h => h + 1 - ℓ0), countGe a' k := (Finset.sum_image (fun h1 hh1 h2 hh2 heq => by
                have := (hS_prop h1 hh1).1; have := (hS_prop h2 hh2).1; omega)).symm
          _ ≤ ∑ k ∈ Finset.Icc 2 a₁, countGe a' k := Finset.sum_le_sum_of_subset (fun k hk => by
                obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
                have := hS_prop h hh; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
      have hcard_rest : (I \ A).card = D - r := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hIcard, hA_card]
      calc ∑ h ∈ I \ A, (f h + 1) ≤ ∑ h ∈ I \ A, ((if 1 ≤ u h then countGe a' (u h) else 0) + w) := Finset.sum_le_sum hpt
        _ = (∑ h ∈ I \ A, (if 1 ≤ u h then countGe a' (u h) else 0)) + (D - r) * w := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_rest, smul_eq_mul]
        _ ≤ X2 + (D - r) * w := Nat.add_le_add_right hX_le _
  have hsum_all : (∑ h ∈ I, f h) + D = ∑ h ∈ I, (f h + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, show I.card = D by dsimp only [I]; rw [Nat.card_Icc]; omega, smul_eq_mul, mul_one]
  have hpart : ∑ h ∈ I, (f h + 1) = (∑ h ∈ A, (f h + 1)) + ∑ h ∈ I \ A, (f h + 1) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hrc_z : r * s + r_cut * z ≤ r * w := by
    have h1 : r_cut * s + r_cut * z = r_cut * w := by rw [← Nat.mul_add, Nat.add_sub_of_le hs]
    have h2 : (r - r_cut) * s ≤ (r - r_cut) * w := Nat.mul_le_mul_left _ hs
    have h3 : r_cut * s + (r - r_cut) * s = r * s := by rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left _ _)]
    have h4 : r_cut * w + (r - r_cut) * w = r * w := by rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left _ _)]
    omega
  have hDw : r * w + (D - r) * w = D * w := by rw [← Nat.add_mul, Nat.add_sub_of_le hr_leD]
  have hmiracle : (∑ h ∈ I, f h) + r_cut * z + D ≤ D * w + X2 + Sb_rc := by omega
  exact gap2_mega_miracle_close hrc3 hrcD le_rfl hmiracle hmega

/-! ### 2. Subcase III.2 with `r = 2, ℓ₀ = 1` (Zero-`b*`, Zero-Bonus) -/

private lemma k0m_r2_l01_card_ge2 {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (f u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hstar : ℕ) (hhstar : hstar ∈ Finset.Icc 2 D) (hu_hstar : u hstar = 1)
    (hrest_v1 : ∀ h ∈ Finset.Icc 2 D, h ≠ hstar → v h = 1)
    (h1 h2 : ℕ) (hh1 : h1 ∈ Finset.Icc 2 D) (hh2 : h2 ∈ Finset.Icc 2 D)
    (hne1 : h1 ≠ hstar) (hne2 : h2 ≠ hstar) (hne12 : h1 ≠ h2)
    (hu1_pos : 1 ≤ u h1) (hu2_pos : 1 ≤ u h2)
    (hx1_pos : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h1)
    (hx2_pos : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h2) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  have _ := hs
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hy2t : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  set mb := starPackCap b' K_star.card
  have hmb3 : 3 * mb ≤ 2 * w + 1 + (b'.length - countGe b' 2) := by
    have := starPackCap_3_bound hb'_val K_star.card; omega
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  -- Since `h1 ≠ h2` in `Icc 2 D`, at least one is `≥ 3`, so `1 ≤ countGe a' 3 ≤ countGe a' 2`, hence `2 ≤ excessSum a'`:
  have hX2_ge2 : 2 ≤ excessSum a' := by
    have h3 : 1 ≤ countGe a' 3 := by
      have hge3 : 3 ≤ h1 ∨ 3 ≤ h2 := by
        have := (Finset.mem_Icc.mp hh1).1; have := (Finset.mem_Icc.mp hh2).1; omega
      rcases hge3 with h | h
      · exact le_trans hx1_pos (countGe_antitone_nat a' h)
      · exact le_trans hx2_pos (countGe_antitone_nat a' h)
    have h2 : 1 ≤ countGe a' 2 := le_trans h3 (countGe_antitone_nat a' (by decide))
    have := k0m_x23_le_excess ha₁ ha'_val ha_le; omega
  let α : ℕ → ℕ := fun h => if h = hstar then 0 else h - 1
  let β : ℕ → ℕ := fun h => if h = hstar then h - 1 else 0
  refine gap2_peel_to_sum_le (by omega) H f α β (fun h _ => by dsimp only [α, β]; split_ifs <;> omega) ?_
  let d : ℕ → ℤ := fun h => (if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) - (w : ℤ)
  change ∑ h ∈ Finset.Icc 1 D, d h ≤ 0
  have hd1 : d 1 ≤ -1 := by
    dsimp only [d]; simp only [↓reduceIte]
    have t := h123 1 (by decide)
    rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
  have hdh_v1 : ∀ h ∈ Finset.Icc 2 D, h ≠ hstar → d h ≤ max (-1 : ℤ) ((mb : ℤ) - w) := fun h hh hne => by
    have hh2 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hv1 := hrest_v1 h hh hne
    dsimp only [d, α, β]; simp only [show h ≠ 1 by omega, hne, ↓reduceIte]
    have hcase : (u h = h ∧ f h ≤ countGe a' h + b'.length - 1) ∨ f h ≤ w - 1 := by
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
        rw [hv1, hy1] at t; exact Or.inl ⟨by omega, by rw [show u h = h by omega] at t; exact t.2.2.2.2.2⟩
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · rw [hv1, hy1] at t1; exact Or.inl ⟨by omega, by rw [show u h = h by omega] at t1; exact t1.2.2.2.2.2⟩
        · omega
        · rw [hv1, hy1] at t3; exact Or.inr (by omega)
    rcases hcase with ⟨_, hfle⟩ | hfw
    · by_cases hx0 : countGe a' h = 0
      · rw [hx0, zero_add] at hfle; exact le_trans (by omega) (le_max_left _ _)
      · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh2 (by change 1 ≤ countGe a' h; omega) hb_not
        change countGe a' h + b'.length ≤ mb + 1 + tauAB H (h - 1) 0 at hu43
        exact le_trans (by omega) (le_max_right _ _)
    · exact le_trans (by omega) (le_max_left _ _)
  have hdh_pos : ∀ h ∈ Finset.Icc 2 D, h ≠ hstar → 1 ≤ u h → 1 ≤ countGe a' h → 3 * d h ≤ 1 - (countGe b' 2 : ℤ) := fun h hh hne _ hxp => by
    have hh2 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hv1 := hrest_v1 h hh hne
    dsimp only [d, α, β]; simp only [show h ≠ 1 by omega, hne, ↓reduceIte]
    have hfle : f h ≤ countGe a' h + b'.length - 1 := by
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
        rw [hv1, hy1, show u h = h by omega] at t; exact t.2.2.2.2.2
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · rw [hv1, hy1, show u h = h by omega] at t1; exact t1.2.2.2.2.2
        · omega
        · omega
    have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh2 hxp hb_not
    change countGe a' h + b'.length ≤ mb + 1 + tauAB H (h - 1) 0 at hu43
    omega
  have hd_hstar : 2 * d hstar ≤ (countGe b' 2 : ℤ) - 2 := by
    have hh2 := (Finset.mem_Icc.mp hhstar).1; have hhD := (Finset.mem_Icc.mp hhstar).2
    dsimp only [d, α, β]; simp only [show hstar ≠ 1 by omega, ↓reduceIte]
    have hcase : f hstar ≤ a'.length + countGe b' hstar - 1 ∨ f hstar ≤ w - 1 := by
      by_cases h3 : hstar ≤ 3
      · have t := h123 hstar (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
        rw [hu_hstar, hx1, show v hstar = hstar by omega] at t; exact Or.inl t.2.2.2.2.2
      · rcases h4D hstar (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · rw [hu_hstar, hx1, show v hstar = hstar by omega] at t1; exact Or.inl t1.2.2.2.2.2
        · rw [hu_hstar, hx1] at t2; exact Or.inr (by omega)
        · omega
    rcases hcase with hfle | hfw
    · have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) hh2 hs_pos ha_fit
      change countGe b' hstar ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (hstar - 1) at hiso
      have hy_le : countGe b' hstar ≤ countGe b' 2 := countGe_antitone_nat b' hh2
      omega
    · omega
  have hd_h1 : 3 * d h1 ≤ 1 - (countGe b' 2 : ℤ) := hdh_pos h1 hh1 hne1 hu1_pos hx1_pos
  have hd_h2 : 3 * d h2 ≤ 1 - (countGe b' 2 : ℤ) := hdh_pos h2 hh2 hne2 hu2_pos hx2_pos
  set T : Finset ℕ := {1, hstar, h1, h2}
  have hT_sub : T ⊆ Finset.Icc 1 D := by
    intro h hh; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhstar).1; omega, (Finset.mem_Icc.mp hhstar).2⟩
    · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh1).1; omega, (Finset.mem_Icc.mp hh1).2⟩
    · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh2).1; omega, (Finset.mem_Icc.mp hh2).2⟩
  have h1_ne_hs : (1 : ℕ) ≠ hstar := by have := (Finset.mem_Icc.mp hhstar).1; omega
  have h1_ne_h1 : (1 : ℕ) ≠ h1 := by have := (Finset.mem_Icc.mp hh1).1; omega
  have h1_ne_h2 : (1 : ℕ) ≠ h2 := by have := (Finset.mem_Icc.mp hh2).1; omega
  have hsumT : ∑ h ∈ T, d h = d 1 + d hstar + d h1 + d h2 := by
    dsimp only [T]
    rw [Finset.sum_insert (by simp [h1_ne_hs, h1_ne_h1, h1_ne_h2]),
      Finset.sum_insert (by simp [hne1.symm, hne2.symm]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]; ring
  have hrest_le : ∑ h ∈ Finset.Icc 1 D \ T, d h ≤ 0 := Finset.sum_nonpos (fun h hh => by
    have hhI := (Finset.mem_sdiff.mp hh).1; have hnotT := (Finset.mem_sdiff.mp hh).2
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
    have hbd := hdh_v1 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩) hnotT.2.1
    exact le_trans hbd (max_le (by omega) (by omega)))
  have hsplit : ∑ h ∈ Finset.Icc 1 D, d h = (∑ h ∈ T, d h) + ∑ h ∈ Finset.Icc 1 D \ T, d h := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT_sub]
  omega

/-- Subcase III.2 with `r = 2, ℓ₀ = 1` (`A = {1, hstar}`, all `h ∈ Icc 2 D \ {hstar}` have `v h = 1`). -/
theorem gap2_k0_sub2_r2_l01_close {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (f u v : ℕ → ℕ)
    (hf2_12 : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 2)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hstar : ℕ) (hhstar : hstar ∈ Finset.Icc 2 D) (hu_hstar : u hstar = 1)
    (hrest_v1 : ∀ h ∈ Finset.Icc 2 D, h ≠ hstar → v h = 1) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  set K := ((Finset.Icc 2 D).erase hstar).filter (fun h => 1 ≤ u h ∧ 1 ≤ countGe a' h)
  by_cases hK2 : 2 ≤ K.card
  · obtain ⟨h1, hh1K, h2, hh2K, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have h1f := Finset.mem_filter.mp hh1K; have h2f := Finset.mem_filter.mp hh2K
    exact k0m_r2_l01_card_ge2 hD ha₁ ha hb_val hArr hK hK_odd hKs₁ ha_le hs ht hs_pos ht_pos hnu
      ha_fit hb_not f u v h123 h4D hstar hhstar hu_hstar hrest_v1 h1 h2
      (Finset.mem_erase.mp h1f.1).2 (Finset.mem_erase.mp h2f.1).2
      (Finset.mem_erase.mp h1f.1).1 (Finset.mem_erase.mp h2f.1).1 hne12
      h1f.2.1 h2f.2.1 h1f.2.2 h2f.2.2
  · -- `K.card ≤ 1`:
    by_cases h2inK : 2 ∈ K
    · -- `hstar ≥ 3`, `u 2 = 2, v 2 = 1`, `1 ≤ countGe a' 2`, and `K = {2}`:
      have h2f := Finset.mem_filter.mp h2inK
      have hne2 : (2 : ℕ) ≠ hstar := (Finset.mem_erase.mp h2f.1).1
      have hx2_pos : 1 ≤ countGe a' 2 := h2f.2.2
      have hK_eq : K = {2} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h2inK, fun h hh => by
        by_contra hne
        have : 2 ≤ K.card := by
          calc 2 = ({2, h} : Finset ℕ).card := by rw [Finset.card_pair (Ne.symm hne)]
            _ ≤ K.card := Finset.card_le_card (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact h2inK; rwa [Finset.mem_singleton.mp hx'])
        omega⟩
      have hX2_ge : countGe a' 2 ≤ excessSum a' := by
        have := k0m_x23_le_excess ha₁ ha'_val ha_le; omega
      have hy2t : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
      set mb := starPackCap b' K_star.card
      have hmb3 : 3 * mb ≤ 2 * w + 1 + (b'.length - countGe b' 2) := by
        have := starPackCap_3_bound hb'_val K_star.card; omega
      let α : ℕ → ℕ := fun h => if h = hstar then 0 else h - 1
      let β : ℕ → ℕ := fun h => if h = hstar then h - 1 else 0
      refine gap2_peel_to_sum_le (by omega) H f α β (fun h _ => by dsimp only [α, β]; split_ifs <;> omega) ?_
      let d : ℕ → ℤ := fun h => (if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) - (w : ℤ)
      change ∑ h ∈ Finset.Icc 1 D, d h ≤ 0
      have hd1 : d 1 ≤ -1 := by
        dsimp only [d]; simp only [↓reduceIte]
        have t := h123 1 (by decide)
        rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
      have h2t := h123 2 (by decide)
      have hv2_1 : v 2 = 1 := hrest_v1 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hne2
      have hu2_2 : u 2 = 2 := by omega
      have hf2_le : f 2 ≤ countGe a' 2 + b'.length - 1 := by rw [hu2_2, hv2_1, hy1] at h2t; exact h2t.2.2.2.2.2
      have hd2 : 3 * d 2 ≤ 1 - (countGe b' 2 : ℤ) := by
        dsimp only [d, α, β]; simp only [show (2 : ℕ) ≠ 1 by decide, hne2, ↓reduceIte]
        have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hx2_pos hb_not
        change countGe a' 2 + b'.length ≤ mb + 1 + tauAB H (2 - 1) 0 at hu43; omega
      have hd_hstar : 3 * d hstar ≤ (countGe b' 2 : ℤ) - 1 := by
        have hh2 := (Finset.mem_Icc.mp hhstar).1; have hhD := (Finset.mem_Icc.mp hhstar).2
        dsimp only [d, α, β]; simp only [show hstar ≠ 1 by omega, ↓reduceIte]
        have hcase : f hstar ≤ a'.length + countGe b' hstar - 1 ∨ f hstar ≤ w - 1 := by
          by_cases h3 : hstar ≤ 3
          · have t := h123 hstar (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
            rw [hu_hstar, hx1, show v hstar = hstar by omega] at t; exact Or.inl t.2.2.2.2.2
          · rcases h4D hstar (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
            · rw [hu_hstar, hx1, show v hstar = hstar by omega] at t1; exact Or.inl t1.2.2.2.2.2
            · rw [hu_hstar, hx1] at t2; exact Or.inr (by omega)
            · omega
        rcases hcase with hfle | hfw
        · by_cases hy2_0 : countGe b' 2 = 0
          · have : countGe b' hstar = 0 := Nat.eq_zero_of_le_zero (le_trans (countGe_antitone_nat b' hh2) (le_of_eq hy2_0))
            rw [this, add_zero] at hfle; omega
          · have hopt2 := hf2_12 (by omega)
            have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) hh2 hs_pos ha_fit
            change countGe b' hstar ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (hstar - 1) at hiso
            have hy_le : countGe b' hstar ≤ countGe b' 2 := countGe_antitone_nat b' hh2
            omega
        · omega
      have hd_other : ∀ h ∈ Finset.Icc 1 D \ ({1, 2, hstar} : Finset ℕ), d h ≤ -1 := fun h hh => by
        have hhI := (Finset.mem_sdiff.mp hh).1; have hnot := (Finset.mem_sdiff.mp hh).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hhI).1; omega
        have hhD := (Finset.mem_Icc.mp hhI).2
        have hv1 := hrest_v1 h (Finset.mem_Icc.mpr ⟨hh2, hhD⟩) hnot.2.2
        have hnotK : h ∉ K := by rw [hK_eq, Finset.mem_singleton]; exact hnot.2.1
        have hfw : f h ≤ w - 1 := by
          by_cases h3 : h ≤ 3
          · have t := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
            have hx0 : countGe a' h = 0 := by
              by_contra hne; exact hnotK (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hnot.2.2, Finset.mem_Icc.mpr ⟨hh2, hhD⟩⟩, t.1, by omega⟩)
            rw [hv1, show u h = h by omega, hx0, zero_add, hy1] at t; omega
          · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
            · have hx0 : countGe a' h = 0 := by
                by_contra hne; exact hnotK (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hnot.2.2, Finset.mem_Icc.mpr ⟨hh2, hhD⟩⟩, t1.1, by omega⟩)
              rw [hv1, show u h = h by omega, hx0, zero_add, hy1] at t1; omega
            · omega
            · rw [hv1, hy1] at t3; omega
        dsimp only [d]; simp only [hnot.1, ↓reduceIte]; omega
      set T : Finset ℕ := {1, 2, hstar}
      have hT_sub : T ⊆ Finset.Icc 1 D := by
        intro h hh; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨by decide, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhstar).1; omega, (Finset.mem_Icc.mp hhstar).2⟩
      have hsumT : ∑ h ∈ T, d h = d 1 + d 2 + d hstar := by
        dsimp only [T]
        rw [Finset.sum_insert (by simp [show (1 : ℕ) ≠ hstar by have := (Finset.mem_Icc.mp hhstar).1; omega]),
          Finset.sum_insert (by simp [hne2]), Finset.sum_singleton]; ring
      have hrest_le : ∑ h ∈ Finset.Icc 1 D \ T, d h ≤ 0 :=
        Finset.sum_nonpos (fun h hh => le_trans (hd_other h hh) (by decide))
      have hsplit : ∑ h ∈ Finset.Icc 1 D, d h = (∑ h ∈ T, d h) + ∑ h ∈ Finset.Icc 1 D \ T, d h := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT_sub]
      omega
    · -- `K.card ≤ 1` and `2 ∉ K`: every element of `K` is `≥ 3`, so `2 * ∑_{h ∈ K} countGe a' h ≤ excessSum a'`!
      have hmega2 := k0m_mega_r2 ha hb_val hArr hK hK_odd hKs₁ hs hs_pos ht_pos ha_fit hb_not
      change 2 * (b'.length + countGe b' 2) + excessSum a' ≤ 2 * H.edgeSet.ncard + 4 * (w - a'.length) + 5 at hmega2
      have h2X_le : 2 * ∑ h ∈ K, countGe a' h ≤ excessSum a' := by
        have hsum_le : ∑ h ∈ K, countGe a' h ≤ countGe a' 3 := by
          by_cases hKe : K = ∅
          · rw [hKe]; simp
          · obtain ⟨h0, hh0⟩ := Finset.nonempty_iff_ne_empty.mpr hKe
            have hKeq : K = {h0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hh0, fun h hh => by
              by_contra hne
              have : 2 ≤ K.card := by
                calc 2 = ({h0, h} : Finset ℕ).card := by rw [Finset.card_pair (Ne.symm hne)]
                  _ ≤ K.card := Finset.card_le_card (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact hh0; rwa [Finset.mem_singleton.mp hx'])
              omega⟩
            rw [hKeq, Finset.sum_singleton]
            have h0ne2 : h0 ≠ 2 := fun he => h2inK (he ▸ hh0)
            have h0ge2 := (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hh0).1).2).1
            exact countGe_antitone_nat a' (by omega)
        have h32 : countGe a' 3 ≤ countGe a' 2 := countGe_antitone_nat a' (by decide)
        have := k0m_x23_le_excess ha₁ ha'_val ha_le; omega
      have hfh_bd : ∀ h ∈ (Finset.Icc 2 D).erase hstar, f h ≤ (if h ∈ K then countGe a' h else 0) + w - 1 := fun h hh => by
        have hne := (Finset.mem_erase.mp hh).1; have hhI := (Finset.mem_erase.mp hh).2
        have hv1 := hrest_v1 h hhI hne
        by_cases h3 : h ≤ 3
        · have t := h123 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, h3⟩)
          have hu1 : 1 ≤ u h := t.1
          rw [hv1, hy1, show u h = h by omega] at t
          by_cases hK' : h ∈ K
          · rw [if_pos hK']; omega
          · have hx0 : countGe a' h = 0 := by
              by_contra hne0; exact hK' (Finset.mem_filter.mpr ⟨hh, hu1, by omega⟩)
            rw [hx0, zero_add] at t; rw [if_neg hK']; omega
        · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hhI).2⟩) with t1 | t2 | t3
          · have hu1 : 1 ≤ u h := t1.1
            rw [hv1, hy1, show u h = h by omega] at t1
            by_cases hK' : h ∈ K
            · rw [if_pos hK']; omega
            · have hx0 : countGe a' h = 0 := by
                by_contra hne0; exact hK' (Finset.mem_filter.mpr ⟨hh, hu1, by omega⟩)
              rw [hx0, zero_add] at t1; rw [if_neg hK']; omega
          · omega
          · rw [hv1, hy1] at t3; split_ifs <;> omega
      have hf1_le : f 1 ≤ a'.length + b'.length - 1 := by
        have t := h123 1 (by decide)
        rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; exact t.2.2.2.2.2
      have hfhs_le : f hstar ≤ a'.length + countGe b' 2 - 1 := by
        have hh2 := (Finset.mem_Icc.mp hhstar).1; have hhD := (Finset.mem_Icc.mp hhstar).2
        have hy_le : countGe b' hstar ≤ countGe b' 2 := countGe_antitone_nat b' hh2
        by_cases h3 : hstar ≤ 3
        · have t := h123 hstar (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
          rw [hu_hstar, hx1, show v hstar = hstar by omega] at t; omega
        · rcases h4D hstar (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
          · rw [hu_hstar, hx1, show v hstar = hstar by omega] at t1; omega
          · rw [hu_hstar, hx1] at t2; omega
          · omega
      have hsplit : Finset.Icc 1 D = insert 1 (insert hstar ((Finset.Icc 2 D).erase hstar)) := by
        ext h; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]
        have := (Finset.mem_Icc.mp hhstar).1; have := (Finset.mem_Icc.mp hhstar).2; omega
      have hcard_e : ((Finset.Icc 2 D).erase hstar).card = D - 2 := by
        rw [Finset.card_erase_of_mem hhstar, Nat.card_Icc]; omega
      have hsum_e : ∑ h ∈ (Finset.Icc 2 D).erase hstar, f h ≤ (∑ h ∈ K, countGe a' h) + (D - 2) * (w - 1) := by
        have h1 : ∑ h ∈ (Finset.Icc 2 D).erase hstar, f h ≤
            ∑ h ∈ (Finset.Icc 2 D).erase hstar, ((if h ∈ K then countGe a' h else 0) + (w - 1)) :=
          Finset.sum_le_sum (fun h hh => by have := hfh_bd h hh; omega)
        have h2 : ∑ h ∈ (Finset.Icc 2 D).erase hstar, (if h ∈ K then countGe a' h else 0) = ∑ h ∈ K, countGe a' h := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        rw [Finset.sum_add_distrib, h2, Finset.sum_const, hcard_e, smul_eq_mul] at h1; exact h1
      have hsum_all : ∑ h ∈ Finset.Icc 1 D, f h = f 1 + f hstar + ∑ h ∈ (Finset.Icc 2 D).erase hstar, f h := by
        rw [hsplit, Finset.sum_insert (by simp [show (1 : ℕ) ≠ hstar by have := (Finset.mem_Icc.mp hhstar).1; omega]),
          Finset.sum_insert (by simp)]; ring
      have hDw : (D - 2) * (w - 1) + (D - 2) + 2 * w = D * w := by
        have h1 : (D - 2) * (w - 1) + (D - 2) = (D - 2) * w := by
          rw [show (D - 2) * (w - 1) + (D - 2) = (D - 2) * ((w - 1) + 1) by rw [Nat.mul_add, mul_one],
            Nat.sub_add_cancel (by omega)]
        have h2 : (D - 2) * w + 2 * w = D * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      omega

/-! ### 3. Subcase III.2 with `r = 2, ℓ₀ = 2` (`A = {1, 2}`, `v h ∈ {1, 2}` for `h ∈ Icc 3 D`) -/

private lemma k0m_r2_l02_ygt {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hygt : gap2Q w bstar 2 < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (f u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hu2 : u 2 = 1 ∧ v 2 = 2)
    (hv_le2 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ v h ∧ v h ≤ 2) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hw_eq : K_star.card / 2 = w := by omega
  have hq2 := gap2Q_mul_le w bstar 2
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  let α : ℕ → ℕ := fun h => if 1 ≤ u h then u h - 1 else 0
  let β : ℕ → ℕ := fun h => if 1 ≤ u h then v h - 1 else h - 1
  refine gap2_peel_to_sum_le (by omega) H f α β (fun h hh => by
    have hh2 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    dsimp only [α, β]; split_ifs with hu
    · by_cases h3 : h ≤ 3
      · have := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩); omega
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · omega
        · have := hv_le2 h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩); omega
        · omega
    · omega) (Finset.sum_nonpos (fun h hh => ?_))
  by_cases h1 : h = 1
  · subst h1; simp only [↓reduceIte]
    have t := h123 1 (by decide)
    rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
  · simp only [h1, ↓reduceIte]
    have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
    have hhD := (Finset.mem_Icc.mp hh).2
    by_cases h2 : h = 2
    · subst h2
      have hα : α 2 = 0 := by dsimp only [α]; rw [hu2.1]; decide
      have hβ : β 2 = 1 := by dsimp only [β]; rw [hu2.1, hu2.2]; decide
      rw [hα, hβ]
      have t := h123 2 (by decide); rw [hu2.1, hu2.2] at t
      have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := 1) (v := 2)
        hbstar le_rfl (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' 1; rw [hx1]; exact hs_pos)
      dsimp only at hq; rw [hw_eq] at hq
      change countGe b' 2 + countGe a' 1 ≤ gap2Q w bstar 2 + 1 + tauAB H 0 1 at hq; omega
    · have hh3 : 3 ≤ h := by omega
      have hvl := hv_le2 h (Finset.mem_Icc.mpr ⟨hh3, hhD⟩)
      have hcase : (1 ≤ u h ∧ u h + v h = h + 1 ∧ f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨ f h ≤ w - 1 := by
        by_cases h3 : h = 3
        · subst h3; have t := h123 3 (by decide); exact Or.inl ⟨t.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
        · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
          · exact Or.inl ⟨t1.1, t1.2.2.2.2.1, t1.2.2.2.2.2⟩
          · omega
          · have : countGe b' (v h) ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' t3.2.1
            exact Or.inr (by omega)
      rcases hcase with ⟨hu1, hsum, hfle⟩ | hfw
      · have hα : α h = u h - 1 := if_pos hu1
        have hβ : β h = v h - 1 := if_pos hu1
        rw [hα, hβ]
        rcases (by omega : v h = 1 ∨ v h = 2) with hv1 | hv2
        · rw [hv1, show u h = h by omega] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
          by_cases hx0 : countGe a' h = 0
          · rw [hx0, zero_add] at hfle; omega
          · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh2 (by change 1 ≤ countGe a' h; omega) hb_not
            change countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 at hu43; omega
        · rw [hv2, show u h = h - 1 by omega] at hfle ⊢
          by_cases hx0 : countGe a' (h - 1) = 0
          · rw [hx0, zero_add] at hfle
            have : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
            omega
          · have hq := lemma43_q_obstruction_symm ha hb_val hArr hK hKs₁ (X := X) (bstar := bstar) (u := h - 1) (v := 2)
              hbstar (by omega) (by decide) (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' (h - 1); omega)
            dsimp only at hq; rw [hw_eq] at hq
            change countGe b' 2 + countGe a' (h - 1) ≤ gap2Q w bstar 2 + 1 + tauAB H (h - 1 - 1) (2 - 1) at hq; omega
      · omega

private lemma k0m_r2_l02_le_w {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hsum_le : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ w)
    (f u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hu2 : u 2 = 1 ∧ v 2 = 2)
    (hv_le2 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ v h ∧ v h ≤ 2) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  set K₁ := (Finset.Icc 3 D).filter (fun h => 1 ≤ u h ∧ v h = 1 ∧ 1 ≤ countGe a' h)
  -- Helper: any `h ∈ Icc 3 D \ K₁` satisfies `f h ≤ w - 1`!
  have hnotK1_le : ∀ h ∈ Finset.Icc 3 D, h ∉ K₁ → f h ≤ w - 1 := fun h hh hnot => by
    have hh3 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hvl := hv_le2 h hh
    have hcase : (1 ≤ u h ∧ u h + v h = h + 1 ∧ f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨ f h ≤ w - 1 := by
      by_cases h3 : h = 3
      · subst h3; have t := h123 3 (by decide); exact Or.inl ⟨t.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · exact Or.inl ⟨t1.1, t1.2.2.2.2.1, t1.2.2.2.2.2⟩
        · omega
        · have : countGe b' (v h) ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' t3.2.1
          exact Or.inr (by omega)
    rcases hcase with ⟨hu1, hsum, hfle⟩ | hfw
    · rcases (by omega : v h = 1 ∨ v h = 2) with hv1 | hv2
      · have hx0 : countGe a' h = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hh, hu1, hv1, by omega⟩)
        rw [hv1, show u h = h by omega, hx0, zero_add, hy1] at hfle; omega
      · have hle2 : countGe a' (u h) ≤ countGe a' 2 := countGe_antitone_nat a' (by omega)
        rw [hv2] at hfle; omega
    · exact hfw
  by_cases hK2 : 2 ≤ K₁.card
  · obtain ⟨h1, hh1K, h2, hh2K, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < K₁.card)
    have h1f := Finset.mem_filter.mp hh1K; have h2f := Finset.mem_filter.mp hh2K
    have hX2_ge2 : 2 ≤ excessSum a' := by
      have h3 : 1 ≤ countGe a' 3 := le_trans h1f.2.2.2 (countGe_antitone_nat a' (Finset.mem_Icc.mp h1f.1).1)
      have h2 : 1 ≤ countGe a' 2 := le_trans h3 (countGe_antitone_nat a' (by decide))
      have := k0m_x23_le_excess ha₁ ha'_val ha_le; omega
    set mb := starPackCap b' K_star.card
    have hmb3 : 3 * mb ≤ 2 * w + 1 + (b'.length - countGe b' 2) := by
      have := starPackCap_3_bound hb'_val K_star.card; omega
    let α : ℕ → ℕ := fun h => if h = 2 then 0 else h - 1
    let β : ℕ → ℕ := fun h => if h = 2 then 1 else 0
    refine gap2_peel_to_sum_le (by omega) H f α β (fun h hh => by
      have := (Finset.mem_Icc.mp hh).1; dsimp only [α, β]; split_ifs <;> omega) ?_
    let d : ℕ → ℤ := fun h => (if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) - (w : ℤ)
    change ∑ h ∈ Finset.Icc 1 D, d h ≤ 0
    have hd1 : d 1 ≤ -1 := by
      dsimp only [d]; simp only [↓reduceIte]
      have t := h123 1 (by decide)
      rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
    have hd2 : 2 * d 2 ≤ (countGe b' 2 : ℤ) - 2 := by
      dsimp only [d, α, β]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have t := h123 2 (by decide); rw [hu2.1, hu2.2, hx1] at t
      have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hs_pos ha_fit
      change countGe b' 2 ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (2 - 1) at hiso
      simp only [show (2 - 1 : ℕ) = 1 by rfl] at hiso
      omega
    have hdh_K : ∀ h ∈ K₁, 3 * d h ≤ 1 - (countGe b' 2 : ℤ) := fun h hh => by
      have hf := Finset.mem_filter.mp hh
      have hh3 := (Finset.mem_Icc.mp hf.1).1; have hhD := (Finset.mem_Icc.mp hf.1).2
      dsimp only [d, α, β]; simp only [show h ≠ 1 by omega, show h ≠ 2 by omega, ↓reduceIte]
      have hfle : f h ≤ countGe a' h + b'.length - 1 := by
        by_cases h3 : h = 3
        · subst h3; have t := h123 3 (by decide)
          rw [hf.2.2.1, hy1, show u 3 = 3 by omega] at t; exact t.2.2.2.2.2
        · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
          · rw [hf.2.2.1, hy1, show u h = h by omega] at t1; exact t1.2.2.2.2.2
          · omega
          · omega
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) (by omega) hf.2.2.2 hb_not
      change countGe a' h + b'.length ≤ mb + 1 + tauAB H (h - 1) 0 at hu43; omega
    have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
    set T : Finset ℕ := {1, 2, h1, h2}
    have hT_sub : T ⊆ Finset.Icc 1 D := by
      intro h hh; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨by decide, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h1f.1).1; omega, (Finset.mem_Icc.mp h1f.1).2⟩
      · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2f.1).1; omega, (Finset.mem_Icc.mp h2f.1).2⟩
    have hsumT : ∑ h ∈ T, d h = d 1 + d 2 + d h1 + d h2 := by
      have h13 := (Finset.mem_Icc.mp h1f.1).1; have h23 := (Finset.mem_Icc.mp h2f.1).1
      dsimp only [T]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]; ring
    have hrest_le : ∑ h ∈ Finset.Icc 1 D \ T, d h ≤ 0 := Finset.sum_nonpos (fun h hh => by
      have hhI := (Finset.mem_sdiff.mp hh).1; have hnot := (Finset.mem_sdiff.mp hh).2
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hh3 : 3 ≤ h := by have := (Finset.mem_Icc.mp hhI).1; omega
      by_cases hK' : h ∈ K₁
      · have := hdh_K h hK'; omega
      · have := hnotK1_le h (Finset.mem_Icc.mpr ⟨hh3, (Finset.mem_Icc.mp hhI).2⟩) hK'
        dsimp only [d]; simp only [hnot.1, ↓reduceIte]; omega)
    have hsplit : ∑ h ∈ Finset.Icc 1 D, d h = (∑ h ∈ T, d h) + ∑ h ∈ Finset.Icc 1 D \ T, d h := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT_sub]
    have := hdh_K h1 hh1K; have := hdh_K h2 hh2K; omega
  · -- `K₁.card ≤ 1`: `zero_bstar_mega_bound` at `r = 2`!
    have hmega2 := k0m_mega_r2 ha hb_val hArr hK hK_odd hKs₁ hs hs_pos ht_pos ha_fit hb_not
    change 2 * (b'.length + countGe b' 2) + excessSum a' ≤ 2 * H.edgeSet.ncard + 4 * (w - a'.length) + 5 at hmega2
    have h2X_le : 2 * ∑ h ∈ K₁, countGe a' h ≤ excessSum a' := by
      have hsum_le : ∑ h ∈ K₁, countGe a' h ≤ countGe a' 3 := by
        by_cases hKe : K₁ = ∅
        · rw [hKe]; simp
        · obtain ⟨h0, hh0⟩ := Finset.nonempty_iff_ne_empty.mpr hKe
          have hKeq : K₁ = {h0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hh0, fun h hh => by
            by_contra hne
            have : 2 ≤ K₁.card := by
              calc 2 = ({h0, h} : Finset ℕ).card := by rw [Finset.card_pair (Ne.symm hne)]
                _ ≤ K₁.card := Finset.card_le_card (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact hh0; rwa [Finset.mem_singleton.mp hx'])
            omega⟩
          rw [hKeq, Finset.sum_singleton]
          exact countGe_antitone_nat a' (Finset.mem_Icc.mp (Finset.mem_filter.mp hh0).1).1
      have h32 : countGe a' 3 ≤ countGe a' 2 := countGe_antitone_nat a' (by decide)
      have := k0m_x23_le_excess ha₁ ha'_val ha_le; omega
    have hf1_le : f 1 ≤ a'.length + b'.length - 1 := by
      have t := h123 1 (by decide)
      rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; exact t.2.2.2.2.2
    have hf2_le : f 2 ≤ a'.length + countGe b' 2 - 1 := by
      have t := h123 2 (by decide); rw [hu2.1, hu2.2, hx1] at t; exact t.2.2.2.2.2
    have hsum3D : ∑ h ∈ Finset.Icc 3 D, f h ≤ (∑ h ∈ K₁, countGe a' h) + (D - 2) * (w - 1) := by
      have hpt : ∀ h ∈ Finset.Icc 3 D, f h ≤ (if h ∈ K₁ then countGe a' h else 0) + (w - 1) := fun h hh => by
        by_cases hK' : h ∈ K₁
        · rw [if_pos hK']
          have hf := Finset.mem_filter.mp hK'
          have hh3 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
          have hfle : f h ≤ countGe a' h + b'.length - 1 := by
            by_cases h3 : h = 3
            · subst h3; have t := h123 3 (by decide); rw [hf.2.2.1, hy1, show u 3 = 3 by omega] at t; exact t.2.2.2.2.2
            · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
              · rw [hf.2.2.1, hy1, show u h = h by omega] at t1; exact t1.2.2.2.2.2
              · omega
              · omega
          omega
        · rw [if_neg hK', zero_add]; exact hnotK1_le h hh hK'
      have h1 := Finset.sum_le_sum hpt
      have h2 : ∑ h ∈ Finset.Icc 3 D, (if h ∈ K₁ then countGe a' h else 0) = ∑ h ∈ K₁, countGe a' h := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Nat.card_Icc, smul_eq_mul, show D + 1 - 3 = D - 2 by omega] at h1
      exact h1
    have hsplit : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_all : ∑ h ∈ Finset.Icc 1 D, f h = f 1 + f 2 + ∑ h ∈ Finset.Icc 3 D, f h := by
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
    have hDw : (D - 2) * (w - 1) + (D - 2) + 2 * w = D * w := by
      have h1 : (D - 2) * (w - 1) + (D - 2) = (D - 2) * w := by
        rw [show (D - 2) * (w - 1) + (D - 2) = (D - 2) * ((w - 1) + 1) by rw [Nat.mul_add, mul_one],
          Nat.sub_add_cancel (by omega)]
      have h2 : (D - 2) * w + 2 * w = D * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    omega

private lemma k0m_r2_l02_gt_DCa {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hy2q : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ gap2Q w bstar 2)
    (hbig : w < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (f u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3)
    (hu2 : u 2 = 1 ∧ v 2 = 2)
    (hv_le2 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ v h ∧ v h ≤ 2)
    (huD0 : u D = 0) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hw_eq : K_star.card / 2 = w := by omega
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  have hsum4_le : countGe a' 2 + countGe a' 3 + countGe a' 4 ≤ excessSum a' := by
    have hSa := sum_countGe_drop_eq (W := 0) ha'_val (ha_le _ (List.getElem_mem _))
    simp only [List.drop_zero] at hSa
    by_cases ha3 : a₁ = 3
    · have hx40 : countGe a' 4 = 0 := by
        rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi; have := ha_le a'[i] (List.getElem_mem i.isLt); have := (Finset.mem_filter.mp hi).2; omega
      have := k0m_x23_le_excess ha₁ ha'_val ha_le; omega
    · have hsub : ({1, 2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 1 a₁ := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_Icc]; omega
      have hle := Finset.sum_le_sum_of_subset (f := fun k => countGe a' k) hsub
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton, hx1] at hle
      omega
  let α : ℕ → ℕ := fun h => if 1 ≤ u h then u h - 1 else 0
  let β : ℕ → ℕ := fun h => if 1 ≤ u h then v h - 1 else h - 1
  refine gap2_peel_to_sum_le (by omega) H f α β (fun h hh => by
    have hh2 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    dsimp only [α, β]; split_ifs with hu
    · by_cases h3 : h ≤ 3
      · have := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩); omega
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · omega
        · have := hv_le2 h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩); omega
        · omega
    · omega) ?_
  let δ : ℕ → ℤ := fun h => if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)
  change ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0
  have hx2s : countGe a' 2 ≤ a'.length := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hy2t : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have h1 : δ 1 - w ≤ -1 := by
    dsimp only [δ]; simp only [↓reduceIte]
    have t := h123 1 (by decide); rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
  have h2a : δ 2 - w ≤ (a'.length : ℤ) + countGe b' 2 - 1 - w := by
    dsimp only [δ]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have t := h123 2 (by decide); rw [hu2.1, hu2.2, hx1] at t; omega
  have h2b : δ 2 - w ≤ (w : ℤ) - a'.length + 1 - countGe a' 2 - countGe a' 3 - countGe a' 4 := by
    dsimp only [δ, α, β]; simp only [show (2 : ℕ) ≠ 1 by decide, hu2.1, hu2.2, le_rfl, ↓reduceIte, Nat.sub_self]
    have t := h123 2 (by decide); rw [hu2.1, hu2.2, hx1] at t
    have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hs_pos ha_fit
    change countGe b' 2 ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (2 - 1) at hiso
    omega
  have h3 : δ 3 - w ≤ (countGe a' 2 : ℤ) + countGe b' 2 - 1 - w := by
    have t := h123 3 (by decide)
    have hvl := hv_le2 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    dsimp only [δ, α, β]; simp only [show (3 : ℕ) ≠ 1 by decide, t.1, ↓reduceIte]
    rcases (by omega : v 3 = 1 ∨ v 3 = 2) with hv1 | hv2
    · have hu3 : u 3 = 3 := by omega
      rw [hv1, hu3] at t ⊢; rw [hy1] at t; simp only [Nat.sub_self]
      by_cases hx0 : countGe a' 3 = 0
      · rw [hx0, zero_add] at t; omega
      · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) (by change 1 ≤ countGe a' 3; omega) hb_not
        change countGe a' 3 + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (3 - 1) 0 at hu43; omega
    · have hu3 : u 3 = 2 := by omega
      rw [hv2, hu3] at t; omega
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_m1 : (gap2Q w bstar 2 : ℤ) - (w : ℤ) ≤ -1 := by omega
  have hmid : ∀ h ∈ Finset.Icc 4 (D - 1), δ h - w ≤
      max (-1 : ℤ) (((min (if h = 4 then countGe a' 3 else countGe a' 4) (gap2Q w bstar (h - 1)) + countGe b' 2 - 1 : ℕ) : ℤ) - w) := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp hh).1; have hhD : h ≤ D := le_trans (Finset.mem_Icc.mp hh).2 (Nat.sub_le D 1)
    have hvl := hv_le2 h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
    dsimp only [δ, α, β]; simp only [show h ≠ 1 by omega, ↓reduceIte]
    rcases h4D h (Finset.mem_Icc.mpr ⟨hh4, hhD⟩) with ⟨hu1, _, hv1, _, hsum, hfle⟩ | ⟨_, _, hv0, _, _⟩ | ⟨_, hv1, _, _, hfle⟩
    · simp only [hu1, ↓reduceIte]
      rcases (by omega : v h = 1 ∨ v h = 2) with hve1 | hve2
      · have huh : u h = h := by omega
        rw [hve1, huh] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
        by_cases hx0 : countGe a' h = 0
        · rw [hx0, zero_add] at hfle; exact le_trans (by omega) (le_max_left _ _)
        · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) (by omega) (by change 1 ≤ countGe a' h; omega) hb_not
          change countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 at hu43
          exact le_trans (by omega) (le_max_left _ _)
      · have huh : u h = h - 1 := by omega
        rw [hve2, huh] at hfle ⊢
        have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar (by omega : 2 ≤ h - 1) (by decide : 2 ≤ 2) hs ht
        dsimp only at hq
        have hqh2 : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 2 := gap2Q_anti w bstar (by omega)
        have hqh_m1 : (gap2Q w bstar (h - 1) : ℤ) - (w : ℤ) ≤ -1 := le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr hqh2) _) hq2_m1
        have hfm := le_trans (Int.sub_le_sub_right (Int.sub_le_sub_right (Int.ofNat_le.mpr hfle) _) (w : ℤ)) hq
        refine le_trans hfm (max_le (le_max_left _ _) (max_le ?_ (max_le (le_trans hqh_m1 (le_max_left _ _)) (le_trans hq2_m1 (le_max_left _ _)))))
        have hxa : countGe a' (h - 1) ≤ if h = 4 then countGe a' 3 else countGe a' 4 := by
          split_ifs with h4
          · rw [h4]
          · exact countGe_antitone_nat a' (by omega)
        have hle : min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) + min (countGe b' 2) (gap2Q w bstar 2) ≤
            min (if h = 4 then countGe a' 3 else countGe a' 4) (gap2Q w bstar (h - 1)) + countGe b' 2 :=
          Nat.add_le_add (min_le_min hxa le_rfl) (min_le_left _ _)
        exact le_trans (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hle 1)) w) (le_max_right _ _)
    · omega
    · have : countGe b' (v h) ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' hv1
      exact le_trans (by omega) (le_max_left _ _)
  have hD_bd : δ D - w ≤ (countGe b' 2 : ℤ) - 1 - w ∨ δ D - w ≤ ((w - 2) / 3 : ℤ) - countGe b' 2 := by
    have hvl := hv_le2 D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases h4D D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with ⟨hu1, _, _, _, _, _⟩ | ⟨hu1, _, _, _, _⟩ | ⟨_, _, _, _, hfle⟩
    · omega
    · omega
    · dsimp only [δ]; simp only [show D ≠ 1 by omega, ↓reduceIte]
      rcases (by omega : v D = 1 ∨ v D = 2) with hv1 | hv2
      · right
        have hy2_pos : 1 ≤ countGe b' 2 := by omega
        have h1D := hD_1D_Ca huD0 hv1 hy2_pos
        omega
      · left; rw [hv2] at hfle; omega
  exact gap2_k0_sub2_l02_gt_arith hD hw hb hb7
    (countGe_antitone_nat a' (by decide)) (countGe_antitone_nat a' (by decide))
    hx2s hs (by omega) hy2q hbig δ h1 h2a h2b h3 hmid hD_bd

private lemma k0m_r2_l02_gt_Din {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (_ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hy2q : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ gap2Q w bstar 2)
    (hbig : w < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (f u v : ℕ → ℕ)
    (hf3_22 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hu2 : u 2 = 1 ∧ v 2 = 2)
    (hv_le2 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ v h ∧ v h ≤ 2)
    (huD_pos : 1 ≤ u D) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum a' + 2 * a'.length ≤ K_star.card at ha_fit
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hDin : u D ≤ a₁ ∧ u D + v D = D + 1 ∧ f D ≤ countGe a' (u D) + countGe b' (v D) - 1 := by
    have hvl := hv_le2 D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases h4D D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with t1 | t2 | t3
    · exact ⟨t1.2.1, t1.2.2.2.2.1, t1.2.2.2.2.2⟩
    · omega
    · omega
  have hvlD := hv_le2 D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ha1_eq : a₁ = D - 1 := by omega
  have hb1_eq : b₁ = 3 := by omega
  have hb1 : bstar ≤ 1 := hb3 (by omega)
  have hsum5_le : countGe a' 2 + countGe a' 3 + countGe a' 4 + countGe a' 5 ≤ excessSum a' := by
    have hSa := sum_countGe_drop_eq (W := 0) ha'_val (ha_le _ (List.getElem_mem _))
    simp only [List.drop_zero] at hSa
    by_cases hD5 : D = 5
    · have hx50 : countGe a' 5 = 0 := by
        rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi; have := ha_le a'[i] (List.getElem_mem i.isLt); have := (Finset.mem_filter.mp hi).2; omega
      have hsub : ({1, 2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 1 a₁ := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_Icc]; omega
      have hle := Finset.sum_le_sum_of_subset (f := fun k => countGe a' k) hsub
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton, hx1] at hle
      omega
    · have hsub : ({1, 2, 3, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 a₁ := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_Icc]; omega
      have hle := Finset.sum_le_sum_of_subset (f := fun k => countGe a' k) hsub
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton, hx1] at hle
      omega
  set mb := starPackCap b' K_star.card
  have hmb3 : 3 * mb ≤ 2 * w + 1 + (b'.length - countGe b' 2) := by
    have := starPackCap_3_bound hb'_val K_star.card; omega
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  set y3p := min (countGe b' 3) (gap2Q w bstar 3)
  let α : ℕ → ℕ := fun h => if h = 3 ∧ u 3 = 2 ∧ v 3 = 2 then (bestTau3 H).1 else u h - 1
  let β : ℕ → ℕ := fun h => if h = 3 ∧ u 3 = 2 ∧ v 3 = 2 then (bestTau3 H).2 else v h - 1
  have hall_in : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h ∧ u h + v h = h + 1 ∧ f h ≤ countGe a' (u h) + countGe b' (v h) - 1 := fun h hh => by
    have hhD := (Finset.mem_Icc.mp hh).2
    by_cases h3 : h ≤ 3
    · have t := h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩); exact ⟨t.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
    · have hvl := hv_le2 h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
      rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
      · exact ⟨t1.1, t1.2.2.2.2.1, t1.2.2.2.2.2⟩
      · omega
      · have hEqD : h = D := by omega
        subst hEqD; omega
  refine gap2_peel_to_sum_le (by omega) H f α β (fun h hh => by
    dsimp only [α, β]; split_ifs with h3
    · rw [h3.1]; exact bestTau3_sum H
    · have := hall_in h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
      have hv1 : 1 ≤ v h := by
        by_cases h2 : h = 2
        · rw [h2, hu2.2]; decide
        · exact (hv_le2 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).1
      omega) ?_
  let δ : ℕ → ℤ := fun h => if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)
  change ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0
  have hx2s : countGe a' 2 ≤ a'.length := by rw [← hx1]; exact countGe_antitone_nat a' (by decide)
  have hy2t : countGe b' 2 ≤ b'.length := by rw [← hy1]; exact countGe_antitone_nat b' (by decide)
  have h1 : δ 1 - w ≤ -1 := by
    dsimp only [δ]; simp only [↓reduceIte]
    have t := h123 1 (by decide); rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
  have h2a : δ 2 - w ≤ (a'.length : ℤ) + countGe b' 2 - 1 - w := by
    dsimp only [δ]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have t := h123 2 (by decide); rw [hu2.1, hu2.2, hx1] at t; omega
  have h2b : δ 2 - w ≤ (w : ℤ) - a'.length + 1 - countGe a' 2 - countGe a' 3 - countGe a' 4 := by
    dsimp only [δ, α, β]; simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide, false_and, hu2.1, hu2.2, ↓reduceIte, Nat.sub_self]
    have t := h123 2 (by decide); rw [hu2.1, hu2.2, hx1] at t
    have hiso := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (h := 2) le_rfl hs_pos ha_fit
    change countGe b' 2 ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (2 - 1) at hiso; omega
  have h3_bd : (δ 3 - w ≤ (countGe a' 2 : ℤ) + countGe b' 2 - 1 - w ∧
      δ 3 - w ≤ (countGe a' 2 : ℤ) + countGe b' 2 - 1 - ((y3p - (2 * w + 2 - (2 * a'.length + countGe a' 2 + countGe a' 3 + countGe a' 4)) : ℕ) : ℤ) - w ∧
      (1 ≤ countGe a' 3 → δ 3 - w ≤ (countGe a' 2 : ℤ) + countGe b' 2 - 1 - ((countGe a' 3 + b'.length - mb - 1 : ℕ) : ℤ) - w)) ∨
      (1 ≤ countGe a' 3 ∧ δ 3 - w ≤ (mb : ℤ) - w) ∨
      (countGe a' 2 + countGe b' 2 ≤ b'.length ∧ δ 3 - w ≤ -1) := by
    have t := h123 3 (by decide)
    have hvl := hv_le2 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rcases (by omega : (u 3 = 2 ∧ v 3 = 2) ∨ (u 3 = 3 ∧ v 3 = 1)) with ⟨h3u, h3v⟩ | ⟨h3u, h3v⟩
    · left
      have hbest02 : tauAB H 0 2 ≤ tauAB H (α 3) (β 3) := by dsimp only [α, β]; simp [h3u, h3v, le_bestTau3_02]
      have hbest20 : tauAB H 2 0 ≤ tauAB H (α 3) (β 3) := by dsimp only [α, β]; simp [h3u, h3v, le_bestTau3_20]
      have hiso3 := iso_tau_bound ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hs_pos ha_fit
      change countGe b' 3 ≤ (K_star.card + 1 - (excessSum a' + 2 * a'.length)) + tauAB H 0 (3 - 1) at hiso3
      simp only [show (3 - 1 : ℕ) = 2 by rfl] at hiso3
      rw [h3u, h3v] at t
      dsimp only [δ]; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
      refine ⟨by omega, by omega, fun hx3p => ?_⟩
      have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hx3p hb_not
      change countGe a' 3 + b'.length ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
      simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43; omega
    · have hα3 : α 3 = 2 := by dsimp only [α]; simp [h3u, h3v]
      have hβ3 : β 3 = 0 := by dsimp only [β]; simp [h3u, h3v]
      rw [h3u, h3v, hy1] at t
      dsimp only [δ]; simp only [show (3 : ℕ) ≠ 1 by decide, hα3, hβ3, ↓reduceIte]
      by_cases hx3p : 1 ≤ countGe a' 3
      · right; left; refine ⟨hx3p, ?_⟩
        have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := 3) (by decide) hx3p hb_not
        change countGe a' 3 + b'.length ≤ mb + 1 + tauAB H (3 - 1) 0 at hu43
        simp only [show (3 - 1 : ℕ) = 2 by rfl] at hu43; omega
      · right; right
        have h3lb := hf3_22 (by omega) (by omega)
        omega
  have hq2 := gap2Q_mul_le w bstar 2; have hq3 := gap2Q_mul_le w bstar 3
  have hy2_pos : 1 ≤ countGe b' 2 := by omega
  have hge4 : ∀ h ∈ Finset.Icc 4 D, δ h - w ≤ -1 ∨ δ h - w ≤ (countGe a' (h - 1) : ℤ) + countGe b' 2 - 1 - w ∨
      δ h - w ≤ (countGe a' (h - 2) : ℤ) + y3p - 1 - w := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have ⟨_, hsum, hfle⟩ := hall_in h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
    have hvl := hv_le2 h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩)
    dsimp only [δ, α, β]; simp only [show h ≠ 1 by omega, show h ≠ 3 by omega, false_and, ↓reduceIte]
    rcases (by omega : v h = 1 ∨ v h = 2) with hv1 | hv2
    · left; have huh : u h = h := by omega
      rw [hv1, huh] at hfle ⊢; rw [hy1] at hfle; simp only [Nat.sub_self]
      by_cases hx0 : countGe a' h = 0
      · rw [hx0, zero_add] at hfle; omega
      · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) (by omega) (by change 1 ≤ countGe a' h; omega) hb_not
        change countGe a' h + b'.length ≤ mb + 1 + tauAB H (h - 1) 0 at hu43; omega
    · right; left; have huh : u h = h - 1 := by omega
      rw [hv2, huh] at hfle; omega
  have hD_le : (D = 5 ∧ (δ 5 - w ≤ (countGe a' 4 : ℤ) + countGe b' 2 - 1 - w ∨ δ 5 - w ≤ (countGe a' 3 : ℤ) + y3p - 1 - w)) ∨
      (6 ≤ D ∧ (δ D - w ≤ (countGe a' 5 : ℤ) + countGe b' 2 - 1 - w ∨ δ D - w ≤ (countGe a' 4 : ℤ) + y3p - 1 - w)) := by
    have hvD2 : v D = 2 := by omega
    have huD : u D = D - 1 := by omega
    have hD_raw : δ D - w ≤ (countGe a' (D - 1) : ℤ) + countGe b' 2 - 1 - w := by
      dsimp only [δ]; simp only [show D ≠ 1 by omega, ↓reduceIte]
      rw [huD, hvD2] at hDin; omega
    by_cases hD5 : D = 5
    · left; refine ⟨hD5, Or.inl (by rw [hD5] at hD_raw; exact hD_raw)⟩
    · right; refine ⟨by omega, Or.inl (le_trans hD_raw (by have := countGe_antitone_nat a' (show 5 ≤ D - 1 by omega); omega))⟩
  have h54 : countGe a' 5 ≤ countGe a' 4 := countGe_antitone_nat a' (by decide)
  have h43 : countGe a' 4 ≤ countGe a' 3 := countGe_antitone_nat a' (by decide)
  have h32 : countGe a' 3 ≤ countGe a' 2 := countGe_antitone_nat a' (by decide)
  exact gap2_a2iii_sub2_b1_3_ma1_le hD hw hb1 hx2s hs h32 h43 h54
    (by omega) hy2t ht hy2q (le_trans (min_le_left _ _) (countGe_antitone_nat b' (by decide))) (min_le_right _ _) hmb3
    δ h1 (Or.inl ⟨⟨h2a, h2b⟩, h3_bd⟩)
    (by simpa only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl] using hge4 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    (fun hD6 => by simpa only [show (5 - 1 : ℕ) = 4 by rfl, show (5 - 2 : ℕ) = 3 by rfl] using hge4 5 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩))
    (fun h hh => by
      have hh6 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
      have h5 := countGe_antitone_nat a' (show 5 ≤ h - 1 by omega)
      have h4 := countGe_antitone_nat a' (show 4 ≤ h - 2 by omega)
      have hy3p_q3 : y3p ≤ gap2Q w bstar 3 := min_le_right _ _
      rcases hge4 h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with t1 | t2 | t3
      · exact t1
      · exact le_trans t2 (by omega)
      · exact le_trans t3 (by omega))
    hD_le

private lemma k0m_r1_close {N D w a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (f u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hv_all : ∀ h ∈ Finset.Icc 2 D, v h = 1) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set a' := a.drop (∑ K ∈ Ks₁, K.card / 2)
  set b' := b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  change a'.length ≤ w at hs; change b'.length ≤ w at ht
  change min a'.length b'.length ≤ matchingNum H at hnu
  change K_star.card < excessSum b' + 2 * b'.length at hb_not
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha _ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val _ (by rw [List.length_drop] at ht_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hy1 : countGe b' 1 = b'.length := countGe_one_eq_length hb'_val
  have hmb_lt := starPackCap_lt_of_not_fit hb'_val hb_not
  refine gap2_peel_to_sum_le (by omega) H f (fun h => h - 1) (fun _ => 0) (fun _ _ => by omega)
    (Finset.sum_nonpos (fun h hh => ?_))
  by_cases h1 : h = 1
  · subst h1; simp only [↓reduceIte]
    have t := h123 1 (by decide); rw [show u 1 = 1 by omega, show v 1 = 1 by omega, hx1, hy1] at t; omega
  · simp only [h1, ↓reduceIte]
    have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
    have hhD := (Finset.mem_Icc.mp hh).2
    have hv1 : v h = 1 := hv_all h (Finset.mem_Icc.mpr ⟨hh2, hhD⟩)
    have hcase : (u h = h ∧ f h ≤ countGe a' h + b'.length - 1) ∨ f h ≤ w - 1 := by
      by_cases h3 : h ≤ 3
      · have t := h123 h (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
        have huh : u h = h := by omega
        rw [hv1, huh, hy1] at t; exact Or.inl ⟨huh, t.2.2.2.2.2⟩
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, hhD⟩) with t1 | t2 | t3
        · have huh : u h = h := by omega
          rw [hv1, huh, hy1] at t1; exact Or.inl ⟨huh, t1.2.2.2.2.2⟩
        · omega
        · rw [hv1, hy1] at t3; exact Or.inr (by omega)
    rcases hcase with ⟨_, hfle⟩ | hfw
    · by_cases hx0 : countGe a' h = 0
      · rw [hx0, zero_add] at hfle; omega
      · have hu43 := u43_m_obstruction ha hb_val hArr hK hKs₁ (X := X) (h := h) hh2 (by change 1 ≤ countGe a' h; omega) hb_not
        change countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 at hu43; omega
    · omega

/-- Pure `Finset` classification when `Ma + Mb = D - 1`, `Pa 1 - 1 = Ma`, and `Ma + 1 ≤ 2`. -/
private lemma k0m_sub2_r_le2_classify {D a₁ b₁ : ℕ} (hD : 5 ≤ D) (hb₁ : 3 ≤ b₁)
    (u v : ℕ → ℕ)
    (h12 : u 1 = 1 ∧ v 1 = 1 ∧ u 2 + v 2 = 3 ∧ 1 ≤ u 2 ∧ 1 ≤ v 2)
    (hsum_in : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h → 1 ≤ v h → u h + v h = h + 1)
    (hMa_eq : ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1)).card - 1 =
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k))
    (hMsum : (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1)
    (hr2 : ¬(3 ≤ (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) + 1)) :
    (∀ h ∈ Finset.Icc 2 D, v h = 1) ∨
    (∃ hstar ∈ Finset.Icc 2 D, u hstar = 1 ∧ ∀ h ∈ Finset.Icc 2 D, h ≠ hstar → v h = 1) ∨
    (u 2 = 1 ∧ v 2 = 2 ∧ ∀ h ∈ Finset.Icc 3 D, 1 ≤ v h ∧ v h ≤ 2) := by
  set I := Finset.Icc 1 D
  set A := I.filter (fun h => 1 ≤ u h ∧ u h ≤ 1)
  have h1A : 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨1, h1A⟩
  have hA_le2 : A.card = 2 ∨ A.card = 1 := by
    change A.card - 1 = _ at hMa_eq; omega
  obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b₁)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ)
  set B := I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ0)
  have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
  have hIcard : I.card = D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  rcases hA_le2 with hA_card | hA1
  · have hinter_sub : A ∩ B ⊆ Finset.Icc 1 ℓ0 := fun h hh => by
      have hA := Finset.mem_filter.mp (Finset.mem_inter.mp hh).1
      have hB := Finset.mem_filter.mp (Finset.mem_inter.mp hh).2
      have hsum := hsum_in h hA.1 hA.2.1 hB.2.1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hA.1).1, by omega⟩
    have hunion_sub : A ∪ B ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hAB := (Finset.card_union_add_card_inter A B).symm
    have hMb_val : B.card - ℓ0 = D - 2 := by
      have : A.card - 1 + (B.card - ℓ0) = D - 1 := by
        change _ + (Finset.Icc 1 b₁).sup (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1 at hMsum
        rw [hMb_eq] at hMsum; change A.card - 1 = _ at hMa_eq; omega
      omega
    have hB_card : B.card = (D - 2) + ℓ0 := by omega
    have hunion_le : (A ∪ B).card ≤ D := hIcard ▸ Finset.card_le_card hunion_sub
    have hinter_le : (A ∩ B).card ≤ ℓ0 := by
      calc (A ∩ B).card ≤ (Finset.Icc 1 ℓ0).card := Finset.card_le_card hinter_sub
        _ = ℓ0 := by rw [Nat.card_Icc]; omega
    have hunion_eq : A ∪ B = I := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
    have hinter_eq : A ∩ B = Finset.Icc 1 ℓ0 := Finset.eq_of_subset_of_card_le hinter_sub
      (by rw [Nat.card_Icc]; omega)
    have hℓ0_le2 : ℓ0 ≤ 2 := by
      calc ℓ0 = (Finset.Icc 1 ℓ0).card := by rw [Nat.card_Icc]; omega
        _ = (A ∩ B).card := hinter_eq.symm ▸ rfl
        _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        _ = 2 := hA_card
    rcases (by omega : ℓ0 = 1 ∨ ℓ0 = 2) with hℓ1 | hℓ2
    · right; left
      obtain ⟨hstar, hhstar_e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h1A, hA_card]; decide : 0 < (A.erase 1).card)
      have hhstarA := (Finset.mem_erase.mp hhstar_e).2
      have hne1 : hstar ≠ 1 := (Finset.mem_erase.mp hhstar_e).1
      have hhstar_Icc : hstar ∈ Finset.Icc 2 D := by
        have hI := (Finset.mem_filter.mp hhstarA).1
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hu_hs : u hstar = 1 := by have := (Finset.mem_filter.mp hhstarA).2; omega
      have hA_eq : A = {1, hstar} := (Finset.eq_of_subset_of_card_le (by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1A
        · rwa [Finset.mem_singleton.mp hx']) (by rw [Finset.card_pair hne1.symm, hA_card])).symm
      refine ⟨hstar, hhstar_Icc, hu_hs, fun h hh hne => ?_⟩
      have hhI : h ∈ I := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
      have hnotA : h ∉ A := by rw [hA_eq]; simp [show h ≠ 1 by have := (Finset.mem_Icc.mp hh).1; omega, hne]
      have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
      have := (Finset.mem_filter.mp hB).2; omega
    · right; right
      have hA_eq : A = Finset.Icc 1 2 := (Finset.eq_of_subset_of_card_le (by
        rw [← hℓ2, ← hinter_eq]; exact Finset.inter_subset_left) (by rw [Nat.card_Icc, hA_card])).symm
      have h2A : 2 ∈ A := by rw [hA_eq]; decide
      have hu2 : u 2 = 1 := by have := (Finset.mem_filter.mp h2A).2; omega
      refine ⟨hu2, by omega, fun h hh => ?_⟩
      have hhI : h ∈ I := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
      have hnotA : h ∉ A := by rw [hA_eq, Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
      have := (Finset.mem_filter.mp hB).2; omega
  · left
    have hMb_val : B.card - ℓ0 = D - 1 := by
      have : A.card - 1 + (B.card - ℓ0) = D - 1 := by
        change _ + (Finset.Icc 1 b₁).sup (fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1 at hMsum
        rw [hMb_eq] at hMsum; change A.card - 1 = _ at hMa_eq; omega
      omega
    have hBleD : B.card ≤ D := hIcard ▸ Finset.card_filter_le _ _
    have hℓ0e1 : ℓ0 = 1 := by omega
    have hBeq : B = I := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    intro h hh
    have hB : h ∈ B := hBeq ▸ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
    have := (Finset.mem_filter.mp hB).2; omega

/-! ### 4. Unified Subcase III.2 Dispatcher (`gap2_k0_sub2_close`) -/

/-- **Unified `k = 0` One-Fits Subcase III.2 (`Pa 1 - 1 = Ma`) Closure** (ZERO Bonus!). -/
theorem gap2_k0_sub2_close {N D w a₁ b₁ bstar : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hb3 : min a₁ b₁ = 3 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (ha_le : ∀ x ∈ a.drop (∑ K ∈ Ks₁, K.card / 2), x ≤ a₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (ha_fit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb_not : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (f u v : ℕ → ℕ)
    (hf2_12 : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 2)
    (hf3_22 : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 ≤ f 3)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        f h ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hall : ∀ h ∈ Finset.Icc 1 D, 1 ≤ f h)
    (hD_1D_Ca : u D = 0 → v D = 1 →
      1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 →
      f D ≤ ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length -
        countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2) + (w - 2) / 3)
    (hMa_eq : ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ 1)).card - 1 =
      (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k))
    (hMsum : (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      (Finset.Icc 1 b₁).sup (fun ℓ => ((Finset.Icc 1 D).filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) = D - 1) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  by_cases hr3 : 3 ≤ (Finset.Icc 1 a₁).sup (fun k => ((Finset.Icc 1 D).filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) + 1
  · exact gap2_k0_sub2_mega_close hD ha₁ hb₁ hab ha hb_val hArr hK hK_odd hKs₁ ha_le hs ht hs_pos ht_pos
      ha_fit hb_not f u v h123 h4D hall hMa_eq hMsum hr3
  · have h12 : u 1 = 1 ∧ v 1 = 1 ∧ u 2 + v 2 = 3 ∧ 1 ≤ u 2 ∧ 1 ≤ v 2 := by
      have t1 := h123 1 (by decide); have t2 := h123 2 (by decide); omega
    have hsum_in : ∀ h ∈ Finset.Icc 1 D, 1 ≤ u h → 1 ≤ v h → u h + v h = h + 1 := fun h hh hu hv => by
      by_cases h3 : h ≤ 3
      · exact (h123 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, h3⟩)).2.2.2.2.1
      · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩) with t1 | t2 | t3
        · exact t1.2.2.2.2.1
        · omega
        · omega
    rcases k0m_sub2_r_le2_classify hD hb₁ u v h12 hsum_in hMa_eq hMsum hr3 with hv_all | ⟨hstar, hhstar, hu_hs, hrest⟩ | ⟨hu2, hv2, hv_le2⟩
    · exact k0m_r1_close hD ha hb_val hArr hK hKs₁ hs ht hs_pos ht_pos hnu hb_not f u v h123 h4D hv_all
    · exact gap2_k0_sub2_r2_l01_close hD ha₁ ha hb_val hArr hK hK_odd hKs₁ ha_le hs ht hs_pos ht_pos hnu
        ha_fit hb_not f u v hf2_12 h123 h4D hstar hhstar hu_hs hrest
    · by_cases hygt : gap2Q w bstar 2 < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2
      · exact k0m_r2_l02_ygt hD hw hb ha hb_val hArr hK hK_odd hKs₁ hbstar hs ht hs_pos ht_pos hnu hb_not hygt
          f u v h123 h4D ⟨hu2, hv2⟩ hv_le2
      · push Not at hygt
        by_cases hsum_le : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 +
            countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ w
        · exact k0m_r2_l02_le_w hD ha₁ ha hb_val hArr hK hK_odd hKs₁ ha_le hs ht hs_pos ht_pos hnu
            ha_fit hb_not hsum_le f u v h123 h4D ⟨hu2, hv2⟩ hv_le2
        · push Not at hsum_le
          by_cases huD0 : u D = 0
          · exact k0m_r2_l02_gt_DCa hD hw ha₁ hb hb7 ha hb_val hArr hK hK_odd hKs₁ hbstar ha_le hs ht
              hs_pos ht_pos hnu ha_fit hb_not hygt hsum_le f u v h123 h4D hD_1D_Ca ⟨hu2, hv2⟩ hv_le2 huD0
          · exact k0m_r2_l02_gt_Din hD hw ha₁ hb₁ hab hb3 ha hb_val hArr hK hK_odd hKs₁ ha_le hs ht
              hs_pos ht_pos hnu ha_fit hb_not hygt hsum_le f u v hf3_22 h123 h4D ⟨hu2, hv2⟩ hv_le2 (by omega)

end Erdos561
