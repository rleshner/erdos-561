module

public import Erdos561.Gap2.Core.Gap2LPDual
public import Erdos561.Gap2.Core.Gap2Tools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 0. Small Reusable Helpers -/

private lemma star_sum_eq_excessSum_add_len {b : List ℕ} (hb : ∀ x ∈ b, 1 ≤ x) :
    b.sum = excessSum b + b.length := by
  have h1 : b.sum = ∑ i : Fin b.length, b[i] := by rw [← List.sum_ofFn]; simp
  unfold excessSum
  rw [h1]
  have h2 : ∑ i : Fin b.length, (b[i] - 1) + b.length = ∑ i : Fin b.length, (b[i] - 1 + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
  rw [h2]
  exact Finset.sum_congr rfl (fun i _ => by have := hb b[i] (List.getElem_mem _); omega)

def subGraphK {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) : SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩

private lemma copy_leaf_inj {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
  Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)

private lemma copy_vert_inj {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun _ _ heq =>
  eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2

/-! ### 1. Lemma D: `starPackCap`, Zero-`b*` `U-4.3`, & Standard Lemma 4.3 -/

/-- Exact star-packing capacity `m(b', V)`: maximum `j ≤ b'.length` such that the `j` smallest
stars of `b'` fit vertex-disjointly in `V` vertices (`∑ (b'[i] + 1) ≤ V`). -/
def starPackCap (b' : List ℕ) (V : ℕ) : ℕ :=
  ((Finset.range (b'.length + 1)).filter (fun j => (b'.drop (b'.length - j)).sum + j ≤ V)).sup id

lemma starPackCap_mem_spec (b' : List ℕ) (V : ℕ) :
    starPackCap b' V ≤ b'.length ∧
    (b'.drop (b'.length - starPackCap b' V)).sum + starPackCap b' V ≤ V := by
  set S := (Finset.range (b'.length + 1)).filter (fun j => (b'.drop (b'.length - j)).sum + j ≤ V)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  obtain ⟨m, hmS, hmsup⟩ := Finset.exists_mem_eq_sup S hne id
  have heq : starPackCap b' V = m := hmsup
  rw [heq]
  have hm := Finset.mem_filter.mp hmS
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hm.2⟩

lemma starPackCap_ge_of_le {b' : List ℕ} {V j : ℕ} (hj : j ≤ b'.length)
    (hsum : (b'.drop (b'.length - j)).sum + j ≤ V) :
    j ≤ starPackCap b' V := by
  have hmem : j ∈ (Finset.range (b'.length + 1)).filter (fun k => (b'.drop (b'.length - k)).sum + k ≤ V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hsum⟩
  exact Finset.le_sup (f := id) hmem

lemma starPackCap_lt_of_not_fit {b' : List ℕ} (hb' : IsValidSeq b') {V : ℕ}
    (hnot : V < excessSum b' + 2 * b'.length) :
    starPackCap b' V < b'.length := by
  have ⟨hle, hsum⟩ := starPackCap_mem_spec b' V
  by_contra hge; push Not at hge
  have heq : starPackCap b' V = b'.length := le_antisymm hle hge
  rw [heq, Nat.sub_self, List.drop_zero] at hsum
  have hex : b'.sum = excessSum b' + b'.length := star_sum_eq_excessSum_add_len hb'.2.1
  omega

/-- Every star of size `≥ 2` costs `≥ 3` vertices: `3 * starPackCap b' V ≤ V + (b'.length - countGe b' 2)`. -/
lemma starPackCap_3_bound {b' : List ℕ} (hb' : IsValidSeq b') (V : ℕ) :
    3 * starPackCap b' V ≤ V + (b'.length - countGe b' 2) := by
  set m := starPackCap b' V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec b' V
  set tail := b'.drop (b'.length - m)
  have htlen : tail.length = m := by simp [tail]; omega
  have hge2 : m - (b'.length - countGe b' 2) ≤ countGe tail 2 := by
    have h1 := ns_countGe_drop_antitone hb'.2.2 (b'.length - m) 2
    change countGe tail 2 = countGe b' 2 - (b'.length - m) at h1
    omega
  have htsum : tail.length + countGe tail 2 ≤ tail.sum := by
    have h1 : tail.sum = ∑ i : Fin tail.length, tail[i] := by rw [← List.sum_ofFn]; simp
    have h2 : countGe tail 2 = (Finset.univ.filter (fun i : Fin tail.length => 2 ≤ tail[i])).card :=
      countGe_eq_card_fin tail 2
    rw [h1, h2]
    have hstep : ∀ i : Fin tail.length, 1 + (if 2 ≤ tail[i] then 1 else 0) ≤ tail[i] := fun i => by
      have hpos : 1 ≤ tail[i] := hb'.2.1 _ (List.mem_of_mem_drop (List.getElem_mem _))
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_boole, Nat.cast_id] at hs
    exact hs
  omega

/-- Every star of size `≥ 3` costs `≥ 4` vertices:
`4 * starPackCap b' V ≤ V + 2 * (b'.length - countGe b' 2) + (countGe b' 2 - countGe b' 3)`. -/
lemma starPackCap_4_bound {b' : List ℕ} (hb' : IsValidSeq b') (V : ℕ) :
    4 * starPackCap b' V ≤ V + 2 * (b'.length - countGe b' 2) + (countGe b' 2 - countGe b' 3) := by
  set m := starPackCap b' V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec b' V
  set tail := b'.drop (b'.length - m)
  have htlen : tail.length = m := by simp [tail]; omega
  have hge2 : m - (b'.length - countGe b' 2) ≤ countGe tail 2 := by
    have h1 := ns_countGe_drop_antitone hb'.2.2 (b'.length - m) 2
    change countGe tail 2 = countGe b' 2 - (b'.length - m) at h1; omega
  have hge3 : m - (b'.length - countGe b' 3) ≤ countGe tail 3 := by
    have h1 := ns_countGe_drop_antitone hb'.2.2 (b'.length - m) 3
    change countGe tail 3 = countGe b' 3 - (b'.length - m) at h1; omega
  have htsum : tail.length + countGe tail 2 + countGe tail 3 ≤ tail.sum := by
    have h1 : tail.sum = ∑ i : Fin tail.length, tail[i] := by rw [← List.sum_ofFn]; simp
    have h2 : countGe tail 2 = (Finset.univ.filter (fun i : Fin tail.length => 2 ≤ tail[i])).card :=
      countGe_eq_card_fin tail 2
    have h3 : countGe tail 3 = (Finset.univ.filter (fun i : Fin tail.length => 3 ≤ tail[i])).card :=
      countGe_eq_card_fin tail 3
    rw [h1, h2, h3]
    have hstep : ∀ i : Fin tail.length,
        (1 + (if 2 ≤ tail[i] then 1 else 0)) + (if 3 ≤ tail[i] then 1 else 0) ≤ tail[i] := fun i => by
      have hpos : 1 ≤ tail[i] := hb'.2.1 _ (List.mem_of_mem_drop (List.getElem_mem _))
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_boole, Finset.sum_boole, Nat.cast_id] at hs
    exact hs
  have h32 : countGe b' 3 ≤ countGe b' 2 := by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hi).2; omega⟩)
  have h2len : countGe b' 2 ≤ b'.length := by
    rw [countGe_eq_card_fin]
    simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => 2 ≤ b'[i]))
  omega

/-- **Lemma D1 (Zero-`b*` Upgraded Lemma 4.3 — `U-4.3`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`:
if `K*.card < excessSum b' + 2 * b'.length` and `2 ≤ h`, then
`countGe a' h + b'.length ≤ starPackCap b' K*.card + 1 + tauAB H (h - 1) 0`. -/
theorem u43_m_obstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (ha'_h : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h)
    (hnot : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set m := starPackCap b' K_star.card
  have hb'_pos : 1 ≤ b'.length := by
    by_contra h0; push Not at h0
    have hnil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [b', W₂, Ks₂] at hnil
    rw [hnil] at hnot; simp [excessSum] at hnot
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega)
  have hm_lt : m < b'.length := starPackCap_lt_of_not_fit hb'_val hnot
  by_contra hbig; push Not at hbig
  -- Obtain minimum `U` for `tauAB H (h - 1) 0`, so `Δ(H - U) ≤ h - 1`!
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (h - 1) 0
  have hHU_deg : ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ h - 1 := by
    obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
    intro v
    have hB0 : (deleteVertsEdges H U) \ R₀ = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; intro hadj
      have hpos : 1 ≤ ((deleteVertsEdges H U) \ R₀).degree x := by
        rw [← ((deleteVertsEdges H U) \ R₀).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hadj⟩
      have := hB₀deg x; omega
    have hEq : deleteVertsEdges H U = R₀ := le_antisymm (fun x y hxy => by
      by_contra hn; have : ((deleteVertsEdges H U) \ R₀).Adj x y := ⟨hxy, hn⟩
      rw [hB0] at this; exact this) hR₀le
    rw [hEq]; exact hR₀deg v
  -- Split `U = U_R ⊔ U_B` with `|U_R| ≤ countGe a' h - 1` and `|U_B| ≤ b'.length - 1 - m`.
  set uR := min U.card (countGe a' h - 1)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' h - 1))
  set U_B := U \ U_R
  have hUB_card : U_B.card ≤ b'.length - 1 - m := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
    omega
  -- Color `E(Ks₁) ∪ E_H(U_R) ∪ (H - U)` Red, and `E(Ks₂) ∪ E(X) ∪ E(K*) ∪ E_H(U_B)` Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨
         (H.Adj x y ∧ ((x ∈ U_R ∨ y ∈ U_R) ∨ (x ∉ U ∧ y ∉ U))))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨C, hC, hx, hy⟩ | ⟨hH, hU⟩
        · exact Or.inl ⟨C, hC, hy, hx⟩
        · exact Or.inr ⟨hH.symm, hU.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)⟩⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    -- Red cannot contain `a`: at most `W₁ + |U_R| < countGe a h` stars of size `≥ h`!
    let RK₁ := subGraphK R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hBig_sub : Finset.univ.filter (fun i : Fin a.length => h ≤ a[i]) ⊆ I_K₁ ∪ I_UR := by
      intro i hi
      have hhi : h ≤ a[i] := (Finset.mem_filter.mp hi).2
      by_contra hnot_mem
      have hnotK₁ : i ∉ I_K₁ := fun h1 => hnot_mem (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => hnot_mem (Finset.mem_union_right _ h1)
      -- Every edge of star `i` lies in `deleteVertsEdges H U` (which has `Δ ≤ h - 1`), contradiction!
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H U).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | ⟨hH, hU⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · rcases hU with (hx | hy) | ⟨hx, hy⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
          · exact ⟨hH, hx, hy⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H U).card_neighborFinset_eq_degree] at hcard
      have := hHU_deg (c ⟨i, 0⟩); omega
    have hcg_le : countGe a h ≤ W₁ + U_R.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hBig_sub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hcg_a' : countGe a' h = countGe a h - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ h
    have ha'_h' : 1 ≤ countGe a' h := ha'_h
    have hUR_le : U_R.card ≤ countGe a' h - 1 := hUR_card ▸ Nat.min_le_right _ _
    omega
  · obtain ⟨c⟩ := hblue
    -- Blue cannot contain `b`: stars not touching `Ks₂ ∪ X ∪ U_B` lie WHOLLY in `K*` (zero `b*` loss!),
    -- so there are at most `m` of them, giving `b.length ≤ W₂ + |X| + |U_B| + m < b.length`!
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XUB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXUB_le : I_XUB.card ≤ X.card + U_B.card :=
      le_trans (stars_touching_le_card c (X ∪ U_B)) (Finset.card_union_le X U_B)
    let J := Finset.univ \ (I_K₂ ∪ I_XUB)
    have hJ_in_K : ∀ i ∈ J, ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ K_star := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotXUB : i ∉ I_XUB := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      -- Pick an edge of star `i` incident to `l` (if `l = 0` use leaf `0`; else use `(0, l)`)
      have hedge_in_K : ∀ l' : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l'.succ⟩ ∈ K_star := by
        intro l'
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l')
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · exact h2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXUB
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, Finset.mem_union_left _ hy⟩) hnotXUB
        · -- Edge in `H`: since it's NOT in `R`, it cannot have `x ∈ U_R ∨ y ∈ U_R` nor `x ∉ U ∧ y ∉ U`,
          -- so one endpoint is in `U \ U_R = U_B`!
          by_cases hxU : c ⟨i, 0⟩ ∈ U
          · by_cases hxUR : c ⟨i, 0⟩ ∈ U_R
            · exact absurd ⟨hBadj.1, Or.inr ⟨h5, Or.inl (Or.inl hxUR)⟩⟩ hBadj.2
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨hxU, hxUR⟩)⟩) hnotXUB
          · by_cases hyU : c ⟨i, l'.succ⟩ ∈ U
            · by_cases hyUR : c ⟨i, l'.succ⟩ ∈ U_R
              · exact absurd ⟨hBadj.1, Or.inr ⟨h5, Or.inl (Or.inr hyUR)⟩⟩ hBadj.2
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨hyU, hyUR⟩)⟩) hnotXUB
            · exact absurd ⟨hBadj.1, Or.inr ⟨h5, Or.inr ⟨hxU, hyU⟩⟩⟩ hBadj.2
      by_cases hl0 : l = 0
      · subst hl0; exact (hedge_in_K ⟨0, isValidSeq_pos hb i⟩).1
      · have hpos : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by omega⟩ : Fin b[i]).succ := Fin.ext (by simp; omega)
        rw [hl']; exact (hedge_in_K ⟨l.val - 1, by omega⟩).2
    -- Disjoint stars of `J` inside `K*` give `∑_{i ∈ J} (b[i] + 1) ≤ K*.card`, hence `J.card ≤ m`!
    have hJ_sum_le : ∑ i ∈ J, (b[i] + 1) ≤ K_star.card := by
      let Vstar : Fin b.length → Finset (Fin N) := fun i => Finset.univ.image (fun l : Fin (b[i] + 1) => c ⟨i, l⟩)
      have hVsub : J.biUnion Vstar ⊆ K_star := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hiJ, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l, _, rfl⟩
        exact hJ_in_K i hiJ l
      have hVdisj : (J : Set (Fin b.length)).PairwiseDisjoint Vstar := by
        intro i₁ _ i₂ _ hne
        change Disjoint (Vstar i₁) (Vstar i₂)
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
        exact hne (congrArg Sigma.fst (c.injective heq.symm))
      have hVcard : ∀ i, (Vstar i).card = b[i] + 1 := fun i => by
        dsimp only [Vstar]
        rw [Finset.card_image_of_injective _ (copy_vert_inj c i), Finset.card_univ, Fintype.card_fin]
      calc ∑ i ∈ J, (b[i] + 1) = ∑ i ∈ J, (Vstar i).card := Finset.sum_congr rfl (fun i _ => (hVcard i).symm)
        _ = (J.biUnion Vstar).card := (Finset.card_biUnion hVdisj).symm
        _ ≤ K_star.card := Finset.card_le_card hVsub
    have hJ_le_m : J.card ≤ m := by
      have htail := drop_tail_sum_le_sum_subset hb.2.2 J
      have hJle_b : J.card ≤ b.length := by simpa using Finset.card_le_univ J
      have hb'_len_eq : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
      have hJle_b' : J.card ≤ b'.length := by
        by_contra hgt; push Not at hgt
        have htail_le : (b.drop (b.length - b'.length)).sum + b'.length ≤ (b.drop (b.length - J.card)).sum + J.card := by
          have hsum_le : (b.drop (b.length - b'.length)).sum ≤ (b.drop (b.length - J.card)).sum := by
            have heq : b.drop (b.length - J.card) =
                (b.drop (b.length - J.card)).take ((b.length - b'.length) - (b.length - J.card)) ++
                (b.drop (b.length - J.card)).drop ((b.length - b'.length) - (b.length - J.card)) :=
              (List.take_append_drop _ _).symm
            rw [List.drop_drop, show b.length - J.card + (b.length - b'.length - (b.length - J.card)) = b.length - b'.length by omega] at heq
            rw [heq, List.sum_append]; omega
          omega
        have hb'_eq : b.drop (b.length - b'.length) = b' := by
          change b.drop (b.length - b'.length) = b.drop (W₂ + X.card)
          congr 1; omega
        rw [hb'_eq] at htail_le
        have hsum_b' : b'.sum = excessSum b' + b'.length := star_sum_eq_excessSum_add_len hb'_val.2.1
        have hnot' : K_star.card < excessSum b' + 2 * b'.length := hnot
        have : ∑ i ∈ J, (b[i] + 1) = (∑ i ∈ J, b[i]) + J.card := by rw [Finset.sum_add_distrib]; simp
        omega
      have hdrop_eq : b'.drop (b'.length - J.card) = b.drop (b.length - J.card) := by
        change (b.drop (W₂ + X.card)).drop (b'.length - J.card) = b.drop (b.length - J.card)
        rw [List.drop_drop]; congr 1; omega
      refine starPackCap_ge_of_le hJle_b' ?_
      rw [hdrop_eq]
      have : ∑ i ∈ J, (b[i] + 1) = (∑ i ∈ J, b[i]) + J.card := by rw [Finset.sum_add_distrib]; simp
      omega
    have h1 : (I_K₂ ∪ I_XUB).card ≤ W₂ + X.card + U_B.card := le_trans (Finset.card_union_le _ _) (by omega)
    have h2 : J.card + (I_K₂ ∪ I_XUB).card = b.length := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XUB))
      simpa [J] using this
    have hb'_len : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
    omega

/-- **Lemma D2 (Standard Lemma 4.3 `(u - 1, v - 1)` Obstruction)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`,
`K*.card = 2 * w* + 1`, and `∑ v ∈ K*, (delIntEdgesList G Ks).degree v ≤ b*`:
for any `u ≥ 2, v ≥ 1`, if `gap2Q (K*.card / 2) b* u < countGe a' u`, then
`countGe a' u + countGe b' v ≤ gap2Q (K*.card / 2) b* u + 1 + tauAB H (u - 1) (v - 1)`. -/
theorem lemma43_q_obstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hgt : gap2Q (K_star.card / 2) bstar u < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hb'_v : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤ gap2Q (K_star.card / 2) bstar u + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set q := gap2Q (K_star.card / 2) bstar u
  by_contra hbig; push Not at hbig
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
  set B₀ := deleteVertsEdges H U \ R₀
  -- Split `U = U_R ⊔ U_B` with `|U_R| ≤ countGe a' u - 1 - q` and `|U_B| ≤ countGe b' v - 1`
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' u - 1 - q))
  set U_B := U \ U_R
  have hgt' : q < countGe a' u := hgt
  have hUB_card : U_B.card ≤ countGe b' v - 1 := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; omega
  -- Color `E(Ks₁) ∪ E(K*) ∪ E_H(U_R) ∪ R₀` Red, rest Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
         (H.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)) ∨ R₀.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨C, hC, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hH, hU⟩ | hR
        · exact Or.inl ⟨C, hC, hy, hx⟩
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hH.symm, hU.symm⟩))
        · exact Or.inr (Or.inr (Or.inr hR.symm))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    -- Red cannot contain `a`: stars of size `≥ u` not touching `Ks₁ ∪ U_R` must be centered in `K*`,
    -- and `(u + 1) * |J_K| ≤ |K*| + b*` gives `|J_K| ≤ q`, contradiction!
    let RK₁ := subGraphK R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let J := Big \ (I_K₁ ∪ I_UR)
    -- Every `i ∈ J` has its center in `K*`, and every leaf outside `K*` is an `H`-edge from `c ⟨i, 0⟩ ∈ K*`!
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_star := by
      intro i hi
      have hBig := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      by_contra hnotK
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          R₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | hKst | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKst.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
      have := hR₀deg (c ⟨i, 0⟩); omega
    -- For each `i ∈ J`, partition leaves into `K*` leaves and external leaves (which are edges in `delIntEdgesList G Ks`).
    let V_in : Fin a.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin a.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).image (fun l => c ⟨i, l.succ⟩)
    have hJ_card_bound : (u + 1) * J.card ≤ K_star.card + bstar := by
      have hVin_sub : J.biUnion V_in ⊆ K_star := by
        intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
        rcases Finset.mem_insert.mp hxi with rfl | h2
        · exact hJ_ctr i hiJ
        · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
      have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
        intro i₁ _ i₂ _ hne
        change Disjoint (V_in i₁) (V_in i₂)
        rw [Finset.disjoint_left]; intro x h1 h2
        have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
          rcases Finset.mem_insert.mp hx with rfl | h'
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
        exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
      have hEout_le : ∀ i ∈ J, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
        intro i hiJ
        have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
        have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        refine Finset.card_le_card (fun w hw => ?_)
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | hKst | ⟨hH, _⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKst.2 (Finset.mem_filter.mp hl).2
        · exact (deleteVertsEdges_le _ _) hH
        · exact (deleteVertsEdges_le _ _) ((deleteVertsEdges_le _ _) (hR₀le hR0))
      have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card := by
        rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
      have hsum_out : ∑ i ∈ J, (E_out i).card ≤ bstar := by
        calc ∑ i ∈ J, (E_out i).card
            ≤ ∑ i ∈ J, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
          _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree x := by
              rw [Finset.sum_image (f := fun x => (delIntEdgesList G Ks).degree x) (g := fun i : Fin a.length => c ⟨i, 0⟩)
                (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
          _ ≤ ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x :=
              Finset.sum_le_sum_of_subset (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
          _ ≤ bstar := hbstar
      have hper_star : ∀ i ∈ J, u + 1 ≤ (V_in i).card + (E_out i).card := by
        intro i hiJ
        have hBig := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiJ).1).2
        have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2
          simp [Fin.ext_iff] at h2
        have hVc : (V_in i).card = 1 + ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).card := by
          dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (copy_leaf_inj c i)]
          omega
        have hEc : (E_out i).card = ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).card := by
          dsimp only [E_out]; rw [Finset.card_image_of_injective _ (copy_leaf_inj c i)]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        omega
      calc (u + 1) * J.card = ∑ _i ∈ J, (u + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper_star
        _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K_star.card + bstar := Nat.add_le_add hsum_in hsum_out
    have hJ_le_q : J.card ≤ q := by
      dsimp only [q, gap2Q]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < u + 1)]
      have hKcard : K_star.card ≤ 2 * (K_star.card / 2) + 1 := by omega
      have hcomm : J.card * (u + 1) = (u + 1) * J.card := mul_comm _ _
      omega
    have hBig_le : Big.card ≤ J.card + I_K₁.card + I_UR.card := by
      have h1 : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun i hi => by
        by_cases h : i ∈ I_K₁ ∪ I_UR; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have h3 := Finset.card_union_le I_K₁ I_UR
      omega
    have hBig_eq : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hcg_a' : countGe a' u = countGe a u - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ u
    have hUR_le : U_R.card ≤ countGe a' u - 1 - q := hUR_card ▸ Nat.min_le_right _ _
    omega
  · obtain ⟨c⟩ := hblue
    -- Blue cannot contain `b`: stars of size `≥ v` not touching `Ks₂ ∪ X ∪ U_B` lie in `B₀` (`Δ ≤ v - 1`), impossible!
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XUB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXUB_le : I_XUB.card ≤ X.card + U_B.card :=
      le_trans (stars_touching_le_card c (X ∪ U_B)) (Finset.card_union_le X U_B)
    have hBig_sub : Finset.univ.filter (fun i : Fin b.length => v ≤ b[i]) ⊆ I_K₂ ∪ I_XUB := by
      intro i hi
      have hvi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
      by_contra hnot_mem
      have hnotK₂ : i ∉ I_K₂ := fun h1 => hnot_mem (Finset.mem_union_left _ h1)
      have hnotXUB : i ∉ I_XUB := fun h1 => hnot_mem (Finset.mem_union_right _ h1)
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          B₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · exact absurd ⟨hBadj.1, Or.inr (Or.inl h2)⟩ hBadj.2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXUB
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXUB
        · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hxU => by
            by_cases hxUR : c ⟨i, 0⟩ ∈ U_R
            · exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Or.inl ⟨h5, Or.inl hxUR⟩))⟩
            · exact hnotXUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, hxUR⟩)⟩)
          have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hyU => by
            by_cases hyUR : c ⟨i, l.succ⟩ ∈ U_R
            · exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Or.inl ⟨h5, Or.inr hyUR⟩))⟩
            · exact hnotXUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyU, hyUR⟩)⟩)
          have hnotR0 : ¬ R₀.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun hR0 =>
            hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Or.inr hR0))⟩
          exact ⟨⟨h5, hxNotU, hyNotU⟩, hnotR0⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, B₀.card_neighborFinset_eq_degree] at hc
      have := hB₀deg (c ⟨i, 0⟩); omega
    have hcg_le : countGe b v ≤ W₂ + X.card + U_B.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hBig_sub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hcg_b' : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
    have hbv_pos : 1 ≤ countGe b' v := hb'_v
    omega

/-! ### 2. Lemma E: `ISO-TAU` & Zero-`b*` `MEGA` -/

/-- **`ISO-TAU`**: Under gap split `(K*, Ks₁, Ks₂, X)` with `excessSum a' + 2 * a'.length ≤ K*.card`,
setting `p_a := K*.card + 1 - (excessSum a' + 2 * a'.length)`, for every `h ≥ 2`:
`countGe b' h ≤ p_a + tauAB H 0 (h - 1)`. -/
theorem iso_tau_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hfit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_a := K_star.card + 1 - (excessSum a' + 2 * a'.length)
    countGe b' h ≤ p_a + tauAB H 0 (h - 1) := by
  intro W₁ W₂ a' b' H p_a
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨V_h, hVcol, hVcard⟩ := exists_min_tauAB H 0 (h - 1)
  have hHV_deg : ∀ v : Fin N, (deleteVertsEdges H V_h).degree v ≤ h - 1 := by
    obtain ⟨R₀, _, hR₀deg, hB₀deg⟩ := hVcol
    intro v
    have hR0 : R₀ = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; intro hadj
      have hpos : 1 ≤ R₀.degree x := by
        rw [← R₀.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hadj⟩
      have := hR₀deg x; omega
    subst hR0
    have hsub : (deleteVertsEdges H V_h).neighborFinset v ⊆ (deleteVertsEdges H V_h \ ⊥).neighborFinset v :=
      fun w hw => by rw [mem_neighborFinset, sdiff_adj]; exact ⟨(mem_neighborFinset ..).mp hw, by simp⟩
    calc (deleteVertsEdges H V_h).degree v = ((deleteVertsEdges H V_h).neighborFinset v).card :=
            ((deleteVertsEdges H V_h).card_neighborFinset_eq_degree v).symm
      _ ≤ ((deleteVertsEdges H V_h \ ⊥).neighborFinset v).card := Finset.card_le_card hsub
      _ = (deleteVertsEdges H V_h \ ⊥).degree v := (deleteVertsEdges H V_h \ ⊥).card_neighborFinset_eq_degree v
      _ ≤ h - 1 := hB₀deg v
  -- Pick `U ⊆ K*` of size `min K*.card p_a` (`= p_a` if `1 ≤ a'.length`, else `K*.card`!)
  set u := min K_star.card p_a
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_left K_star.card p_a)
  set K' := K_star \ U
  have hK'card : K'.card = K_star.card - u := by rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  -- Color `E(Ks₁) ∪ E(K')` Red, everything else Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    exfalso
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K')
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K' = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    simp only [hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
    have h' : excessSum a' + 2 * a'.length ≤ K'.card := h
    have ha'_p : 1 ≤ a'.length := ha'_pos
    have hfit' : excessSum a' + 2 * a'.length ≤ K_star.card := hfit
    have hp_leK : p_a ≤ K_star.card := by dsimp only [p_a]; omega
    have hu_eq : u = p_a := min_eq_right hp_leK
    dsimp only [p_a] at hK'card hu_eq
    omega
  · obtain ⟨c⟩ := hblue
    -- Blue contains `b`: every star of `b` of size `≥ h` must touch `Ks₂ ∪ X ∪ U ∪ V_h`!
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_S := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U ∪ V_h)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIS_le : I_S.card ≤ X.card + u + V_h.card := by
      have h1 : I_S.card ≤ (X ∪ U ∪ V_h).card := stars_touching_le_card c (X ∪ U ∪ V_h)
      have h2 := Finset.card_union_le (X ∪ U) V_h
      have h3 := Finset.card_union_le X U
      omega
    have hBig_sub : Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]) ⊆ I_K₂ ∪ I_S := by
      intro i hi
      have hhi : h ≤ b[i] := (Finset.mem_filter.mp hi).2
      by_contra hnot_mem
      have hnotK₂ : i ∉ I_K₂ := fun h1 => hnot_mem (Finset.mem_union_left _ h1)
      have hnotS : i ∉ I_S := fun h1 => hnot_mem (Finset.mem_union_right _ h1)
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H V_h).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hx => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ (Finset.mem_union_right _ hx)⟩)
          have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hy => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ (Finset.mem_union_right _ hy)⟩)
          exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, hxNotU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotU⟩⟩⟩ hBadj.2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩) hnotS
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ (Finset.mem_union_left _ hy)⟩) hnotS
        · have hxNotV : c ⟨i, 0⟩ ∉ V_h := fun hx => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hx⟩)
          have hyNotV : c ⟨i, l.succ⟩ ∉ V_h := fun hy => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hy⟩)
          exact ⟨h5, hxNotV, hyNotV⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H V_h).card_neighborFinset_eq_degree] at hc
      have := hHV_deg (c ⟨i, 0⟩); omega
    have hcg_le : countGe b h ≤ W₂ + X.card + u + V_h.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hBig_sub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hcg_b' : countGe b' h = countGe b h - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) h
    have hu_le : u ≤ p_a := Nat.min_le_right _ _
    omega

set_option maxHeartbeats 400000 in
/-- Helper for Zero-`b*` `MEGA`: if `G \ R` (where `R = E(Ks₁) ∪ (H - U_B)`) contains `starForestL b`,
then `2 * (b'.length - U_B.card) + M_def ≤ K*.card` (and in particular `M_def ≤ K*.card`) with ZERO `b*` loss! -/
private lemma zero_bstar_mega_blue_pack {N : ℕ} {G : SimpleGraph (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b)
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U_B : Finset (Fin N)} {r : ℕ}
    {R : SimpleGraph (Fin N)}
    (hR_def : ∀ x y, R.Adj x y ↔ G.Adj x y ∧
      ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).Adj x y))
    (c : (starForestL b).Copy (G \ R)) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let M_def := ∑ h ∈ Finset.Icc 2 r, (countGe b' h - tauAB H 0 (h - 1))
    2 * (b'.length - U_B.card) + M_def ≤ K_star.card := by
  intro W₂ b' H M_def
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let B := G \ R
  let BK₂ : SimpleGraph (Fin N) :=
    { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
      loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
  let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
  have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
  have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
  let I_rem := Finset.univ \ (I_K₂ ∪ I_X)
  have hIrem_card : b'.length ≤ I_rem.card := by
    have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
    have h2 : I_rem.card + (I_K₂ ∪ I_X).card = b.length := by
      simpa [I_rem] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
    rw [List.length_drop]; omega
  have hIrem_edge : ∀ i ∈ I_rem, ∀ l : Fin b[i],
      (c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star) ∨ H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
    have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun s => b[s]) i l)
    rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
    · exact absurd ((hR_def _ _).mpr ⟨hBadj.1, Or.inl h1⟩) hBadj.2
    · exact Or.inl h2
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
    · rcases h4 with hx | hy
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
    · exact Or.inr h5
  let J_U := I_rem.filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
  let J_K := I_rem \ J_U
  have hJU_le : J_U.card ≤ U_B.card := by
    have hsub : J_U ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    exact le_trans (Finset.card_le_card hsub) (stars_touching_le_card c U_B)
  have hJK_ge : b'.length - U_B.card ≤ J_K.card := by
    have hpart : J_K.card + J_U.card = I_rem.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hJK_in_K : ∀ i ∈ J_K, ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ K_star := by
    intro i hi l
    have hi_rem : i ∈ I_rem := (Finset.mem_sdiff.mp hi).1
    have hnotU : ∀ l' : Fin (b[i] + 1), c ⟨i, l'⟩ ∉ U_B := fun l' hmem =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, l', hmem⟩)
    have hedgeK : ∀ l' : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l'.succ⟩ ∈ K_star := fun l' => by
      rcases hIrem_edge i hi_rem l' with hK2 | hH
      · exact hK2
      · exfalso
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun s => b[s]) i l')
        exact hBadj.2 ((hR_def _ _).mpr ⟨hBadj.1, Or.inr ⟨hH, hnotU 0, hnotU l'.succ⟩⟩)
    by_cases hl0 : l = 0
    · subst hl0; exact (hedgeK ⟨0, isValidSeq_pos hb i⟩).1
    · have hpos : 0 < l.val := Fin.pos_of_ne_zero hl0
      have hl' : l = (⟨l.val - 1, by omega⟩ : Fin b[i]).succ := Fin.ext (by simp; omega)
      rw [hl']; exact (hedgeK ⟨l.val - 1, by omega⟩).2
  let J_U_in := J_U.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let J_U_out := J_U.filter (fun i => c ⟨i, 0⟩ ∉ K_star)
  let e_out : Fin b.length → ℕ := fun i =>
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).card
  let k_in : Fin b.length → ℕ := fun i =>
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).card
  have hke_sum : ∀ i, k_in i + e_out i = b[i] := fun i => by
    dsimp only [k_in, e_out]
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
      (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
  have hH_tau_ge : ∀ h ∈ Finset.Icc 2 r,
      (J_U_out.filter (fun i => h ≤ b[i])).card + (J_U_in.filter (fun i => h ≤ e_out i)).card ≤
        tauAB H 0 (h - 1) := by
    intro h hh
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
    obtain ⟨V_h, hVcol, hVcard⟩ := exists_min_tauAB H 0 (h - 1)
    have hHV_deg : ∀ v : Fin N, (deleteVertsEdges H V_h).degree v ≤ h - 1 := by
      obtain ⟨R₀, _, hR₀deg, hB₀deg⟩ := hVcol
      intro v
      have hR0 : R₀ = ⊥ := by
        ext x y; simp only [bot_adj, iff_false]; intro hadj
        have hpos : 1 ≤ R₀.degree x := by
          rw [← R₀.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hadj⟩
        have := hR₀deg x; omega
      subst hR0
      have hsub : (deleteVertsEdges H V_h).neighborFinset v ⊆ (deleteVertsEdges H V_h \ ⊥).neighborFinset v :=
        fun w hw => by rw [mem_neighborFinset, sdiff_adj]; exact ⟨(mem_neighborFinset ..).mp hw, by simp⟩
      calc (deleteVertsEdges H V_h).degree v = ((deleteVertsEdges H V_h).neighborFinset v).card :=
              ((deleteVertsEdges H V_h).card_neighborFinset_eq_degree v).symm
        _ ≤ ((deleteVertsEdges H V_h \ ⊥).neighborFinset v).card := Finset.card_le_card hsub
        _ = (deleteVertsEdges H V_h \ ⊥).degree v := (deleteVertsEdges H V_h \ ⊥).card_neighborFinset_eq_degree v
        _ ≤ h - 1 := hB₀deg v
    let S_h := J_U_out.filter (fun i => h ≤ b[i]) ∪ J_U_in.filter (fun i => h ≤ e_out i)
    have hdisj_io : Disjoint (J_U_out.filter (fun i => h ≤ b[i])) (J_U_in.filter (fun i => h ≤ e_out i)) :=
      Finset.disjoint_left.mpr (fun i h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
    have hSh_sub : S_h ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ V_h) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnoV; push Not at hnoV
      rcases Finset.mem_union.mp hi with hout | hin
      · have hi_rem : i ∈ I_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hout).1).1).1
        have hnotK : c ⟨i, 0⟩ ∉ K_star := (Finset.mem_filter.mp (Finset.mem_filter.mp hout).1).2
        have hbi : h ≤ b[i] := (Finset.mem_filter.mp hout).2
        have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            (deleteVertsEdges H V_h).neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          rcases hIrem_edge i hi_rem l with hK2 | hH
          · exact absurd hK2.1 hnotK
          · exact ⟨hH, hnoV 0, hnoV l.succ⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
            Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H V_h).card_neighborFinset_eq_degree] at hc
        have := hHV_deg (c ⟨i, 0⟩); omega
      · have hi_rem : i ∈ I_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hin).1).1).1
        have hei : h ≤ e_out i := (Finset.mem_filter.mp hin).2
        have hsub : ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).image (fun l => c ⟨i, l.succ⟩) ⊆
            (deleteVertsEdges H V_h).neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          rw [mem_neighborFinset]
          rcases hIrem_edge i hi_rem l with hK2 | hH
          · exact absurd hK2.2 (Finset.mem_filter.mp hl).2
          · exact ⟨hH, hnoV 0, hnoV l.succ⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
            (deleteVertsEdges H V_h).card_neighborFinset_eq_degree] at hc
        have := hHV_deg (c ⟨i, 0⟩); dsimp only [e_out] at hei; omega
    calc (J_U_out.filter (fun i => h ≤ b[i])).card + (J_U_in.filter (fun i => h ≤ e_out i)).card
        = S_h.card := (Finset.card_union_of_disjoint hdisj_io).symm
      _ ≤ V_h.card := le_trans (Finset.card_le_card hSh_sub) (stars_touching_le_card c V_h)
      _ = tauAB H 0 (h - 1) := hVcard
  have hMdef_le : M_def ≤ (∑ i ∈ J_K, (b[i] - 1)) + ∑ i ∈ J_U_in, k_in i := by
    have hper_h : ∀ h ∈ Finset.Icc 2 r,
        countGe b' h - tauAB H 0 (h - 1) ≤
          (J_K.filter (fun i => h ≤ b[i])).card + (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card := by
      intro h hh
      have hcg : countGe b' h ≤ (I_rem.filter (fun i => h ≤ b[i])).card :=
        countGe_drop_le_subset_filter hb.2.2 (by rw [← List.length_drop]; exact hIrem_card) h
      have hpart1 : (I_rem.filter (fun i => h ≤ b[i])).card =
          (J_K.filter (fun i => h ≤ b[i])).card + (J_U.filter (fun i => h ≤ b[i])).card := by
        have hU : I_rem.filter (fun i => h ≤ b[i]) = J_K.filter (fun i => h ≤ b[i]) ∪ J_U.filter (fun i => h ≤ b[i]) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hi, hb'⟩
            by_cases hU : i ∈ J_U
            · exact Or.inr ⟨hU, hb'⟩
            · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hi, hU⟩, hb'⟩
          · rintro (⟨hi, hb'⟩ | ⟨hi, hb'⟩)
            · exact ⟨(Finset.mem_sdiff.mp hi).1, hb'⟩
            · exact ⟨(Finset.mem_filter.mp hi).1, hb'⟩
        have hd : Disjoint (J_K.filter (fun i => h ≤ b[i])) (J_U.filter (fun i => h ≤ b[i])) :=
          Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1)
        rw [hU, Finset.card_union_of_disjoint hd]
      have hpart2 : (J_U.filter (fun i => h ≤ b[i])).card =
          (J_U_in.filter (fun i => h ≤ b[i])).card + (J_U_out.filter (fun i => h ≤ b[i])).card := by
        have hU : J_U.filter (fun i => h ≤ b[i]) = J_U_in.filter (fun i => h ≤ b[i]) ∪ J_U_out.filter (fun i => h ≤ b[i]) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hi, hb'⟩
            by_cases hK : c ⟨i, 0⟩ ∈ K_star
            · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hi, hK⟩, hb'⟩
            · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hi, hK⟩, hb'⟩
          · rintro (⟨hi, hb'⟩ | ⟨hi, hb'⟩)
            · exact ⟨(Finset.mem_filter.mp hi).1, hb'⟩
            · exact ⟨(Finset.mem_filter.mp hi).1, hb'⟩
        have hd : Disjoint (J_U_in.filter (fun i => h ≤ b[i])) (J_U_out.filter (fun i => h ≤ b[i])) :=
          Finset.disjoint_left.mpr (fun i h1 h2 =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
        rw [hU, Finset.card_union_of_disjoint hd]
      have hpart3 : (J_U_in.filter (fun i => h ≤ b[i])).card =
          (J_U_in.filter (fun i => h ≤ e_out i)).card + (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card := by
        have hU : J_U_in.filter (fun i => h ≤ b[i]) =
            J_U_in.filter (fun i => h ≤ e_out i) ∪ J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i]) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          have := hke_sum i
          constructor
          · rintro ⟨hi, hb'⟩
            by_cases h1 : h ≤ e_out i
            · exact Or.inl ⟨hi, h1⟩
            · exact Or.inr ⟨hi, by omega, hb'⟩
          · rintro (⟨hi, h1⟩ | ⟨hi, _, hb'⟩)
            · exact ⟨hi, by omega⟩
            · exact ⟨hi, hb'⟩
        have hd : Disjoint (J_U_in.filter (fun i => h ≤ e_out i)) (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])) :=
          Finset.disjoint_left.mpr (fun i h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
        rw [hU, Finset.card_union_of_disjoint hd]
      have htau := hH_tau_ge h hh
      omega
    calc M_def ≤ ∑ h ∈ Finset.Icc 2 r, ((J_K.filter (fun i => h ≤ b[i])).card +
            (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card) := Finset.sum_le_sum hper_h
      _ = (∑ h ∈ Finset.Icc 2 r, (J_K.filter (fun i => h ≤ b[i])).card) +
          (∑ h ∈ Finset.Icc 2 r, (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card) := Finset.sum_add_distrib
      _ ≤ (∑ i ∈ J_K, (b[i] - 1)) + ∑ i ∈ J_U_in, k_in i := by
          refine Nat.add_le_add ?_ ?_
          · simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : (Finset.Icc 2 r).filter (fun h => h ≤ b[i]) ⊆ Finset.Icc 2 b[i] := fun h hh => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨hh.1.1, hh.2⟩
            calc ((Finset.Icc 2 r).filter (fun h => h ≤ b[i])).card ≤ (Finset.Icc 2 b[i]).card := Finset.card_le_card hsub
              _ = b[i] - 1 := by rw [Nat.card_Icc]; omega
          · simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : (Finset.Icc 2 r).filter (fun h => e_out i < h ∧ h ≤ b[i]) ⊆
                Finset.Icc (e_out i + 1) b[i] := fun h hh => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; omega
            calc ((Finset.Icc 2 r).filter (fun h => e_out i < h ∧ h ≤ b[i])).card
                ≤ (Finset.Icc (e_out i + 1) b[i]).card := Finset.card_le_card hsub
              _ = b[i] - e_out i := by rw [Nat.card_Icc]; have := hke_sum i; omega
              _ = k_in i := by have := hke_sum i; omega
  let V_K : Fin b.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩))
  have hdisj_KU : Disjoint J_K J_U_in := Finset.disjoint_left.mpr (fun i h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1)
  have hVsub : (J_K ∪ J_U_in).biUnion V_K ⊆ K_star := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases Finset.mem_insert.mp hxi with rfl | h2
    · rcases Finset.mem_union.mp hi with hiK | hiU
      · exact hJK_in_K i hiK 0
      · exact (Finset.mem_filter.mp hiU).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVdisj : ((J_K ∪ J_U_in : Finset (Fin b.length)) : Set (Fin b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂); rw [Finset.disjoint_left]
    intro x h1 h2
    have hg : ∀ i, x ∈ V_K i → ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
    exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
  have hVcard : ∀ i, (V_K i).card = 1 + k_in i := fun i => by
    have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
    dsimp only [V_K, k_in]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (copy_leaf_inj c i)]
    omega
  have hJK_kin : ∀ i ∈ J_K, k_in i = b[i] := fun i hi => by
    dsimp only [k_in]
    have hall : (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hJK_in_K i hi l.succ
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have htot : (∑ i ∈ J_K, (1 + b[i])) + ∑ i ∈ J_U_in, (1 + k_in i) ≤ K_star.card := by
    calc (∑ i ∈ J_K, (1 + b[i])) + ∑ i ∈ J_U_in, (1 + k_in i)
        = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_U_in, (V_K i).card := by
            congr 1
            · exact Finset.sum_congr rfl (fun i hi => by rw [hVcard i, hJK_kin i hi])
            · exact Finset.sum_congr rfl (fun i _ => (hVcard i).symm)
      _ = ∑ i ∈ J_K ∪ J_U_in, (V_K i).card := (Finset.sum_union hdisj_KU).symm
      _ = ((J_K ∪ J_U_in).biUnion V_K).card := (Finset.card_biUnion hVdisj).symm
      _ ≤ K_star.card := Finset.card_le_card hVsub
  have hJK_2 : 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1) = ∑ i ∈ J_K, (1 + b[i]) := by
    calc 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1)
        = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ i ∈ J_K, (2 + (b[i] - 1)) := Finset.sum_add_distrib.symm
      _ = ∑ i ∈ J_K, (1 + b[i]) := Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos hb i; omega)
  have hJU_le2 : ∑ i ∈ J_U_in, k_in i ≤ ∑ i ∈ J_U_in, (1 + k_in i) :=
    Finset.sum_le_sum (fun _ _ => by omega)
  omega

/-- **Zero-`b*` `MEGA` Core Bound (`Lemma E`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`,
`1 ≤ a'.length`, `1 ≤ b'.length`, `2 ≤ r`, and `K*.card < excessSum b' + 2 * b'.length`:
setting `Sb_r := ∑ h ∈ Finset.Icc 1 r, countGe b' h` and
`M_def := ∑ h ∈ Finset.Icc 2 r, (countGe b' h - tauAB H 0 (h - 1))`:
`2 * Sb_r + 2 * a'.length ≤ 2 * H.edgeSet.ncard + 2 * (K*.card / 2) + M_def + 3`! -/
theorem zero_bstar_mega_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {r : ℕ} (hr : 2 ≤ r)
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hb'_notfit : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Sb_r := ∑ h ∈ Finset.Icc 1 r, countGe b' h
    let M_def := ∑ h ∈ Finset.Icc 2 r, (countGe b' h - tauAB H 0 (h - 1))
    2 * Sb_r + 2 * a'.length ≤ 2 * H.edgeSet.ncard + 2 * (K_star.card / 2) + M_def + 3 := by
  intro W₁ W₂ a' b' H Sb_r M_def
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set m_sum := ∑ h ∈ Finset.Icc 2 r, tauAB H 0 (h - 1)
  have ha'_p : 1 ≤ a'.length := ha'_pos
  have hb'_p : 1 ≤ b'.length := hb'_pos
  have hb'_nf : K_star.card < excessSum b' + 2 * b'.length := hb'_notfit
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha W₁ (by rw [List.length_drop] at ha'_p; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by rw [List.length_drop] at hb'_p; omega)
  have hSb_split : Sb_r = b'.length + ∑ h ∈ Finset.Icc 2 r, countGe b' h := by
    have hI : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [Sb_r]; rw [hI, Finset.sum_insert (by simp)]
    congr 1; rw [countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin b'.length => 1 ≤ b'[i]) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb'_val i
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hSb_le_m : ∑ h ∈ Finset.Icc 2 r, countGe b' h ≤ M_def + m_sum := by
    dsimp only [M_def, m_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun h _ => by omega)
  -- First prove unconditionally that `M_def ≤ K*.card` (by applying `zero_bstar_mega_blue_pack` with `U_B = univ`)!
  have hMdef_le_K : M_def ≤ K_star.card := by
    let R_u : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (deleteVertsEdges H Finset.univ).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R_u (fun _ _ h => h.1) with hred | hblue
    · obtain ⟨c⟩ := hred
      exfalso
      let RK₁ := subGraphK R_u Ks₁
      have hall : (Finset.univ : Finset (Fin a.length)) ⊆
          Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i _
        have hRadj : R_u.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun s => a[s]) i ⟨0, isValidSeq_pos ha i⟩)
        rcases hRadj.2 with hK1 | hU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, isValidSeq_pos ha i⟩, hRadj, hK1⟩
        · exact absurd (Finset.mem_univ _) hU.2.1
      have hle : (Finset.univ : Finset (Fin a.length)).card ≤ W₁ :=
        le_trans (Finset.card_le_card hall) (by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2))
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have ha'_len : a'.length = a.length - W₁ := List.length_drop ..
      omega
    · obtain ⟨c⟩ := hblue
      have hpack : 2 * (b'.length - (Finset.univ : Finset (Fin N)).card) + M_def ≤ K_star.card :=
        zero_bstar_mega_blue_pack hb hK hKs₁ (X := X) (U_B := Finset.univ) (r := r) (R := R_u)
          (fun x y => Iff.rfl) c
      omega
  set j_max := (K_star.card - M_def) / 2
  have hj_le : 2 * j_max + M_def ≤ K_star.card := by dsimp only [j_max]; omega
  -- Case 1: `b'.length ≤ j_max` — close directly via Lemma A + `ν(H) ≥ a'.length`!
  by_cases hq0 : b'.length ≤ j_max
  · have hnu_ge : a'.length ≤ matchingNum H := by
      by_contra hlt; push Not at hlt
      let R0 : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ H.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr R0 (fun _ _ h => h.1) with hred | hblue
      · obtain ⟨c⟩ := hred
        let RK₁ := subGraphK R0 Ks₁
        let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
        have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
        let J := Finset.univ \ I_K₁
        have hJ_card : a'.length ≤ J.card := by
          have h2 : J.card + I_K₁.card = a.length := by
            simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_K₁)
          rw [List.length_drop]; omega
        obtain ⟨ca'⟩ := isContained_drop_of_good_stars ha c W₁ J hJ_card (fun i hi l => by
          have hRadj : R0.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun s => a[s]) i l)
          rcases hRadj.2 with hK1 | hH
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) (Finset.mem_sdiff.mp hi).2
          · exact hH)
        have := length_le_matchingNum_of_copy ha'_val ca'
        omega
      · obtain ⟨c⟩ := hblue
        let B := G \ R0
        let BK₂ : SimpleGraph (Fin N) :=
          { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
            symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
            loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
        let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
        let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
        have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
        have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
        let J := Finset.univ \ (I_K₂ ∪ I_X)
        have hJ_card : b'.length ≤ J.card := by
          have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
          have h2 : J.card + (I_K₂ ∪ I_X).card = b.length := by
            simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
          rw [List.length_drop]; omega
        obtain ⟨cb'⟩ := isContained_drop_of_good_stars (H := inducedOn G K_star) hb c (W₂ + X.card) J hJ_card (fun i hi l => by
          have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
          have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
          have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun s => b[s]) i l)
          rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
          · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
          · exact ⟨h2.1, h2.2, hBadj.1⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
          · rcases h4 with hx | hy
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
          · exact absurd ⟨hBadj.1, Or.inr h5⟩ hBadj.2)
        have h := (red_Kstar_HR_edge_bounds (R := inducedOn G K_star) (H_R := ⊥) (Ks₁ := ∅) (K_star := K_star)
          (fun x y hxy => Or.inr (Or.inl ⟨hxy.1, hxy.2.1⟩)) hb'_val cb').2 (fun v => by simp)
        have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
        have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
        simp only [Finset.sum_empty, List.drop_zero, hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
        omega
    have hpeel := simultaneous_nu_tauAB_peel H r (fun _ => 0) (fun h => h - 1) (fun h _ => by omega)
    omega
  · -- Case 2: `j_max < b'.length`, set `q := b'.length - 1 - j_max` and `q' := min N q`!
    push Not at hq0
    set q := b'.length - 1 - j_max
    set q' := min N q
    obtain ⟨U_B, ds, hUB_card, hds_len, hH_edge, hds_deg, hds_tau⟩ := greedy_maxDeg_peel H q' (Nat.min_le_left N q)
    set H_R := deleteVertsEdges H U_B
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · obtain ⟨c⟩ := hred
      let RK₁ := subGraphK R Ks₁
      let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
      let J_a := Finset.univ \ I_K₁
      have hJa_card : a'.length ≤ J_a.card := by
        have h2 : J_a.card + I_K₁.card = a.length := by
          simpa [J_a] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_K₁)
        rw [List.length_drop]; omega
      obtain ⟨ca'⟩ := isContained_drop_of_good_stars ha c W₁ J_a hJa_card (fun i hi l => by
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun s => a[s]) i l)
        rcases hRadj.2 with hK1 | hHR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) (Finset.mem_sdiff.mp hi).2
        · exact hHR)
      have hnu_HR : a'.length ≤ matchingNum H_R := length_le_matchingNum_of_copy ha'_val ca'
      have hHR_deg_pos : ∃ v : Fin N, 1 ≤ H_R.degree v ∧ v ∉ U_B := by
        have h0 : 0 < a'.length := by omega
        have h1 : 0 < a'[0] := isValidSeq_pos ha'_val ⟨0, h0⟩
        have hadj : H_R.Adj (ca' ⟨⟨0, h0⟩, 0⟩) (ca' ⟨⟨0, h0⟩, (⟨0, h1⟩ : Fin a'[0]).succ⟩) :=
          ca'.toHom.map_rel (starForest_adj_center_leaf (s := a'.length) (n := fun s => a'[s]) ⟨0, h0⟩ ⟨0, h1⟩)
        refine ⟨ca' ⟨⟨0, h0⟩, 0⟩, ?_, hadj.2.1⟩
        rw [← H_R.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hadj⟩
      obtain ⟨v₀, hv₀_deg, hv₀_notU⟩ := hHR_deg_pos
      have hq'_lt_N : q' < N := by
        have : U_B.card < (Finset.univ : Finset (Fin N)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq =>
            hv₀_notU (hEq ▸ Finset.mem_univ v₀)⟩)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      have hq'_eq : q' = q := by dsimp only [q'] at hq'_lt_N ⊢; omega
      have hds_pos : ∀ d ∈ ds, 1 ≤ d := fun d hd => le_trans hv₀_deg (hds_deg d hd v₀)
      have hds_sum_ge : q' + ∑ h ∈ Finset.Icc 2 r, ds.countP (fun d => h ≤ d) ≤ ds.sum := by
        have haux : ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
            L.length + ∑ h ∈ Finset.Icc 2 r, L.countP (fun d => h ≤ d) ≤ L.sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons d L' ihL =>
            intro hpos
            have hd1 : 1 ≤ d := hpos d (List.mem_cons_self ..)
            have hih := ihL (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
            have hcnt : ∑ h ∈ Finset.Icc 2 r, (d :: L').countP (fun x => h ≤ x) =
                (∑ h ∈ Finset.Icc 2 r, if h ≤ d then 1 else 0) + ∑ h ∈ Finset.Icc 2 r, L'.countP (fun x => h ≤ x) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun h _ => ?_)
              rw [List.countP_cons]; by_cases hhd : h ≤ d <;> simp [hhd, add_comm]
            have hbd : ∑ h ∈ Finset.Icc 2 r, (if h ≤ d then 1 else 0) ≤ d - 1 := by
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc 2 r).filter (fun h => h ≤ d) ⊆ Finset.Icc 2 d := fun h hh => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨hh.1.1, hh.2⟩
              calc ((Finset.Icc 2 r).filter (fun h => h ≤ d)).card ≤ (Finset.Icc 2 d).card := Finset.card_le_card hsub
                _ = d - 1 := by rw [Nat.card_Icc]; omega
            simp only [List.length_cons, List.sum_cons]
            omega
        rw [← hds_len]; exact haux ds hds_pos
      have hpeel_HR := simultaneous_nu_tauAB_peel H_R r (fun _ => 0) (fun h => h - 1) (fun h _ => by omega)
      have htau_sum : m_sum ≤ (∑ h ∈ Finset.Icc 2 r, ds.countP (fun d => h ≤ d)) +
          ∑ h ∈ Finset.Icc 2 r, tauAB H_R 0 (h - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun h hh => hds_tau h (Finset.mem_Icc.mp hh).1)
      omega
    · obtain ⟨c⟩ := hblue
      exfalso
      have hpack : 2 * (b'.length - U_B.card) + M_def ≤ K_star.card :=
        zero_bstar_mega_blue_pack hb hK hKs₁ (X := X) (U_B := U_B) (r := r) (R := R)
          (fun x y => Iff.rfl) c
      have hq'le : U_B.card ≤ q := by rw [hUB_card]; exact Nat.min_le_right N q
      dsimp only [j_max, q] at hq0 hq'le
      omega

/-! ### 3. Lemma F (`SP-B`), Lemma G (`SI-B`), & Drop-Arrows -/

/-- **Lemma F (Star-Packing Bound — `SP-B`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `1 ≤ a'.length ≤ K*.card` and `∀ x ∈ b', x ≤ b₁`:
`(b₁ + 1) * (excessSum b' + b'.length) ≤ b₁ * (K*.card + 1 - a'.length) + (b₁ + 1) * H.edgeSet.ncard`. -/
theorem star_packing_spb {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {b₁ : ℕ}
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ha'_leK : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hb₁ : ∀ x ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), x ≤ b₁) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    (b₁ + 1) * (excessSum b' + b'.length) ≤ b₁ * (K_star.card + 1 - a'.length) + (b₁ + 1) * H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have ha'_p : 1 ≤ a'.length := ha'_pos
  have ha'_lK : a'.length ≤ K_star.card := ha'_leK
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show a'.length - 1 ≤ K_star.card by omega)
  set K' := K_star \ U_R
  have hK'card : K'.card = K_star.card + 1 - a'.length := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; omega
  -- Color `E(Ks₁) ∪ E_{K*}(U_R)` Red (at most `W₁ + (a'.length - 1) < a.length` stars!), rest Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_R ∨ y ∈ U_R)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun ⟨hx, hy, hu⟩ => Or.inr ⟨hy, hx, hu.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    exfalso
    let RK₁ : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_UR := by
      intro i _
      by_contra hnot
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, isValidSeq_pos ha i⟩)
      rcases hRadj.2 with hK1 | ⟨_, _, hu⟩
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, isValidSeq_pos ha i⟩, hRadj, hK1⟩))
      · rcases hu with hx | hy
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by have := isValidSeq_pos ha i; omega⟩, hy⟩))
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le I_K₁ I_UR)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have ha'_len : a'.length = a.length - W₁ := List.length_drop ..
    omega
  · obtain ⟨c⟩ := hblue
    -- Blue contains `b`: every star of `b'` lies in `E(K') ∪ E(H)`!
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let J := Finset.univ \ (I_K₂ ∪ I_X)
    have hJ_card : b'.length ≤ J.card := by
      have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J.card + (I_K₂ ∪ I_X).card = b.length := by
        simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
      rw [List.length_drop]; omega
    -- Extract copy `cb'` of `starForestL b'` in `B' := inducedOn G K' ⊔ H`!
    let B' : SimpleGraph (Fin N) :=
      { Adj := fun x y => (G.Adj x y ∧ x ∈ K' ∧ y ∈ K') ∨ H.Adj x y
        symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1.symm, h3, h2⟩) (fun h => Or.inr h.symm)⟩
        loopless := ⟨fun x h => h.elim (fun ⟨h1, _⟩ => G.loopless.irrefl x h1) (fun h => H.loopless.irrefl x h)⟩ }
    have hJ_in_B' : ∀ i ∈ J, ∀ l : Fin b[i], B'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · have hxNotUR : c ⟨i, 0⟩ ∉ U_R := fun hx => hBadj.2 ⟨hBadj.1, Or.inr ⟨h2.1, h2.2, Or.inl hx⟩⟩
        have hyNotUR : c ⟨i, l.succ⟩ ∉ U_R := fun hy => hBadj.2 ⟨hBadj.1, Or.inr ⟨h2.1, h2.2, Or.inr hy⟩⟩
        exact Or.inl ⟨hBadj.1, Finset.mem_sdiff.mpr ⟨h2.1, hxNotUR⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotUR⟩⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
      · exact Or.inr h5
    obtain ⟨cb'⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card) J hJ_card hJ_in_B'
    by_cases hb'0 : b'.length = 0
    · have hnil : b' = [] := List.eq_nil_of_length_eq_zero hb'0
      rw [hnil]; simp [excessSum]
    · have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by
        dsimp only [b'] at hb'0; rw [List.length_drop] at hb'0; omega)
      -- For each star `i` of `b'`, split its `b'[i]` edges into `e_K(i)` (in `K'`) and `e_H(i)` (in `H`)!
      let eK : Fin b'.length → ℕ := fun i =>
        ((Finset.univ : Finset (Fin b'[i])).filter (fun l => ¬ H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))).card
      let eH : Fin b'.length → ℕ := fun i =>
        ((Finset.univ : Finset (Fin b'[i])).filter (fun l => H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))).card
      let vK : Fin b'.length → Finset (Fin N) := fun i =>
        ((Finset.univ : Finset (Fin (b'[i] + 1))).image (fun l => cb' ⟨i, l⟩)).filter (· ∈ K')
      have hsum_e : ∑ i : Fin b'.length, (eK i + eH i) = excessSum b' + b'.length := by
        have h1 : ∀ i : Fin b'.length, eK i + eH i = b'[i] := fun i => by
          dsimp only [eK, eH]; rw [add_comm]
          simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b'[i])))
            (p := fun l => H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))
        rw [Finset.sum_congr rfl (fun i _ => h1 i)]
        have h2 : ∑ i : Fin b'.length, b'[i] = b'.sum := by rw [← List.sum_ofFn]; simp
        rw [h2]; exact star_sum_eq_excessSum_add_len hb'_val.2.1
      have hsum_eH : ∑ i : Fin b'.length, eH i ≤ H.edgeSet.ncard := by
        let E_i : Fin b'.length → Finset (Sym2 (Fin N)) := fun i =>
          ((Finset.univ : Finset (Fin b'[i])).filter (fun l => H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))).image
            (fun l => s(cb' ⟨i, 0⟩, cb' ⟨i, l.succ⟩))
        have hEsub : Finset.univ.biUnion E_i ⊆ H.edgeFinset := by
          intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
          rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
          exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
        have hEdisj : ((Finset.univ : Finset (Fin b'.length)) : Set (Fin b'.length)).PairwiseDisjoint E_i := by
          intro i₁ _ i₂ _ hne; change Disjoint (E_i i₁) (E_i i₂); rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact hne (congrArg Sigma.fst (cb'.injective h0.symm))
          · exact hne (congrArg Sigma.fst (cb'.injective h0.symm))
        have hEcard : ∀ i, (E_i i).card = eH i := fun i => Finset.card_image_of_injective _ (fun l₁ l₂ heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact copy_leaf_inj cb' i h2
          · have h2 := eq_of_heq (Sigma.ext_iff.mp (cb'.injective h1)).2; simp [Fin.ext_iff] at h2)
        calc ∑ i : Fin b'.length, eH i = ∑ i : Fin b'.length, (E_i i).card := Finset.sum_congr rfl (fun i _ => (hEcard i).symm)
          _ = (Finset.univ.biUnion E_i).card := (Finset.card_biUnion hEdisj).symm
          _ ≤ H.edgeFinset.card := Finset.card_le_card hEsub
          _ = H.edgeSet.ncard := by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      have hsum_vK : ∑ i : Fin b'.length, (vK i).card ≤ K'.card := by
        have hVsub : Finset.univ.biUnion vK ⊆ K' := fun x hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2
        have hVdisj : ((Finset.univ : Finset (Fin b'.length)) : Set (Fin b'.length)).PairwiseDisjoint vK := by
          intro i₁ _ i₂ _ hne; change Disjoint (vK i₁) (vK i₂); rw [Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l₂, _, heq⟩
          exact hne (congrArg Sigma.fst (cb'.injective heq.symm))
        rw [← Finset.card_biUnion hVdisj]; exact Finset.card_le_card hVsub
      have hper_i : ∀ i : Fin b'.length, (b₁ + 1) * eK i ≤ b₁ * (vK i).card := by
        intro i
        by_cases he0 : eK i = 0
        · simp [he0]
        · have he_le : eK i ≤ b₁ := by
            have h1 : eK i ≤ b'[i] := by
              dsimp only [eK]; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin b'[i])) _
            have h2 : b'[i] ≤ b₁ := hb₁ b'[i] (List.getElem_mem _)
            omega
          obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ : Finset (Fin b'[i])).filter (fun l => ¬ H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))).card by
            dsimp only [eK] at he0; omega)
          have h0K' : cb' ⟨i, 0⟩ ∈ K' := by
            have hadj := cb'.toHom.map_rel (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i l₀)
            rcases hadj with ⟨_, hx, _⟩ | hH
            · exact hx
            · exact absurd hH (Finset.mem_filter.mp hl₀).2
          have hsub : insert (cb' ⟨i, 0⟩) (((Finset.univ : Finset (Fin b'[i])).filter (fun l => ¬ H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))).image (fun l => cb' ⟨i, l.succ⟩)) ⊆ vK i := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | h2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0K'⟩
            · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
              have hadj := cb'.toHom.map_rel (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i l)
              have hlK' : cb' ⟨i, l.succ⟩ ∈ K' := by
                rcases hadj with ⟨_, _, hy⟩ | hH
                · exact hy
                · exact absurd hH (Finset.mem_filter.mp hl).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK'⟩
          have hnot0 : cb' ⟨i, 0⟩ ∉ (((Finset.univ : Finset (Fin b'[i])).filter (fun l => ¬ H.Adj (cb' ⟨i, 0⟩) (cb' ⟨i, l.succ⟩))).image (fun l => cb' ⟨i, l.succ⟩)) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            have h2 := eq_of_heq (Sigma.ext_iff.mp (cb'.injective heq)).2; simp [Fin.ext_iff] at h2
          have hvc : eK i + 1 ≤ (vK i).card := by
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (copy_leaf_inj cb' i)] at hc
            dsimp only [eK]; omega
          nlinarith
      have hmul_sum : (b₁ + 1) * ∑ i : Fin b'.length, eK i ≤ b₁ * K'.card := by
        calc (b₁ + 1) * ∑ i : Fin b'.length, eK i
            = ∑ i : Fin b'.length, (b₁ + 1) * eK i := Finset.mul_sum ..
          _ ≤ ∑ i : Fin b'.length, b₁ * (vK i).card := Finset.sum_le_sum (fun i _ => hper_i i)
          _ = b₁ * ∑ i : Fin b'.length, (vK i).card := (Finset.mul_sum ..).symm
          _ ≤ b₁ * K'.card := Nat.mul_le_mul_left b₁ hsum_vK
      rw [Finset.sum_add_distrib] at hsum_e
      have hmul_H : (b₁ + 1) * ∑ i : Fin b'.length, eH i ≤ (b₁ + 1) * H.edgeSet.ncard :=
        Nat.mul_le_mul_left _ hsum_eH
      rw [← hK'card]; nlinarith

/-- **Lemma G (Super-Isolation Bound — `SI-B`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `1 ≤ a'.length` and `excessSum a' + 2 * a'.length ≤ K*.card`,
setting `p_a := K*.card + 1 - (excessSum a' + 2 * a'.length)`:
`excessSum (b'.drop p_a) + (b'.drop p_a).length ≤ H.edgeSet.ncard`. -/
theorem super_isolation_sib {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hfit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_a := K_star.card + 1 - (excessSum a' + 2 * a'.length)
    excessSum (b'.drop p_a) + (b'.drop p_a).length ≤ H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H p_a
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hp_leK : p_a ≤ K_star.card := by dsimp only [p_a, a', W₁] at ha'_pos hfit ⊢; omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hp_leK
  set K' := K_star \ U
  have hK'card : K'.card = K_star.card - p_a := by rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    exfalso
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K')
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K' = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    simp only [hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
    have h' : excessSum a' + 2 * a'.length ≤ K'.card := h
    dsimp only [p_a] at hK'card; omega
  · obtain ⟨c⟩ := hblue
    by_cases hlen0 : (b'.drop p_a).length = 0
    · have hnil : b'.drop p_a = [] := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil]; simp [excessSum]
    · let B := G \ R
      let BK₂ : SimpleGraph (Fin N) :=
        { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
          symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
          loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
      let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      let I_XU := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U)
      have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
      have hIXU_le : I_XU.card ≤ X.card + p_a := by
        calc I_XU.card ≤ (X ∪ U).card := stars_touching_le_card c (X ∪ U)
          _ ≤ X.card + U.card := Finset.card_union_le X U
          _ = X.card + p_a := by rw [hUcard]
      let J := Finset.univ \ (I_K₂ ∪ I_XU)
      have hJ_card : (b.drop (W₂ + X.card + p_a)).length ≤ J.card := by
        have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + p_a := le_trans (Finset.card_union_le _ _) (by omega)
        have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
          simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
        rw [List.length_drop]; omega
      have hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        intro i hi l
        have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
        have hnotXU : i ∉ I_XU := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hx => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hx⟩)
          have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hy => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hy⟩)
          exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, hxNotU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotU⟩⟩⟩ hBadj.2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXU
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXU
        · exact h5
      obtain ⟨cb''⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card + p_a) J hJ_card hJ_in_H
      have hdrop_eq : b'.drop p_a = b.drop (W₂ + X.card + p_a) := by dsimp only [b']; rw [List.drop_drop]
      rw [hdrop_eq] at hlen0 ⊢
      have hb''_val : IsValidSeq (b.drop (W₂ + X.card + p_a)) :=
        isValidSeq_drop hb (W₂ + X.card + p_a) (by rw [List.length_drop] at hlen0; omega)
      have h1 := starForestL_edgeCount hb''_val
      have h2 : (starForestL (b.drop (W₂ + X.card + p_a))).edgeSet.ncard ≤ H.edgeSet.ncard := by
        rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        let mapE : Sym2 _ → Sym2 (Fin N) := Sym2.map cb''
        have hinj : Function.Injective mapE := Sym2.map.injective cb''.injective
        have hsub : (starForestL (b.drop (W₂ + X.card + p_a))).edgeFinset.image mapE ⊆ H.edgeFinset := by
          intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ u v => rw [SimpleGraph.mem_edgeFinset] at he' ⊢; exact cb''.toHom.map_rel he'
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj] at hc
      omega

/-- **Drop-Arrows Helper**: If `Ks₁ ⊆ Ks.toFinset`, `Ks₂ = Ks.toFinset \ Ks₁`,
`H = deleteVertsEdges (delIntEdgesList G Ks) X`, and `G → (starForestL a, starForestL b)`, then
`Arrows H (starForestL (a.drop W₁)) (starForestL (b.drop (W₂ + X.card)))`! -/
theorem arrows_drop_of_disj_split {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset)
    {X : Finset (Fin N)} :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ Ks.toFinset \ Ks₁, K.card / 2
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    Arrows H (starForestL (a.drop W₁)) (starForestL (b.drop (W₂ + X.card))) := by
  intro W₁ W₂ H R_H hRH_le
  set Ks₂ := Ks.toFinset \ Ks₁
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ R_H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    left
    let RK₁ : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    let J := Finset.univ \ I_K₁
    have hJ_card : (a.drop W₁).length ≤ J.card := by
      have h2 : J.card + I_K₁.card = a.length := by
        simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_K₁)
      rw [List.length_drop]; omega
    exact isContained_drop_of_good_stars ha c W₁ J hJ_card (fun i hi l => by
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hRadj.2 with hK1 | hRH
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) (Finset.mem_sdiff.mp hi).2
      · exact hRH)
  · obtain ⟨c⟩ := hblue
    right
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let J := Finset.univ \ (I_K₂ ∪ I_X)
    have hJ_card : (b.drop (W₂ + X.card)).length ≤ J.card := by
      have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J.card + (I_K₂ ∪ I_X).card = b.length := by
        simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
      rw [List.length_drop]; omega
    exact isContained_drop_of_good_stars hb c (W₂ + X.card) J hJ_card (fun i hi l => by
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hH : H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        by_cases hex : ∃ K ∈ Ks, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K
        · obtain ⟨K, hKmem, hx, hy⟩ := hex
          by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hBadj.1, Or.inl ⟨K, h1, hx, hy⟩⟩ hBadj.2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, K,
              Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKmem, h1⟩, hx, hy⟩) hnotK₂
        · push Not at hex
          have hxNotX : c ⟨i, 0⟩ ∉ X := fun hx => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
          have hyNotX : c ⟨i, l.succ⟩ ∉ X := fun hy => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩)
          exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hK ⟨hx, hy⟩ => hex K hK hx hy⟩, hxNotX, hyNotX⟩
      exact ⟨hH, fun hRH => hBadj.2 ⟨hBadj.1, Or.inr hRH⟩⟩)

end Erdos561
