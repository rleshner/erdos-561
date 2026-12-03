module

public import Erdos561.Gap2.Core.Gap2LPDual
public import Erdos561.Gap2.Core.Gap2Tools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Linear Domination Bounds from `weighted_finset_domination` (`9 ≤ D`) -/

private lemma domNumOn_linear_of_pow {N D m c_m c_all c_bdry : ℕ}
    {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) (hm : 2 ≤ m) (hb_le : bdryDef G D K ≤ D)
    (hcm : 1000 ≤ c_m * m)
    (h1 : (m - 1) ^ (D + 1) * 1000 ≤ c_all * m ^ (D + 1))
    (h2 : (m - 1) ^ (D - bdryDef G D K + 1) * 1000 ≤ c_bdry * m ^ (D - bdryDef G D K + 1)) :
    let w := K.card / 2
    let b := bdryDef G D K
    1000 * domNumOn G K ≤ (2 * w + 1) * (c_m + c_all) + c_bdry * b := by
  intro w b
  have hcard : K.card = 2 * w + 1 := by have := oddDegDComp_card_eq hK; omega
  have hdeg : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have h1' : degIn G K v ≤ G.degree v := by
      rw [degIn_eq_card_nbrIn, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun u hu => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hu).2)
    have := hK.hdeg_G v hv; omega
  have hwf := weighted_finset_domination G K hdeg (a := 1) (m := m) le_rfl (by omega)
  let K_bdry := K.filter (fun v => degIn G K v < D)
  let K_full := K.filter (fun v => ¬ degIn G K v < D)
  have hKb_card : K_bdry.card ≤ b := by
    calc K_bdry.card = ∑ _v ∈ K_bdry, 1 := by simp
      _ ≤ ∑ v ∈ K_bdry, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => by
          have := (Finset.mem_filter.mp hv).2; omega)
      _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = b := rfl
  have hsum_split : ∑ v ∈ K, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) =
      (∑ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) +
      (∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) :=
    (Finset.sum_filter_add_sum_filter_not K (fun v => degIn G K v < D) _).symm
  have hfull_le : ∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) ≤
      K.card * (m - 1) ^ (D + 1) := by
    have heq : ∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) =
        K_full.card * (m - 1) ^ (D + 1) := by
      calc ∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)
          = ∑ _v ∈ K_full, (m - 1) ^ (D + 1) := Finset.sum_congr rfl (fun v hv => by
              have hle := hdeg v (Finset.mem_filter.mp hv).1
              have hge := (Finset.mem_filter.mp hv).2
              have hEq : degIn G K v = D := by omega
              rw [hEq, Nat.sub_self, pow_zero, mul_one])
        _ = K_full.card * (m - 1) ^ (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
    rw [heq]; exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hbdry_le : ∑ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) ≤
      b * ((m - 1) ^ (D - b + 1) * m ^ b) := by
    have hper : ∀ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) ≤
        (m - 1) ^ (D - b + 1) * m ^ b := fun v hv => by
      have hvK := (Finset.mem_filter.mp hv).1
      have hdv_le := hdeg v hvK
      have hdef_v : D - degIn G K v ≤ b :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
      have hdv_ge : D - b ≤ degIn G K v := by omega
      have h1_eq : (m - 1) ^ (degIn G K v + 1) = (m - 1) ^ (D - b + 1) * (m - 1) ^ (degIn G K v - (D - b)) := by
        rw [← pow_add]; congr 1; omega
      have h2_eq : m ^ b = m ^ (degIn G K v - (D - b)) * m ^ (D - degIn G K v) := by
        rw [← pow_add]; congr 1; omega
      rw [h1_eq, h2_eq, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    calc ∑ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)
        ≤ ∑ _v ∈ K_bdry, ((m - 1) ^ (D - b + 1) * m ^ b) := Finset.sum_le_sum hper
      _ = K_bdry.card * ((m - 1) ^ (D - b + 1) * m ^ b) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ b * ((m - 1) ^ (D - b + 1) * m ^ b) := Nat.mul_le_mul_right _ hKb_card
  have hm_pos : 0 < m ^ (D + 1) := pow_pos (by omega) _
  have hterm1 : 1000 * (K.card * 1 * m ^ D) ≤ K.card * c_m * m ^ (D + 1) := by
    calc 1000 * (K.card * 1 * m ^ D) = K.card * (1000 * m ^ D) := by ring
      _ ≤ K.card * ((c_m * m) * m ^ D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcm)
      _ = K.card * c_m * m ^ (D + 1) := by rw [pow_succ]; ring
  have hterm2 : 1000 * (K.card * (m - 1) ^ (D + 1)) ≤ K.card * c_all * m ^ (D + 1) := by
    calc 1000 * (K.card * (m - 1) ^ (D + 1)) = K.card * ((m - 1) ^ (D + 1) * 1000) := by ring
      _ ≤ K.card * (c_all * m ^ (D + 1)) := Nat.mul_le_mul_left _ h1
      _ = K.card * c_all * m ^ (D + 1) := by ring
  have hterm3 : 1000 * (b * ((m - 1) ^ (D - b + 1) * m ^ b)) ≤ (c_bdry * b) * m ^ (D + 1) := by
    have hexp : D - b + 1 + b = D + 1 := by omega
    calc 1000 * (b * ((m - 1) ^ (D - b + 1) * m ^ b))
        = b * (((m - 1) ^ (D - b + 1) * 1000) * m ^ b) := by ring
      _ ≤ b * ((c_bdry * m ^ (D - b + 1)) * m ^ b) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = (c_bdry * b) * (m ^ (D - b + 1) * m ^ b) := by ring
      _ = (c_bdry * b) * m ^ (D + 1) := by rw [← pow_add, hexp]
  have htot : (1000 * domNumOn G K) * m ^ (D + 1) ≤
      ((2 * w + 1) * (c_m + c_all) + c_bdry * b) * m ^ (D + 1) := by
    have hmul : 1000 * (domNumOn G K * m ^ (D + 1)) ≤
        1000 * (K.card * 1 * m ^ D) +
        1000 * (b * ((m - 1) ^ (D - b + 1) * m ^ b)) +
        1000 * (K.card * (m - 1) ^ (D + 1)) := by
      rw [hsum_split] at hwf; omega
    calc (1000 * domNumOn G K) * m ^ (D + 1)
        = 1000 * (domNumOn G K * m ^ (D + 1)) := by ring
      _ ≤ K.card * c_m * m ^ (D + 1) + (c_bdry * b) * m ^ (D + 1) + K.card * c_all * m ^ (D + 1) := by omega
      _ = ((2 * w + 1) * (c_m + c_all) + c_bdry * b) * m ^ (D + 1) := by rw [hcard]; ring
  exact Nat.le_of_mul_le_mul_right htot hm_pos

private lemma pow_ratio_mono {m k₁ k₂ c : ℕ} (hm : 2 ≤ m) (hle : k₁ ≤ k₂)
    (hbase : (m - 1) ^ k₁ * 1000 ≤ c * m ^ k₁) :
    (m - 1) ^ k₂ * 1000 ≤ c * m ^ k₂ := by
  have hsplit : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hsplit, pow_add, pow_add]
  calc (m - 1) ^ k₁ * (m - 1) ^ (k₂ - k₁) * 1000
      = ((m - 1) ^ k₁ * 1000) * (m - 1) ^ (k₂ - k₁) := by ring
    _ ≤ (c * m ^ k₁) * m ^ (k₂ - k₁) :=
          Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by omega) _)
    _ = c * (m ^ k₁ * m ^ (k₂ - k₁)) := by ring

/-- Exact 8-band domination bounds for `OddDegDComp G D K` with `3 * bdryDef G D K ≤ D - 1`
(and `bdryDef G D K ≤ 1` when `D ≤ 7`). -/
theorem domNumOn_oddDegDComp_bands {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) (hb : 3 * bdryDef G D K ≤ D - 1) (hb7 : D ≤ 7 → bdryDef G D K ≤ 1) :
    let w := K.card / 2
    let b := bdryDef G D K
    (7 ≤ D → domNumOn G K + gap2Q w b D ≤ w) ∧
    (7 ≤ D → 1000 * domNumOn G K ≤ 702 * w + 351 + 134 * b) ∧
    (8 ≤ D → 1000 * domNumOn G K ≤ 652 * w + 326 + 134 * b) ∧
    (9 ≤ D → 1000 * domNumOn G K ≤ 614 * w + 307 + 140 * b) ∧
    (10 ≤ D → 1000 * domNumOn G K ≤ 572 * w + 286 + 170 * b) ∧
    (12 ≤ D → 1000 * domNumOn G K ≤ 510 * w + 255 + 140 * b) ∧
    (14 ≤ D → 1000 * domNumOn G K ≤ 464 * w + 232 + 135 * b) ∧
    (20 ≤ D → 1000 * domNumOn G K ≤ 372 * w + 186 + 136 * b) ∧
    (30 ≤ D → 1000 * domNumOn G K ≤ 278 * w + 139 + 110 * b) := by
  intro w b
  have hb_le : b ≤ D := by omega
  have h7 : 7 ≤ D → 1000 * domNumOn G K ≤ 702 * w + 351 + 134 * b := fun hD => by
    have hb_ge7 : 7 ≤ D - b + 1 := by
      by_cases hle7 : D ≤ 7
      · have := hb7 hle7; omega
      · omega
    have h := domNumOn_linear_of_pow (m := 4) (c_m := 250) (c_all := 101) (c_bdry := 134)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 4) (k₁ := 8) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 4) (k₁ := 7) (by omega) hb_ge7 (by norm_num))
    dsimp only at h; omega
  have h8 : 8 ≤ D → 1000 * domNumOn G K ≤ 652 * w + 326 + 134 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 4) (c_m := 250) (c_all := 76) (c_bdry := 134)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 4) (k₁ := 9) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 4) (k₁ := 7) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h9 : 9 ≤ D → 1000 * domNumOn G K ≤ 614 * w + 307 + 140 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 4) (c_m := 250) (c_all := 57) (c_bdry := 140)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 4) (k₁ := 10) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 4) (k₁ := 7) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have hsum7 : 7 ≤ D → domNumOn G K + gap2Q w b D ≤ w := fun hD => by
    have hw_ge : D ≤ 2 * w := by have := hK.hge; have := oddDegDComp_card_eq hK; omega
    by_cases hD9 : 9 ≤ D
    · have hd := h9 hD9
      have hq : 10 * gap2Q w b D ≤ 2 * w + 1 + b := by
        unfold gap2Q
        have h1 := Nat.mul_le_mul_right ((2 * w + 1 + b) / (D + 1)) (show 10 ≤ D + 1 by omega)
        have h2 := Nat.div_mul_le_self (2 * w + 1 + b) (D + 1)
        linarith
      omega
    · by_cases hD8 : D = 8
      · have hd := h8 (by omega)
        have hb2 : b ≤ 2 := by omega
        have hq : 9 * gap2Q w b D ≤ 2 * w + 1 + b := by
          unfold gap2Q
          have h1 := Nat.mul_le_mul_right ((2 * w + 1 + b) / (D + 1)) (show 9 ≤ D + 1 by omega)
          have h2 := Nat.div_mul_le_self (2 * w + 1 + b) (D + 1)
          linarith
        omega
      · have hd := h7 hD
        have hb1 : b ≤ 1 := hb7 (by omega)
        have hq : 8 * gap2Q w b D ≤ 2 * w + 1 + b := by
          unfold gap2Q
          have h1 := Nat.mul_le_mul_right ((2 * w + 1 + b) / (D + 1)) (show 8 ≤ D + 1 by omega)
          have h2 := Nat.div_mul_le_self (2 * w + 1 + b) (D + 1)
          linarith
        omega
  have h10 : 10 ≤ D → 1000 * domNumOn G K ≤ 572 * w + 286 + 170 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 5) (c_m := 200) (c_all := 86) (c_bdry := 170)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 5) (k₁ := 11) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 5) (k₁ := 8) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h12 : 12 ≤ D → 1000 * domNumOn G K ≤ 510 * w + 255 + 140 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 5) (c_m := 200) (c_all := 55) (c_bdry := 140)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 5) (k₁ := 13) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 5) (k₁ := 9) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h14 : 14 ≤ D → 1000 * domNumOn G K ≤ 464 * w + 232 + 135 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 6) (c_m := 167) (c_all := 65) (c_bdry := 135)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 6) (k₁ := 15) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 6) (k₁ := 11) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h20 : 20 ≤ D → 1000 * domNumOn G K ≤ 372 * w + 186 + 136 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 8) (c_m := 125) (c_all := 61) (c_bdry := 136)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 8) (k₁ := 21) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 8) (k₁ := 15) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h30 : 30 ≤ D → 1000 * domNumOn G K ≤ 278 * w + 139 + 110 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 10) (c_m := 100) (c_all := 39) (c_bdry := 110)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 10) (k₁ := 31) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 10) (k₁ := 21) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  exact ⟨hsum7, h7, h8, h9, h10, h12, h14, h20, h30⟩

/-! ### 2. Domination Layer-`D` Bound for `D ∈ C_b` at `(1, D)` (`9 ≤ D`) -/

/-- Helper: coloring `E(Ks_R) ∪ E(X_R) ∪ ⋃_{K ∈ Ks_dom} E_K(S_K)` Red and the rest Blue
leaves `D`-stars in Blue ONLY inside `X \ X_R` and `Ks \ (Ks_R ∪ Ks_dom)`! -/
private lemma arrows_dom_D_split {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (_hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {X X_R : Finset (Fin N)} (_hXR : X_R ⊆ X)
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {Ks_R Ks_dom : Finset (Finset (Fin N))}
    (hKsR : Ks_R ⊆ Ks.toFinset) (hKsdom : Ks_dom ⊆ Ks.toFinset \ Ks_R) :
    ax.length ≤ (∑ K ∈ Ks_R, K.card / 2) + X_R.card + ∑ K ∈ Ks_dom, domNumOn G K ∨
    countGe bx D ≤ (X \ X_R).card +
      ∑ K ∈ (Ks.toFinset \ Ks_R) \ Ks_dom, gap2Q (K.card / 2) (bdryDef G D K) D := by
  have hex_dom : ∀ K : {K // K ∈ Ks_dom}, ∃ Q : Finset (Fin N), IsDomSet G K.1 Q ∧ Q.card = domNumOn G K.1 :=
    fun K => exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hex_dom
  let S_dom : Finset (Fin N) := Ks_dom.attach.biUnion fQ
  have hSdom_le : S_dom.card ≤ ∑ K ∈ Ks_dom, domNumOn G K := by
    calc S_dom.card ≤ ∑ K ∈ Ks_dom.attach, (fQ K).card := Finset.card_biUnion_le
      _ = ∑ K ∈ Ks_dom.attach, domNumOn G K.1 := Finset.sum_congr rfl (fun K _ => hfQ_card K)
      _ = ∑ K ∈ Ks_dom, domNumOn G K := Finset.sum_attach Ks_dom (fun K => domNumOn G K)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K) ∨
         (x ∈ X_R ∨ y ∈ X_R) ∨
         (∃ K : {K // K ∈ Ks_dom}, x ∈ K.1 ∧ y ∈ K.1 ∧ (x ∈ fQ K ∨ y ∈ fQ K)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hx, hy⟩ | (hx | hy) | ⟨K, hx, hy, hQ⟩
        · exact Or.inl ⟨K, hK, hy, hx⟩
        · exact Or.inr (Or.inl (Or.inr hx))
        · exact Or.inr (Or.inl (Or.inl hy))
        · exact Or.inr (Or.inr ⟨K, hy, hx, hQ.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · left
    obtain ⟨c⟩ := hred
    let RK : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I_K := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin ax[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_S := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ X_R ∪ S_dom)
    have hIK_le : I_K.card ≤ ∑ K ∈ Ks_R, K.card / 2 := by
      convert star_absorb_le_half_sum (R_K := RK) c (fun _ _ h => h.2)
    have hIS_le : I_S.card ≤ X_R.card + S_dom.card :=
      le_trans (stars_touching_le_card c (X_R ∪ S_dom)) (Finset.card_union_le X_R S_dom)
    have hall : (Finset.univ : Finset (Fin ax.length)) ⊆ I_K ∪ I_S := fun i _ => by
      have hpos : 0 < ax[i] := isValidSeq_pos hax i
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) i ⟨0, hpos⟩)
      rcases hRadj.2 with hK | (hx | hy) | ⟨K, _, _, hQ | hQ⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hpos⟩, hRadj, hK⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, Finset.mem_union_left _ hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach _ _, hQ⟩)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach _ _, hQ⟩)⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le I_K I_S)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  · right
    obtain ⟨c⟩ := hblue
    set B := G \ R
    set H := deleteVertsEdges (delIntEdgesList G Ks) X
    set Ks_B := (Ks.toFinset \ Ks_R) \ Ks_dom
    set Big := (Finset.univ : Finset (Fin bx.length)).filter (fun i => D ≤ bx[i])
    set I_XB := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X \ X_R)
    have hIXB_le : I_XB.card ≤ (X \ X_R).card := stars_touching_le_card c (X \ X_R)
    set J := Big \ I_XB
    have hdeg_B_lt : ∀ v : Fin N,
        (∃ K ∈ Ks_R, v ∈ K) ∨ (∃ K ∈ Ks_dom, v ∈ K) ∨ v ∈ X_R → B.degree v ≤ D - 1 := by
      intro v hv
      by_cases hvXR : v ∈ X_R
      · have h0 : B.degree v = 0 := by
          rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu; have hBadj := (mem_neighborFinset ..).mp hu
          exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inl hvXR))⟩
        omega
      · have hex_R : ∃ u : Fin N, R.Adj v u := by
          rcases hv with ⟨K, hK, hvK⟩ | ⟨K, hK, hvK⟩ | hvX
          · have hKl : K ∈ Ks := List.mem_toFinset.mp (hKsR hK)
            have hKb := hbdry_le K hKl
            have hdv : 1 ≤ degIn G K v := by
              have hdef : D - degIn G K v ≤ bdryDef G D K :=
                Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K v).card)
            exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inl ⟨K, hK, hvK, (Finset.mem_filter.mp hu).1⟩⟩
          · have hKl : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hKsdom hK)).1
            have hKb := hbdry_le K hKl
            have hdv : 1 ≤ degIn G K v := by
              have hdef : D - degIn G K v ≤ bdryDef G D K :=
                Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
              omega
            rcases (hfQ_dom ⟨K, hK⟩).2 v hvK with hvQ | ⟨u, huQ, huv⟩
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K v).card)
              exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inr (Or.inr ⟨⟨K, hK⟩, hvK, (Finset.mem_filter.mp hu).1, Or.inl hvQ⟩)⟩
            · exact ⟨u, huv.symm, Or.inr (Or.inr ⟨⟨K, hK⟩, hvK, (hfQ_dom ⟨K, hK⟩).1 huQ, Or.inr huQ⟩)⟩
          · exact absurd hvX hvXR
        obtain ⟨u, huR⟩ := hex_R
        have hGdeg : G.degree v ≤ D := by
          rcases hv with ⟨K, hK, hvK⟩ | ⟨K, hK, hvK⟩ | hvX
          · exact le_of_eq ((hcomp K (List.mem_toFinset.mp (hKsR hK))).hdeg_G v hvK)
          · exact le_of_eq ((hcomp K (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hKsdom hK)).1)).hdeg_G v hvK)
          · exact absurd hvX hvXR
        have hsub : B.neighborFinset v ⊆ (G.neighborFinset v).erase u := by
          intro w hw; have hBadj := (mem_neighborFinset ..).mp hw
          exact Finset.mem_erase.mpr ⟨fun hEq => hBadj.2 (hEq ▸ huR), (mem_neighborFinset ..).mpr hBadj.1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr huR.1),
            B.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
        omega
    have hJ_ctr : ∀ i ∈ J, ∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K := by
      intro i hi
      have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotXB : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X \ X_R := fun l hl =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
      have hdegB : D ≤ B.degree (c ⟨i, 0⟩) := by
        rw [← B.card_neighborFinset_eq_degree]
        have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            B.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
        have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
      by_contra hno; push Not at hno
      have hnotK : ∀ K ∈ Ks, c ⟨i, 0⟩ ∉ K := fun K hK hc0 => by
        have hKf : K ∈ Ks.toFinset := List.mem_toFinset.mpr hK
        by_cases h1 : K ∈ Ks_R
        · have := hdeg_B_lt (c ⟨i, 0⟩) (Or.inl ⟨K, h1, hc0⟩); omega
        · by_cases h2 : K ∈ Ks_dom
          · have := hdeg_B_lt (c ⟨i, 0⟩) (Or.inr (Or.inl ⟨K, h2, hc0⟩)); omega
          · exact hno K (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hKf, h1⟩, h2⟩) hc0
      have hnotX : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X := fun l hl => by
        by_cases hlR : c ⟨i, l⟩ ∈ X_R
        · have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i ⟨0, by omega⟩)
          by_cases hl0 : l = 0
          · subst hl0; exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inl hlR))⟩
          · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
            have hBadj' : B.Adj (c ⟨i, 0⟩) (c ⟨i, l⟩) := by
              have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin bx[i]).succ := Fin.ext (by simp; omega)
              rw [hl']; exact c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i ⟨l.val - 1, by have := l.isLt; omega⟩)
            exact hBadj'.2 ⟨hBadj'.1, Or.inr (Or.inl (Or.inr hlR))⟩
        · exact hnotXB l (Finset.mem_sdiff.mpr ⟨hl, hlR⟩)
      have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          H.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
        exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hK ⟨hc0, _⟩ => hnotK K hK hc0⟩,
               hnotX 0, hnotX l.succ⟩
      have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          H.card_neighborFinset_eq_degree] at hc
      have := hH_deg (c ⟨i, 0⟩); omega
    let J_K : Finset (Fin N) → Finset (Fin bx.length) := fun K => J.filter (fun i => c ⟨i, 0⟩ ∈ K)
    have hJ_sub : J ⊆ Ks_B.biUnion J_K := fun i hi => by
      obtain ⟨K, hK, hmem⟩ := hJ_ctr i hi
      exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, hmem⟩⟩
    have hJK_le : ∀ K ∈ Ks_B, (J_K K).card ≤ gap2Q (K.card / 2) (bdryDef G D K) D := by
      intro K hK
      have hKlist : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hK).1).1
      have hKc := hcomp K hKlist
      have hKcard_eq : K.card = 2 * (K.card / 2) + 1 := by have := oddDegDComp_card_eq hKc; omega
      let V_in : Fin bx.length → Finset (Fin N) := fun i =>
        insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩))
      let E_out : Fin bx.length → Finset (Fin N) := fun i =>
        ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image (fun l => c ⟨i, l.succ⟩)
      have hinj_leaf : ∀ i, Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun i _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
      have hVin_sub : (J_K K).biUnion V_in ⊆ K := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
        rcases Finset.mem_insert.mp hvi with rfl | h2
        · exact (Finset.mem_filter.mp hi).2
        · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
      have hVin_disj : ((J_K K : Finset (Fin bx.length)) : Set (Fin bx.length)).PairwiseDisjoint V_in := by
        intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]
        intro v h1 h2
        have hg : ∀ i, v ∈ V_in i → ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ = v := fun i hv => by
          rcases Finset.mem_insert.mp hv with rfl | h'
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
        exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
      have hEout_le : ∀ i ∈ J_K K, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
        intro i hi
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        refine Finset.card_le_card (fun w hw => ?_)
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        rw [mem_neighborFinset, delIntEdgesList_adj_iff]
        refine ⟨(c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)).1,
          fun C hC ⟨hc0, hcl⟩ => ?_⟩
        have hc0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
        have hnotK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
        have hneKC : K ≠ C := fun hEq => hnotK (hEq ▸ hcl)
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            ∀ A ∈ L, ∀ B' ∈ L, A ≠ B' → Disjoint A B' := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons A' L' ihL =>
            intro hP A hA B' hB' hne'
            rw [List.pairwise_cons] at hP
            rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB' with rfl | hB''
            · exact absurd rfl hne'
            · exact hP.1 B' hB''
            · exact (hP.1 A hA').symm
            · exact ihL hP.2 A hA' B' hB'' hne'
        exact Finset.disjoint_left.mp (haux Ks hdisj K hKlist C hC hneKC) hc0K hc0
      have hsum_in : ∑ i ∈ J_K K, (V_in i).card ≤ K.card := by
        rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
      have hsum_out : ∑ i ∈ J_K K, (E_out i).card ≤ bdryDef G D K := by
        calc ∑ i ∈ J_K K, (E_out i).card
            ≤ ∑ i ∈ J_K K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
          _ = ∑ v ∈ (J_K K).image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree v := by
              rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v) (g := fun i : Fin bx.length => c ⟨i, 0⟩)
                (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
          _ ≤ ∑ v ∈ K, (delIntEdgesList G Ks).degree v :=
              Finset.sum_le_sum_of_subset (fun v hv => by
                rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
          _ ≤ bdryDef G D K := hbdry_deg K hKlist
      have hper : ∀ i ∈ J_K K, D + 1 ≤ (V_in i).card + (E_out i).card := by
        intro i hi
        have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
        have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
        have hVc : (V_in i).card = 1 + ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).card := by
          dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (hinj_leaf i)]; omega
        have hEc : (E_out i).card = ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).card := by
          dsimp only [E_out]; rw [Finset.card_image_of_injective _ (hinj_leaf i)]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin bx[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K)
        rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
      have hmul : (D + 1) * (J_K K).card ≤ K.card + bdryDef G D K := by
        calc (D + 1) * (J_K K).card = ∑ _i ∈ J_K K, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ J_K K, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
          _ = (∑ i ∈ J_K K, (V_in i).card) + ∑ i ∈ J_K K, (E_out i).card := Finset.sum_add_distrib
          _ ≤ K.card + bdryDef G D K := Nat.add_le_add hsum_in hsum_out
      unfold gap2Q
      rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
      have hcomm : (J_K K).card * (D + 1) = (D + 1) * (J_K K).card := mul_comm _ _
      omega
    have hJ_le : J.card ≤ ∑ K ∈ Ks_B, gap2Q (K.card / 2) (bdryDef G D K) D :=
      le_trans (Finset.card_le_card hJ_sub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hJK_le))
    have hBig_sub : Big ⊆ J ∪ I_XB := fun i hi => by
      by_cases h : i ∈ I_XB; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    have hBig_eq : Big.card = countGe bx D := (countGe_eq_card_fin bx D).symm
    have hle := le_trans (Finset.card_le_card hBig_sub) (Finset.card_union_le _ _)
    omega

/-- **Full Domination Layer-`D` Bound (`7 ≤ D`)**:
For `7 ≤ D`, whenever `G → (ax, bx)` (`bx[0] = D`),
`ax.length + countGe bx D - 1 ≤ Δ' + domNumOn G K* + gap2Q w b* D - 1`! -/
theorem shiftFam_k0_D_Cb_dom_bound {N D w : ℕ} (hD : 7 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    (hbxD : 1 ≤ countGe bx D)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    ax.length + countGe bx D - 1 ≤ Δ' + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D - 1 := by
  intro W₁ W₂ Δ'
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hK_mem : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hdom_q : ∀ K ∈ Ks.toFinset, domNumOn G K + gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2 :=
    fun K hKm => (domNumOn_oddDegDComp_bands (hcomp K (List.mem_toFinset.mp hKm))
      (hbdry_le K (List.mem_toFinset.mp hKm)) (hbdry7 K (List.mem_toFinset.mp hKm))).1 hD
  have hdom_pos : 1 ≤ domNumOn G K_star := by
    obtain ⟨Q, hQ, hQc⟩ := exists_min_domSet G K_star
    have hKne : K_star.Nonempty := Finset.card_pos.mp (by have := (hcomp K_star hK).hge; omega)
    obtain ⟨v, hv⟩ := hKne
    rcases hQ.2 v hv with hvQ | ⟨u, huQ, _⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨v, hvQ⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨u, huQ⟩
  have hW1_W2_sum : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := by
    dsimp only [W₁, W₂]; rw [add_comm, Finset.sum_sdiff hKs₁]
  by_cases hgt1 : W₁ + X.card < ax.length
  · have hsplit_dom := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := X) Finset.Subset.rfl hH_deg (Ks_R := Ks₁) (Ks_dom := Ks.toFinset \ Ks₁) hKs₁_sub Finset.Subset.rfl
    have hbx0 : ¬ countGe bx D ≤ (X \ X).card + ∑ K ∈ (Ks.toFinset \ Ks₁) \ (Ks.toFinset \ Ks₁), gap2Q (K.card / 2) (bdryDef G D K) D := by
      simp; omega
    have hax_le : ax.length ≤ W₁ + X.card + ∑ K ∈ Ks.toFinset \ Ks₁, domNumOn G K := hsplit_dom.resolve_right hbx0
    have hsplit_q := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := X) Finset.Subset.rfl hH_deg (Ks_R := Ks₁) (Ks_dom := ∅) hKs₁_sub (Finset.empty_subset _)
    have hax_no : ¬ ax.length ≤ W₁ + X.card + ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by
      simp; omega
    have hbx_le : countGe bx D ≤ ∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D := by
      simpa using hsplit_q.resolve_left hax_no
    have hKs_sdiff : Ks.toFinset \ Ks₁ = insert K_star Ks₂ := by
      ext K; simp only [Ks₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hKf, hnot⟩
        by_cases hEq : K = K_star
        · exact Or.inl hEq
        · exact Or.inr ⟨⟨hEq, hKf⟩, hnot⟩
      · rintro (hEq | ⟨⟨_, hKf⟩, hnot⟩)
        · rw [hEq]; exact ⟨hK_mem, fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ h)⟩
        · exact ⟨hKf, hnot⟩
    have hK_not2 : K_star ∉ Ks₂ := fun h => (Finset.notMem_erase K_star Ks.toFinset) (Finset.mem_sdiff.mp h).1
    have hsum_add : (∑ K ∈ Ks.toFinset \ Ks₁, domNumOn G K) +
        (∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D) ≤
        W₂ + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D := by
      rw [hKs_sdiff, Finset.sum_insert hK_not2, Finset.sum_insert hK_not2, hw_eq]
      have h2 : (∑ K ∈ Ks₂, domNumOn G K) + (∑ K ∈ Ks₂, gap2Q (K.card / 2) (bdryDef G D K) D) ≤ W₂ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun K hK2 => hdom_q K (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1))
      omega
    omega
  · push Not at hgt1
    by_cases hgt2 : W₁ < ax.length
    · have hex_XR : ax.length - W₁ - 1 ≤ X.card := by omega
      obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hex_XR
      have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
        hXR_sub hH_deg (Ks_R := Ks₁) (Ks_dom := ∅) hKs₁_sub (Finset.empty_subset _)
      have hax_no : ¬ ax.length ≤ W₁ + X_R.card + ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by
        simp; omega
      have hbx_le : countGe bx D ≤ (X \ X_R).card + ∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D := by
        simpa using hsplit.resolve_left hax_no
      have hX_sdiff : (X \ X_R).card = X.card - X_R.card := Finset.card_sdiff_of_subset hXR_sub
      have hKs_sdiff : Ks.toFinset \ Ks₁ = insert K_star Ks₂ := by
        ext K; simp only [Ks₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨hKf, hnot⟩
          by_cases hEq : K = K_star; exact Or.inl hEq; exact Or.inr ⟨⟨hEq, hKf⟩, hnot⟩
        · rintro (hEq | ⟨⟨_, hKf⟩, hnot⟩)
          · rw [hEq]; exact ⟨hK_mem, fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ h)⟩
          · exact ⟨hKf, hnot⟩
      have hK_not2 : K_star ∉ Ks₂ := fun h => (Finset.notMem_erase K_star Ks.toFinset) (Finset.mem_sdiff.mp h).1
      have hq_le : ∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D ≤
          W₂ + gap2Q w (bdryDef G D K_star) D := by
        rw [hKs_sdiff, Finset.sum_insert hK_not2, hw_eq]
        have h2 : ∑ K ∈ Ks₂, gap2Q (K.card / 2) (bdryDef G D K) D ≤ W₂ :=
          Finset.sum_le_sum (fun K hK2 => le_trans (Nat.le_add_left ..) (hdom_q K (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)))
        omega
      omega
    · push Not at hgt2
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
      have hRest_q : ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D ≤ ∑ K ∈ Rest, K.card / 2 :=
        Finset.sum_le_sum (fun K hKR => le_trans (Nat.le_add_left ..)
          (hdom_q K (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).2).1))
      by_cases hdom0 : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + domNumOn G K₀
      · have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
          (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := ∅) hKs₁'_f (Finset.empty_subset _)
        have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
            ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
        have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D := by
          simpa using hsplit.resolve_left hax_no
        have hK₀_in : K₀ ∈ Ks.toFinset \ Ks₁' := Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩
        have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
          Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
        have hsum_q : ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D =
            gap2Q (K₀.card / 2) (bdryDef G D K₀) D + gap2Q w (bdryDef G D K_star) D +
              ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
          rw [← Finset.add_sum_erase _ _ hK₀_in, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]; ring
        have hK₀_dq := hdom_q K₀ hK₀_f
        omega
      · push Not at hdom0
        have hK₀_sub : ({K₀} : Finset (Finset (Fin N))) ⊆ Ks.toFinset \ Ks₁' :=
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩)
        have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
          (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := {K₀}) hKs₁'_f hK₀_sub
        have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
            ∑ K ∈ ({K₀} : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
        have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D := by
          simpa using hsplit.resolve_left hax_no
        have hsdiff_eq : (Ks.toFinset \ Ks₁') \ {K₀} = (Ks.toFinset \ Ks₁').erase K₀ := Finset.sdiff_singleton_eq_erase ..
        have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
          Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
        have hsum_q : ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D =
            gap2Q w (bdryDef G D K_star) D + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
          rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]
        omega

/-- **Small-`ax` Layer-`D` Bound (`7 ≤ D`, `ax.length ≤ W₁`)**:
When `ax.length ≤ W₁`, the `domNumOn G K*` term is absent:
`ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G D K*) D - 1`. -/
theorem shiftFam_k0_D_Cb_small_ax_ge7 {N D w : ℕ} (hD : 7 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hax_le_W1 : ax.length ≤ ∑ K ∈ Ks₁, K.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G D K_star) D - 1 := by
  intro W₁ W₂
  have hK_mem : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hdom_q : ∀ K ∈ Ks.toFinset, domNumOn G K + gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2 :=
    fun K hKm => (domNumOn_oddDegDComp_bands (hcomp K (List.mem_toFinset.mp hKm))
      (hbdry_le K (List.mem_toFinset.mp hKm)) (hbdry7 K (List.mem_toFinset.mp hKm))).1 hD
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
  have hRest_q : ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D ≤ ∑ K ∈ Rest, K.card / 2 :=
    Finset.sum_le_sum (fun K hKR => le_trans (Nat.le_add_left ..)
      (hdom_q K (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).2).1))
  by_cases hdom0 : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + domNumOn G K₀
  · have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := ∅) hKs₁'_f (Finset.empty_subset _)
    have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
        ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
    have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D := by
      simpa using hsplit.resolve_left hax_no
    have hK₀_in : K₀ ∈ Ks.toFinset \ Ks₁' := Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩
    have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
      Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
    have hsum_q : ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D =
        gap2Q (K₀.card / 2) (bdryDef G D K₀) D + gap2Q w (bdryDef G D K_star) D +
          ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
      rw [← Finset.add_sum_erase _ _ hK₀_in, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]; ring
    have hK₀_dq := hdom_q K₀ hK₀_f
    omega
  · push Not at hdom0
    have hK₀_sub : ({K₀} : Finset (Finset (Fin N))) ⊆ Ks.toFinset \ Ks₁' :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩)
    have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := {K₀}) hKs₁'_f hK₀_sub
    have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
        ∑ K ∈ ({K₀} : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
    have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D := by
      simpa using hsplit.resolve_left hax_no
    have hsdiff_eq : (Ks.toFinset \ Ks₁') \ {K₀} = (Ks.toFinset \ Ks₁').erase K₀ := Finset.sdiff_singleton_eq_erase ..
    have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
      Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
    have hsum_q : ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D =
        gap2Q w (bdryDef G D K_star) D + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
      rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]
    omega

end Erdos561
