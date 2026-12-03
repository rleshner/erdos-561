module

public import Erdos561.Gap3.Core.Gap3GlobalBounds
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- If `b` is a valid sequence with every entry `≤ 2`, then `excessSum b = countGe b 2`. -/
lemma excessSum_eq_countGe_two_of_le_two {b : List ℕ} (hb : IsValidSeq b)
    (hb_le2 : ∀ i : Fin b.length, b[i] ≤ 2) :
    excessSum b = countGe b 2 := by
  have h1 : ∀ i : Fin b.length, b[i] - 1 = if 2 ≤ b[i] then 1 else 0 := fun i => by
    have hpos := isValidSeq_pos hb i
    have hle := hb_le2 i
    split_ifs <;> omega
  unfold excessSum
  simp_rw [h1]
  rw [Finset.sum_boole, Nat.cast_id]
  unfold countGe
  clear h1 hb hb_le2
  induction b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hsplit : ((Finset.univ : Finset (Fin (x :: xs).length)).filter (fun i => 2 ≤ (x :: xs)[i])).card =
        (if 2 ≤ x then 1 else 0) +
        ((Finset.univ : Finset (Fin xs.length)).filter (fun i => 2 ≤ xs[i])).card := by
      have hcard := Fin.sum_univ_succ (f := fun i : Fin (xs.length + 1) => if 2 ≤ (x :: xs)[i] then 1 else 0)
      simp only [Finset.sum_boole, Nat.cast_id] at hcard
      exact hcard
    rw [hsplit, ih]
    by_cases hx : 2 ≤ x <;> simp [hx, add_comm]

/-- **Peeled Symmetric Forest Bound (`symm_peeled_forest_bound`)**:
Under `Arrows G (starForestL b) (starForestL a)` with gap partition `(K_star, Ks₂, Ks₁)`:
`t' + cb2' + s' + min (s' - 1) (cb2' - 1) ≤ 2 * w* + 1 + H.edgeSet.ncard`! -/
theorem symm_peeled_forest_bound {N D : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb_le2 : ∀ i : Fin b.length, b[i] ≤ 2)
    (hArr_ab : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₂ : Finset (Finset (Fin N))} (hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs'_pos : 1 ≤ a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card))
    (hs'_le : a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) ≤ K_star.card / 2)
    (hcb2'_gt : X.card < countGe b 2 - ∑ K ∈ Ks₂, K.card / 2)
    (_hcb2'_le : countGe b 2 - ∑ K ∈ Ks₂, K.card / 2 ≤ K_star.card / 2)
    (ht'_gt : K_star.card / 2 < b.length - ∑ K ∈ Ks₂, K.card / 2) :
    (b.length - ∑ K ∈ Ks₂, K.card / 2) + (countGe b 2 - ∑ K ∈ Ks₂, K.card / 2) +
      (a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) +
      min ((a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) - 1)
          ((countGe b 2 - ∑ K ∈ Ks₂, K.card / 2) - 1) ≤
      2 * (K_star.card / 2) + 1 + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set s' := a.length - (W₁ + X.card)
  set t' := b.length - W₂
  set cb2' := countGe b 2 - W₂
  set b' := b.drop W₂
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have hArr_sym : Arrows G (starForestL b) (starForestL a) := arrows_symm_ab hArr_ab
  have hb'_len : b'.length = t' := List.length_drop ..
  have hb'_v : IsValidSeq b' := isValidSeq_drop hb W₂ (by omega)
  have hb'_le2 : ∀ i : Fin b'.length, b'[i] ≤ 2 := fun i => by
    have hlt : W₂ + i.val < b.length := by rw [hb'_len] at i; omega
    have hEq : b'[i] = b[W₂ + i.val]'hlt := List.getElem_drop ..
    rw [hEq]; exact hb_le2 ⟨W₂ + i.val, hlt⟩
  have hb'_cb2 : countGe b' 2 = cb2' := ns_countGe_drop_antitone hb.2.2 W₂ 2
  have hb'_ex : excessSum b' = cb2' := by rw [excessSum_eq_countGe_two_of_le_two hb'_v hb'_le2, hb'_cb2]
  by_cases hs'1 : s' = 1
  · have huf := uncond_forest_bound hb ha hArr_sym hK_mem (hcomp K_star hK_mem).hodd hKs₂_sub (X := X)
      (by dsimp only [W₂, w_star, t'] at ht'_gt ⊢; omega) hs'_pos hs'_le
    change excessSum b' + b'.length + s' ≤ 2 * w_star + 1 + H.edgeSet.ncard at huf
    rw [hb'_ex, hb'_len] at huf; omega
  · have hs'2 : 2 ≤ s' := by omega
    have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ s' - 1 →
        ∃ (R : SimpleGraph (Fin N)),
          (∀ x y, R.Adj x y → (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
            (deleteVertsEdges H U).Adj x y) ∧
          Nonempty ((starForestL b).Copy R) := by
      intro U hUc
      let H_R := deleteVertsEdges H U
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_sym R (fun _ _ h => h.1) with hred | hblue
      · exact ⟨R, fun _ _ h => h.2, hred⟩
      · obtain ⟨cA⟩ := hblue; exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y →
            (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
            by_cases hEq : K = K_star
            · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
            · by_cases h2 : K ∈ Ks₂
              · exact absurd ⟨hGxy, Or.inl ⟨K, h2, hxK, hyK⟩⟩ hnotR
              · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h2⟩, hxK, hyK⟩
          · have hGrem : (delIntEdgesList G Ks).Adj x y := by
              have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (x ∈ K ∧ y ∈ K)) →
                  ∀ G₀ : SimpleGraph (Fin N), G₀.Adj x y → (delIntEdgesList G₀ L).Adj x y := by
                intro L; induction L with
                | nil => intro _ _ h; exact h
                | cons K L' ih =>
                  intro hnot G₀ h; refine ih (fun C hC => hnot C (List.mem_cons_of_mem _ hC)) (delIntEdges G₀ K) ?_
                  rw [delIntEdges_adj]; exact ⟨h, hnot K (List.mem_cons_self ..)⟩
              exact haux Ks (fun K hKm hxy => hexK ⟨K, hKm, hxy⟩) G hGxy
            by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
            by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
            by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
            by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
            exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
        have hle := blue_starForest_le_starCover (Ks₂ := Ks₁) (X := X) (U₂ := U) (H₂ := ⊥) ha hB_cov cA
        simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
        dsimp only [Ks₁, W₁, s'] at hle hUc hs'_pos; omega
    obtain ⟨U_A, hUA_le, _, hUA_e, hUA_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (s' - 1)
    rcases hUA_end with hUA_eq | hUA_deg1
    · obtain ⟨R, hRsub, ⟨cB⟩⟩ := hred_of U_A (by omega)
      have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_A) (Ks₁ := Ks₂)
        (K_star := K_star) hRsub hb cB).1
      change excessSum b' + b'.length ≤ 2 * w_star + (deleteVertsEdges H U_A).edgeSet.ncard at h1
      rw [hb'_ex, hb'_len] at h1
      omega
    · set H₂ := deleteVertsEdges H U_A
      set k₂ := U_A.card
      set k₁ := (s' - 1) - k₂
      have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUA_deg1 v; omega
      by_cases htau_lt : k₂ + H₂.edgeSet.ncard < s'
      · have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₂)
          (X := X) (U₂ := U_A) hb ha hArr_sym hK_mem hKs₂_sub
          (by dsimp only [H₂, H, k₂, Ks₁, W₁, s'] at htau_lt ⊢; omega)
          (by dsimp only [H₂, H, k₂, Ks₁, W₁, s'] at htau_lt hs'_le ⊢; omega)
        change excessSum b' + 2 * b'.length + s' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
        rw [hb'_ex, hb'_len, hK_card] at hiso
        omega
      · push Not at htau_lt
        obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
          smart_u1_matching_bound_allKs (G := H₂) (Ks := []) le_rfl hH₂_deg
            (by simp) (by simp) (by simp) (k₁ := k₁) (by omega)
        set H_R := deleteVertsEdges H₂ U₁
        have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v => le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
        have hdel_un : deleteVertsEdges H (U_A ∪ U₁) = H_R := by
          ext x y; simp only [H_R, H₂, deleteVertsEdges, Finset.mem_union, not_or]; tauto
        have hUc : (U_A ∪ U₁).card ≤ s' - 1 := le_trans (Finset.card_union_le ..) (by omega)
        obtain ⟨R, hRsub, ⟨cB⟩⟩ := hred_of (U_A ∪ U₁) hUc
        rw [hdel_un] at hRsub
        have hRed_cg2 := (red_Kstar_HR_extra_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₂) (K_star := K_star)
          hRsub hb cB).2 hHR_deg
        change countGe b' 2 + excessSum b' + b'.length ≤ K_star.card + H_R.edgeSet.ncard at hRed_cg2
        rw [hb'_cb2, hb'_ex, hb'_len, hK_card] at hRed_cg2
        have heH_HR : (s' - 1) + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
          change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUA_e
          change H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard at hU₁_e
          omega
        omega

lemma brB_small_WD1_arith {D W cb2p wstar sp extra ec : ℕ}
    (hD : 4 ≤ D) (hW2 : 2 ≤ W) (hW4 : W ≤ 4) (hcb1 : 1 ≤ cb2p) (hcbW : cb2p ≤ W)
    (hsp1 : 1 ≤ sp) (hsp_le : sp ≤ wstar) (hcb_le : cb2p ≤ wstar)
    (hextra : extra = min (sp - 1) (cb2p - 1))
    (hec : D * W ≤ 2 * ec) :
    (D - 3) * (cb2p - 2) + max (W - cb2p) (2 * cb2p - 3 - (wstar - sp)) + W ≤
      (D - 2) * (wstar - sp) + 1 + extra + ec := by
  have hws_add : cb2p - 1 ≤ (wstar - sp) + extra := by omega
  by_cases hcb2 : cb2p ≤ 2
  · have hcb20 : cb2p - 2 = 0 := by omega
    rw [hcb20, mul_zero, zero_add]
    have h2ec : 2 * W ≤ ec := by
      have : 4 * W ≤ D * W := Nat.mul_le_mul_right W hD; omega
    omega
  · push Not at hcb2
    interval_cases W
    · omega
    · have hcb3eq : cb2p = 3 := by omega
      subst hcb3eq
      have hmax : max (3 - 3) (2 * 3 - 3 - (wstar - sp)) ≤ 3 := by omega
      omega
    ·
      have h34 : cb2p = 3 ∨ cb2p = 4 := by omega
      rcases h34 with rfl | rfl
      · have hmax : max (4 - 3) (2 * 3 - 3 - (wstar - sp)) ≤ 3 := by omega
        omega
      · have h3 : 3 ≤ (D - 2) * (wstar - sp) + extra := by
          have hge2 : 2 * (wstar - sp) ≤ (D - 2) * (wstar - sp) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hge2 : (D - 3) * 2 = 2 * D - 6 := by omega
        omega

lemma brB_large_WD1_arith {D W cb2p wstar sp extra ec ec_sub p k_low : ℕ}
    (hD : 4 ≤ D) (hW5 : 5 ≤ W) (hcb1 : 1 ≤ cb2p) (hcbW : cb2p ≤ W)
    (hsp1 : 1 ≤ sp) (hsp_le : sp ≤ wstar) (hcb_le : cb2p ≤ wstar)
    (hextra : extra = min (sp - 1) (cb2p - 1))
    (hec : D * W ≤ 2 * ec)
    (hp_def : p = if W = 5 then (if 6 ≤ D then 3 else 2) else W / 2)
    (hec_sub_lb : D * (W - p) ≤ 2 * ec_sub)
    (hk1 : 1 ≤ k_low) (hk_le : k_low ≤ D - 2) :
    (D - 2 - k_low) * (cb2p - 2) + W ≤
      (D - 1 - k_low) * (wstar - sp) + 1 + extra + (k_low - 1) * cb2p +
      (p - 2) * (ec_sub - W + 1) + ec := by
  by_cases hW5eq : W = 5
  · subst hW5eq
    by_cases hD6 : 6 ≤ D
    · have hp3 : p = 3 := by simp [hp_def, hD6]
      subst hp3
      have h1 : (D - 2 - k_low) * (cb2p - 2) ≤ (D - 3) * 3 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hp2 : p = 2 := by simp [hp_def, hD6]
      subst hp2
      have hD45 : D = 4 ∨ D = 5 := by omega
      rcases hD45 with rfl | rfl
      ·
        have h1 : (4 - 2 - k_low) * (cb2p - 2) ≤ 3 := by
          have : 4 - 2 - k_low ≤ 1 := by omega
          have : cb2p - 2 ≤ 3 := by omega
          nlinarith
        omega
      · have hec13 : 13 ≤ ec := by omega
        by_cases hk2 : 2 ≤ k_low
        · have : 5 - 2 - k_low ≤ 1 := by omega
          have : cb2p - 2 ≤ 3 := by omega
          nlinarith
        · have hk1eq : k_low = 1 := by omega
          subst hk1eq
          have h4 : cb2p - 1 ≤ (wstar - sp) + extra := by omega
          omega
  · have hW6 : 6 ≤ W := by omega
    have hp_eq : p = W / 2 := by simp [hp_def, hW5eq]
    have hp3 : 3 ≤ p := by omega
    have hWp : p ≤ W - p := by omega
    have hmid_le : (D - 2 - k_low) * (cb2p - 2) ≤ (D - 3) * (W - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hecs_geW : W ≤ ec_sub := by
      have : 4 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD
      omega
    have hsub_mul : (p - 2) * (D * (W - p) - 2 * W + 2) ≤ 2 * ((p - 2) * (ec_sub - W + 1)) := by
      have h1 : D * (W - p) - 2 * W + 2 ≤ 2 * (ec_sub - W + 1) := by omega
      calc (p - 2) * (D * (W - p) - 2 * W + 2)
          ≤ (p - 2) * (2 * (ec_sub - W + 1)) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((p - 2) * (ec_sub - W + 1)) := by ring
    have hcore : 2 * ((D - 3) * (W - 2) + W) ≤ 2 + (p - 2) * (D * (W - p) - 2 * W + 2) + D * W := by
      have hDW_ge : 2 * W ≤ D * (W - p) := by
        have h1 : 4 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD
        omega
      by_cases hW8 : 8 ≤ W
      · have hp4 : 4 ≤ p := by omega
        have h2prod : W ≤ (p - 2) * (W - p) := by
          have : 2 * (W - p) ≤ (p - 2) * (W - p) := Nat.mul_le_mul_right _ (by omega)
          omega
        have h2prodZ : (W : ℤ) ≤ ((p : ℤ) - 2) * ((W : ℤ) - (p : ℤ)) := by
          zify [show 2 ≤ p by omega, show p ≤ W by omega] at h2prod; exact h2prod
        zify [show 3 ≤ D by omega, show 2 ≤ W by omega, show p ≤ W by omega,
              show 2 ≤ p by omega, hDW_ge]
        nlinarith [show (4 : ℤ) ≤ D by omega, show (8 : ℤ) ≤ W by omega,
          show (4 : ℤ) ≤ p by omega, show (p : ℤ) ≤ W - p by omega, h2prodZ]
      · have hW67 : W = 6 ∨ W = 7 := by omega
        rcases hW67 with rfl | rfl
        · have hp3' : p = 3 := by omega
          subst hp3'
          zify [show 3 ≤ D by omega, hDW_ge]; nlinarith
        · have hp3' : p = 3 := by omega
          subst hp3'
          zify [show 3 ≤ D by omega, hDW_ge]; nlinarith
    omega

lemma brB_mid_ub_nat {Wh ca_h ca_hm1 ca2 s t cb2 W1 W2 r wstar Δ sp cb2p : ℕ}
    (hnc : Wh ≤ max (ca_h + t - 1) (ca_hm1 + cb2 - 1))
    (hcah : ca_h ≤ ca2) (hcahm1 : ca_hm1 ≤ ca2) (hca2_le_s : ca2 ≤ s) (hcb2_le_t : cb2 ≤ t)
    (hbrB : ca2 + t - 1 < s + cb2 - 1)
    (hΔ : Δ = W1 + W2 + r + wstar) (hsp : sp = s - (W1 + r)) (hcb2p : cb2p = cb2 - W2)
    (hs_gt : W1 + r < s) (hs_le : s ≤ W1 + wstar) (hcb_gt : W2 + r < cb2) :
    Wh + (wstar - sp) ≤ Δ + (cb2p - 2) := by
  omega

lemma brB_WD_ub_nat {WD WD1 caD caDm1 ca2 s t cb2 W1 W2 r wstar Δ Δ' sp tp cb2p : ℕ}
    (hnc : WD ≤ max (caD + t - 1) (caDm1 + cb2 - 1))
    (hcaDm1 : caDm1 ≤ ca2) (hbrB : ca2 + t - 1 < s + cb2 - 1)
    (hWtop : caD + cb2 - 1 ≤ WD1) (hcaD1 : 1 ≤ caD) (hcb2 : 2 ≤ cb2)
    (ht_le : t ≤ Δ') (hΔ' : Δ' = W1 + W2 + r) (hΔ : Δ = W1 + W2 + r + wstar)
    (hsp : sp = s - (W1 + r)) (_htp : tp = t - W2) (hcb2p : cb2p = cb2 - W2)
    (hs_gt : W1 + r < s) (hs_le : s ≤ W1 + wstar) (hcb_gt : W2 + r < cb2) (ht_gt : W2 + wstar < t) :
    WD + wstar ≤ Δ + max (WD1 - cb2p) (2 * cb2p - 3 - (wstar - sp)) := by
  omega

end Erdos561
