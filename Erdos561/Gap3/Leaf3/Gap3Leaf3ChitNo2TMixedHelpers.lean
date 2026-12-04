module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TU1Big

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- The `hu1_big` predicate at a single layer `h`. -/
def ChitHu1BigAt {N : ℕ} (D : ℕ) (G : SimpleGraph (Fin N)) (n m : List ℕ) (d : ℕ) (S : Finset ℕ)
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) (Us : ℕ → Finset (Fin N))
    (K_max : Finset (Fin N)) (h : ℕ) : Prop :=
  layerW (shiftFam n m d S 0) h + 1 ≤
    ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card ∨
  ∃ x ∈ S, ∃ W_blue : ℕ,
    (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
    1 ≤ countGe (m.drop (d - x)) h ∧
    layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
    K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
    K_max.card / 2 ≤ W_blue ∧
    (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
    layerW (shiftFam n m d S 0) h -
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue)

/-- Budget exceedance at `h ∈ Icc 3 (D - 1)` for any `u = 1` witness forces `ChitHu1BigAt`. -/
lemma chit_u1_big_of_lt_budget_l3 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {x h : ℕ} (hxS : x ∈ S) (hh : h ∈ Finset.Icc 3 (D - 1))
    (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hcb_pos : 1 ≤ countGe (m.drop (d - x)) h)
    (hWh_le : layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1)
    (hbig : K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h) :
    ChitHu1BigAt D G n m d S Ks X Us K_max h := by
  have hh' := Finset.mem_Icc.mp hh
  have hF_val := isValidFam_shiftFam hn hm d S 0
  set a_x := n.drop x; set b_x := m.drop (d - x); set cb := countGe b_x h
  have ha_x : IsValidSeq a_x := (hF_val _ hpx).1
  have hb_x : IsValidSeq b_x := (hF_val _ hpx).2
  have hArr_x : Arrows G (starForestL a_x) (starForestL b_x) := hG _ hpx
  have hh_Icc_D : h ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  let Cand := Ks.toFinset.powerset.filter (fun S' =>
    K_max ∈ S' ∧ ∑ K ∈ S', (K.card + bdryDef G D K) < (h + 1) * cb)
  have hCand_ne : Cand.Nonempty := ⟨{K_max}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)),
      Finset.mem_singleton_self K_max, by simpa using hbig⟩⟩
  obtain ⟨K_blue, hKb_mem, hKb_max⟩ :=
    Finset.exists_max_image Cand (fun S' => ∑ K ∈ S', (K.card + bdryDef G D K)) hCand_ne
  have hKb_f := Finset.mem_filter.mp hKb_mem
  have hKb_sub : K_blue ⊆ Ks.toFinset := Finset.mem_powerset.mp hKb_f.1
  have hKm_Kb : K_max ∈ K_blue := hKb_f.2.1
  have hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < (h + 1) * cb := hKb_f.2.2
  by_cases hfull : K_blue = Ks.toFinset
  · left
    rw [hfull] at hbud_lt
    set B_tot := ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K); set b_K := B_tot / (h + 1)
    have hbK_lt_cb : b_K < cb := (Nat.div_lt_iff_lt_mul (by omega : 0 < h + 1)).mpr (by rwa [mul_comm])
    have hBtot_ub : B_tot + 2 ≤ 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have hsum1 : ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K + 1) ≤
          ∑ K ∈ Ks.toFinset, 4 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
        have hK' := hcomp K (List.mem_toFinset.mp hK)
        have := oddDegDComp_budget_le (by omega) hK'; have := oddDegDComp_two_mul_w_ge_D hK'; omega
      have hsum_w : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ hnd, hw_eq]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
          hsum_w, List.toFinset_card_of_nodup hnd] at hsum1
      change B_tot + Ks.length ≤ _ at hsum1; omega
    have hbK_lt_w : b_K < (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have h1 : 4 * b_K ≤ (h + 1) * b_K := Nat.mul_le_mul_right b_K (by omega)
      have h2 : (h + 1) * b_K ≤ B_tot := Nat.mul_div_le B_tot (h + 1); omega
    set X_U := X ∪ Us h; set k_Y := min (cb - 1 - b_K) X_U.card
    obtain ⟨Y, hYXU, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (cb - 1 - b_K) X_U.card)
    set S_R := X_U \ Y
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ S_R ∨ y ∈ S_R)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr_x R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ S_R ∨ y ∈ S_R ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
        rcases h.2 with hx | hy
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hy))
      have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := S_R) (U₂ := ∅) (H₂ := ⊥) ha_x hR_cov₁ cA
      simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
        zero_add, add_zero] at hla
      have hSR_card : S_R.card = X_U.card - k_Y := by rw [Finset.card_sdiff_of_subset hYXU, hYcard]
      have hXU_le : X_U.card ≤ X.card + (Us h).card := Finset.card_union_le X (Us h)
      have hla_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
      dsimp only [k_Y, a_x, cb] at hSR_card hla hla_pos hWh_le ⊢; omega
    · exfalso
      have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y :=
            (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
          by_cases hxY : x ∈ Y; · exact Or.inr (Or.inl hxY)
          by_cases hyY : y ∈ Y; · exact Or.inr (Or.inr (Or.inl hyY))
          have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)⟩
          have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩)⟩
          rw [Finset.mem_union, not_or] at hxXU hyXU
          exact Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩))
      have hcb_ub := star_pack_avoid_Y_bound_l3 (by omega : 2 ≤ h) hdisj hcomp (hUdeg h hh_Icc_D) hBR_cov cB
      rw [hYcard] at hcb_ub; change cb ≤ k_Y + b_K at hcb_ub; dsimp only [k_Y] at hcb_ub; omega
  · right
    have hcov := red_star_and_deg2_cover_of_deg_v_pack (by omega : 2 ≤ h) hnd hdisj hcomp
      (hUdeg h hh_Icc_D) ha_x hb_x hArr_x hKb_sub hbud_lt
    have hsum_sdiff : (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + (∑ K ∈ K_blue, K.card / 2) =
        ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKb_sub
    rw [List.sum_toFinset _ hnd, hw_eq] at hsum_sdiff
    set W_blue := ∑ K ∈ K_blue, K.card / 2
    have hla : W_blue + a_x.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + (Us h).card := by omega
    obtain ⟨K₀, hK₀_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub => hfull (Finset.Subset.antisymm hKb_sub hsub)
    have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_sdiff).1
    have hK₀_not : K₀ ∉ K_blue := (Finset.mem_sdiff.mp hK₀_sdiff).2
    have hK₀_comp : OddDegDComp G D K₀ := hcomp K₀ (List.mem_toFinset.mp hK₀_Ks)
    have hbud_ge : (h + 1) * cb ≤ ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) := by
      by_contra hlt; push Not at hlt
      have hle := hKb_max (insert K₀ K_blue) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hK₀_Ks, hKb_sub⟩), Finset.mem_insert_of_mem hKm_Kb, hlt⟩)
      rw [Finset.sum_insert hK₀_not] at hle; have := hK₀_comp.hge; omega
    set K_rest := K_blue.erase K_max; set W_rest := ∑ K ∈ K_rest, K.card / 2
    have hWb : W_blue = K_max.card / 2 + W_rest :=
      (Finset.add_sum_erase K_blue (fun K => K.card / 2) hKm_Kb).symm
    have hsplit_ins : ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) =
        (K₀.card + bdryDef G D K₀) + (K_max.card + bdryDef G D K_max) +
          ∑ K ∈ K_rest, (K.card + bdryDef G D K) := by
      rw [Finset.sum_insert hK₀_not, ← Finset.add_sum_erase K_blue (fun K => K.card + bdryDef G D K) hKm_Kb]; ring
    have hK₀_bud := oddDegDComp_budget_le (by omega) hK₀_comp
    have hKm_bud := oddDegDComp_budget_le (by omega) (hcomp K_max hKm)
    have hrest_bud : ∑ K ∈ K_rest, (K.card + bdryDef G D K) ≤ 4 * W_rest := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK => by
        have hKc := hcomp K (List.mem_toFinset.mp (hKb_sub (Finset.mem_of_mem_erase hK)))
        have := oddDegDComp_budget_le (by omega) hKc; have := oddDegDComp_two_mul_w_ge_D hKc; omega
    have hW_blue_ge_km : K_max.card / 2 ≤ W_blue :=
      Finset.single_le_sum (fun K _ => Nat.zero_le (K.card / 2)) hKm_Kb
    have hbud_4W : (h + 1) * cb ≤ 4 * W_blue + 2 * D - 2 := by
      have := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
      have := oddDegDComp_two_mul_w_ge_D hK₀_comp
      have := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
      omega
    exact ⟨x, hxS, W_blue, hpx, hcb_pos, hWh_le, hbig, hW_blue_ge_km, hbud_4W, by
      dsimp only [a_x, b_x, cb] at hla hWh_le ⊢; omega⟩

/-- If `h₀ ∈ Icc 3 (D - 1)` fails `ChitHu1BigAt` and has a `u = 1` witness `x₀ ∈ S`, then EVERY
`x ∈ S` with `(n.drop x, m.drop (d - x)) ∈ F` satisfies
`(h₀ + 1) * countGe (m.drop (d - x)) h₀ ≤ K_max.card + bdryDef G D K_max`. -/
lemma chit_u1_small_cb_all_x {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h₀ x₀ : ℕ} (hh₀ : h₀ ∈ Finset.Icc 3 (D - 1)) (hx₀S : x₀ ∈ S)
    (hpx₀ : (n.drop x₀, m.drop (d - x₀)) ∈ shiftFam n m d S 0)
    (hcb₀_pos : 1 ≤ countGe (m.drop (d - x₀)) h₀)
    (hWh₀_le : layerW (shiftFam n m d S 0) h₀ ≤ (n.drop x₀).length + countGe (m.drop (d - x₀)) h₀ - 1)
    (hnot_big : ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h₀)
    {x : ℕ} (hxS : x ∈ S) (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0) :
    (h₀ + 1) * countGe (m.drop (d - x)) h₀ ≤ K_max.card + bdryDef G D K_max := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hx₀_d := hS x₀ hx₀S
  have hx_d := hS x hxS
  have hcb₀_bud : (h₀ + 1) * countGe (m.drop (d - x₀)) h₀ ≤ K_max.card + bdryDef G D K_max := by
    by_contra hgt; push Not at hgt
    exact hnot_big (chit_u1_big_of_lt_budget_l3 hD hn hm hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hx₀S hh₀ hpx₀ hcb₀_pos hWh₀_le hgt)
  by_cases hle : x ≤ x₀
  · have hdrop : (m.drop (d - x₀)).drop (x₀ - x) = m.drop (d - x) := by
      rw [List.drop_drop, show (d - x₀) + (x₀ - x) = d - x by omega]
    have hcb_le : countGe (m.drop (d - x)) h₀ ≤ countGe (m.drop (d - x₀)) h₀ := by
      rw [← hdrop, ns_countGe_drop_antitone (hF_val _ hpx₀).2.2.2 (x₀ - x) h₀]
      exact Nat.sub_le _ _
    exact le_trans (Nat.mul_le_mul_left (h₀ + 1) hcb_le) hcb₀_bud
  · push Not at hle
    have hdrop : (m.drop (d - x)).drop (x - x₀) = m.drop (d - x₀) := by
      rw [List.drop_drop, show (d - x) + (x - x₀) = d - x₀ by omega]
    have hcb_eq : countGe (m.drop (d - x₀)) h₀ = countGe (m.drop (d - x)) h₀ - (x - x₀) := by
      rw [← hdrop]
      exact ns_countGe_drop_antitone (hF_val _ hpx).2.2.2 (x - x₀) h₀
    have ha_x : (n.drop x).length = n.length - x := List.length_drop
    have ha_x₀ : (n.drop x₀).length = n.length - x₀ := List.length_drop
    have ha_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos (hF_val _ hpx).1
    have hcb_pos : 1 ≤ countGe (m.drop (d - x)) h₀ := by omega
    have hWh₀_x : layerW (shiftFam n m d S 0) h₀ ≤ (n.drop x).length + countGe (m.drop (d - x)) h₀ - 1 := by
      omega
    by_contra hgt; push Not at hgt
    exact hnot_big (chit_u1_big_of_lt_budget_l3 hD hn hm hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hxS hh₀ hpx hcb_pos hWh₀_x hgt)

/-- If `h₀ ∈ Icc 3 (D - 1)` has `Δ < layerW F h₀`, fails `ChitHu1BigAt`, and has a `u = 1` witness
`x₀ ∈ S`, then EVERY `x ∈ S` with `(n.drop x, m.drop (d - x)) ∈ F` satisfies
`Δ_er + 1 ≤ (n.drop x).length` (hence no `u = 1` layer can be in `T(Ks.erase K_max, X)`). -/
lemma chit_u1_forbids_a_le_er {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h₀ x₀ : ℕ} (hh₀ : h₀ ∈ Finset.Icc 3 (D - 1)) (hx₀S : x₀ ∈ S)
    (hpx₀ : (n.drop x₀, m.drop (d - x₀)) ∈ shiftFam n m d S 0)
    (hcb₀_pos : 1 ≤ countGe (m.drop (d - x₀)) h₀)
    (hWh₀_le : layerW (shiftFam n m d S 0) h₀ ≤ (n.drop x₀).length + countGe (m.drop (d - x₀)) h₀ - 1)
    (hWh₀_gt : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h₀)
    (hnot_big : ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h₀)
    {x : ℕ} (hxS : x ∈ S) (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0) :
    ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop x).length := by
  have hh₀' := Finset.mem_Icc.mp hh₀
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hKm_c := hcomp K_max hKm
  have hKm_odd := oddDegDComp_card_eq hKm_c
  have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
  have hKm_bud := oddDegDComp_budget_le (by omega) hKm_c
  have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
      (K_max.card - 1) / 2 + ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum := by
    simpa [List.map_cons, List.sum_cons] using
      ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  have hcb₀_bud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
    hh₀ hx₀S hpx₀ hcb₀_pos hWh₀_le hnot_big hx₀S hpx₀
  have hcbx_bud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
    hh₀ hx₀S hpx₀ hcb₀_pos hWh₀_le hnot_big hxS hpx
  have hcb₀_lt : countGe (m.drop (d - x₀)) h₀ ≤ K_max.card / 2 - 1 := by
    have h4 : 4 * countGe (m.drop (d - x₀)) h₀ ≤ (h₀ + 1) * countGe (m.drop (d - x₀)) h₀ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcbx_lt : countGe (m.drop (d - x)) h₀ ≤ K_max.card / 2 - 1 := by
    have h4 : 4 * countGe (m.drop (d - x)) h₀ ≤ (h₀ + 1) * countGe (m.drop (d - x)) h₀ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  by_contra hle; push Not at hle
  have ha_x : (n.drop x).length = n.length - x := List.length_drop
  have ha_x₀ : (n.drop x₀).length = n.length - x₀ := List.length_drop
  have ha_x_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos (hF_val _ hpx).1
  have ha_x₀_gt : (n.drop x).length < (n.drop x₀).length := by omega
  have hx₀_lt : x₀ < x := by omega
  have hxd := hS x hxS
  have hx₀d := hS x₀ hx₀S
  have hdrop : (m.drop (d - x)).drop (x - x₀) = m.drop (d - x₀) := by
    rw [List.drop_drop, show (d - x) + (x - x₀) = d - x₀ by omega]
  have hcb_eq : countGe (m.drop (d - x₀)) h₀ = countGe (m.drop (d - x)) h₀ - (x - x₀) := by
    rw [← hdrop]
    exact ns_countGe_drop_antitone (hF_val _ hpx).2.2.2 (x - x₀) h₀
  omega

/-- Single-component vertex-budget bound for a star forest `b` in `G \ R` where
every edge outside `K_max` lies in a graph of max degree `≤ h₁ - 1`. -/
lemma star_pack_single_Kmax_vertex_sum {N D h₁ : ℕ} (hh₁ : 2 ≤ h₁)
    {G R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {X U : Finset (Fin N)}
    (hdeg_U : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).degree w ≤ h₁ - 1)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K_max ∧ y ∈ K_max) ∨
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin b.length => h₁ ≤ b[i]), (b[i] + 1) ≤
      K_max.card + bdryDef G D K_max := by
  have cover : ∀ x y, R.Adj x y →
      (∃ K ∈ ({K_max} : Finset _), x ∈ K ∧ y ∈ K) ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y := by
    simpa only [Finset.mem_singleton, exists_eq_left] using hR_cov
  simpa using star_pack_selected_sum_le hh₁ hcomp
    (K_in := {K_max}) (by simpa using hKm) (by simp)
    ((deleteVertsEdges_le _ _).trans (deleteVertsEdges_le _ _)) hdeg_U cover c

/-- The largest valid shift in `S` simultaneously satisfies the vertex budgets of all
endpoint layers, and lies above any specified valid shift. -/
lemma chit_Iu1_with_extra_x_budget_le {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    (hIu1_spec : ∀ h ∈ I_u1,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1)
    {x_extra : ℕ} (hx_extra_S : x_extra ∈ S)
    (hpx_extra : (n.drop x_extra, m.drop (d - x_extra)) ∈ shiftFam n m d S 0) :
    let F := shiftFam n m d S 0
    let h₁ := I_u1.min' hIu1_ne
    ∃ x_all ∈ S,
      x_extra ≤ x_all ∧
      (n.drop x_all, m.drop (d - x_all)) ∈ F ∧
      (∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_all)) h ∧
        layerW F h ≤ (n.drop x_all).length + countGe (m.drop (d - x_all)) h - 1 ∧
        (h + 1) * countGe (m.drop (d - x_all)) h ≤ K_max.card + bdryDef G D K_max) ∧
      h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ I_u1, countGe (m.drop (d - x_all)) h ≤
        K_max.card + bdryDef G D K_max := by
  intro F h₁
  have hh₁_mem : h₁ ∈ I_u1 := Finset.min'_mem I_u1 hIu1_ne
  have hh₁_I := Finset.mem_Icc.mp (hIu1_sub hh₁_mem)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  choose xof hxofS hxofp hxofcb hxofW using fun (h : {h // h ∈ I_u1}) => (hIu1_spec h.1 h.2).2
  let shifts := S.filter fun x => (n.drop x, m.drop (d-x)) ∈ F
  have extra : x_extra ∈ shifts := Finset.mem_filter.mpr ⟨hx_extra_S, hpx_extra⟩
  have nonempty : shifts.Nonempty := ⟨x_extra, extra⟩
  let x_max := shifts.max' nonempty
  obtain ⟨hx_max_S, hpx_max⟩ := Finset.mem_filter.mp (Finset.max'_mem shifts nonempty)
  have hx_max_d := hS x_max hx_max_S
  have ha_max_v : IsValidSeq (n.drop x_max) := (hF_val _ hpx_max).1
  have hb_max_v : IsValidSeq (m.drop (d - x_max)) := (hF_val _ hpx_max).2
  have hprops : ∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_max)) h ∧
      layerW F h ≤ (n.drop x_max).length + countGe (m.drop (d - x_max)) h - 1 ∧
      (h + 1) * countGe (m.drop (d - x_max)) h ≤ K_max.card + bdryDef G D K_max := by
    intro h hh
    have hxh_le : xof ⟨h, hh⟩ ≤ x_max :=
      Finset.le_max' shifts _ (Finset.mem_filter.mpr ⟨hxofS ⟨h, hh⟩, hxofp ⟨h, hh⟩⟩)
    have hxh_d := hS _ (hxofS ⟨h, hh⟩)
    have hdrop : (m.drop (d - x_max)).drop (x_max - xof ⟨h, hh⟩) = m.drop (d - xof ⟨h, hh⟩) := by
      rw [List.drop_drop, show (d - x_max) + (x_max - xof ⟨h, hh⟩) = d - xof ⟨h, hh⟩ by omega]
    have hcb_eq : countGe (m.drop (d - xof ⟨h, hh⟩)) h =
        countGe (m.drop (d - x_max)) h - (x_max - xof ⟨h, hh⟩) := by
      rw [← hdrop]; exact ns_countGe_drop_antitone hb_max_v.2.2 (x_max - xof ⟨h, hh⟩) h
    have ha_x : (n.drop x_max).length = n.length - x_max := List.length_drop
    have ha_h : (n.drop (xof ⟨h, hh⟩)).length = n.length - xof ⟨h, hh⟩ := List.length_drop
    have ha_pos : 1 ≤ (n.drop x_max).length := isValidSeq_length_pos ha_max_v
    have hcb_pos_h : 1 ≤ countGe (m.drop (d - xof ⟨h, hh⟩)) h := hxofcb ⟨h, hh⟩
    have hW_h : layerW F h ≤ (n.drop (xof ⟨h, hh⟩)).length + countGe (m.drop (d - xof ⟨h, hh⟩)) h - 1 :=
      hxofW ⟨h, hh⟩
    have hbud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      (hIu1_sub hh) (hxofS ⟨h, hh⟩) (hxofp ⟨h, hh⟩) hcb_pos_h hW_h (hIu1_spec h hh).1 hx_max_S hpx_max
    exact ⟨by omega, by omega, hbud⟩
  refine ⟨x_max, hx_max_S, Finset.le_max' shifts _ extra, hpx_max, hprops, ?_⟩
  set b_max := m.drop (d - x_max)
  -- First prove `∑_{i : b_max[i] ≥ h₁} (b_max[i] + 1) ≤ K_max.card + bdryDef G D K_max`:
  have hsum_vtx : ∑ i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]), (b_max[i] + 1) ≤
      K_max.card + bdryDef G D K_max := by
    by_contra hgt; push Not at hgt
    set Ks_er := Ks.erase K_max
    set X_U := X ∪ Us h₁
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => G.Adj u v ∧ ((∃ K ∈ Ks_er, u ∈ K ∧ v ∈ K) ∨ u ∈ X_U ∨ v ∈ X_U)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
          · exact Or.inl ⟨K, hK, hv, hu⟩
          · exact Or.inr (Or.inr hu)
          · exact Or.inr (Or.inl hv)⟩⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    rcases hG _ hpx_max R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hR_cov : ∀ u v, R.Adj u v → (∃ K ∈ Ks_er.toFinset, u ∈ K ∧ v ∈ K) ∨
          u ∈ X ∨ v ∈ X ∨ u ∈ Us h₁ ∨ v ∈ Us h₁ ∨ (⊥ : SimpleGraph (Fin N)).Adj u v := fun _ _ h => by
        rcases h.2 with ⟨K, hK, hu, hv⟩ | hu | hv
        · exact Or.inl ⟨K, List.mem_toFinset.mpr hK, hu, hv⟩
        · rcases Finset.mem_union.mp hu with hx | hu'
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inr (Or.inl hu')))
        · rcases Finset.mem_union.mp hv with hx | hv'
          · exact Or.inr (Or.inr (Or.inl hx))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv'))))
      have hla := blue_starForest_le_starCover (Ks₂ := Ks_er.toFinset) (X := X) (U₂ := Us h₁)
        (H₂ := ⊥) ha_max_v hR_cov cA
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
      have hw_er : ∑ K ∈ Ks_er.toFinset, K.card / 2 =
          (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ (hnd.erase K_max)]
        congr 1; exact List.map_congr_left fun K hK => by
          have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
      rw [hw_er] at hla
      have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
          (K_max.card - 1) / 2 + (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
        simpa [Ks_er, List.map_cons, List.sum_cons] using
          ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
      have hKm_c := hcomp K_max hKm
      have hKm_odd := oddDegDComp_card_eq hKm_c
      have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
      have hKm_bud := oddDegDComp_budget_le (by omega) hKm_c
      have h1_p := hprops h₁ hh₁_mem
      have hcb1_lt : countGe b_max h₁ ≤ K_max.card / 2 - 1 := by
        have h4 : 4 * countGe b_max h₁ ≤ (h₁ + 1) * countGe b_max h₁ :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact (hIu1_spec h₁ hh₁_mem).1 (Or.inl (by dsimp only [F, b_max] at h1_p hcb1_lt hla ⊢; omega))
    · have hB_cov : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₁)).Adj u v := fun u v ⟨hGuv, hnotR⟩ => by
        by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
        · exact Or.inl hKm_uv
        · right
          have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
          have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
          rw [Finset.mem_union, not_or] at hu_not hv_not
          refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
            hu_not.1, hv_not.1⟩, hu_not.2, hv_not.2⟩
          by_cases hEq : K = K_max
          · exact hKm_uv (hEq ▸ huv)
          · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
      have hpack := star_pack_single_Kmax_vertex_sum (by omega : 2 ≤ h₁) hcomp hKm
        (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (R := G \ R) hB_cov cB
      dsimp only [b_max] at hgt hpack
      omega
  -- Now relate `h₁ * countGe b_max h₁ + ∑ h ∈ I_u1, countGe b_max h` to `hsum_vtx`:
  have hsum_le_vtx : h₁ * countGe b_max h₁ + ∑ h ∈ I_u1, countGe b_max h ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]), (b_max[i] + 1) := by
    have h1 : ∑ h ∈ I_u1, countGe b_max h =
        ∑ i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]),
          (I_u1.filter (fun h => h ≤ b_max[i])).card := by
      simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h₁ ≤ b_max[i]
      · rw [if_pos hi]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun h hh => ?_
        have hle := Finset.min'_le I_u1 h hh
        rw [if_neg (by omega)]
    rw [h1, countGe_eq_card_fin]
    have h2 : h₁ * (Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i])).card =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]), h₁ := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hbi : h₁ ≤ b_max[i] := (Finset.mem_filter.mp hi).2
    have hsub : I_u1.filter (fun h => h ≤ b_max[i]) ⊆ Finset.Icc h₁ b_max[i] := fun h hh => by
      have hf := Finset.mem_filter.mp hh
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le I_u1 h hf.1, hf.2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  exact le_trans hsum_le_vtx hsum_vtx

/-- Vertex-budget bound on `I_u1 ⊆ Icc 3 (D - 1)`: if every `h ∈ I_u1` fails `ChitHu1BigAt` and has
a `u = 1` witness `x_h ∈ S`, then taking `x* = max x_h` and `h₁ = min I_u1` gives a single pair
`(n.drop x*, m.drop (d - x*)) ∈ F` whose `≥ h₁` stars fit inside `K_max.card + bdryDef G D K_max`. -/
lemma chit_Iu1_vertex_budget_le {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    (hIu1_spec : ∀ h ∈ I_u1,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) :
    let F := shiftFam n m d S 0
    let h₁ := I_u1.min' hIu1_ne
    ∃ x_max ∈ S,
      (n.drop x_max, m.drop (d - x_max)) ∈ F ∧
      (∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_max)) h ∧
        layerW F h ≤ (n.drop x_max).length + countGe (m.drop (d - x_max)) h - 1 ∧
        (h + 1) * countGe (m.drop (d - x_max)) h ≤ K_max.card + bdryDef G D K_max) ∧
      h₁ * countGe (m.drop (d - x_max)) h₁ + ∑ h ∈ I_u1, countGe (m.drop (d - x_max)) h ≤
        K_max.card + bdryDef G D K_max := by
  obtain ⟨x, hx, pair, _⟩ := (hIu1_spec hIu1_ne.choose hIu1_ne.choose_spec).2
  obtain ⟨z, hz, _, hzPair, bounds⟩ := chit_Iu1_with_extra_x_budget_le hD hn hm hS hG hnd hdisj
    hK2 hcomp hUdeg hKm hKmax hIu1_sub hIu1_ne hIu1_spec hx pair
  exact ⟨z, hz, hzPair, bounds⟩

end Erdos561
