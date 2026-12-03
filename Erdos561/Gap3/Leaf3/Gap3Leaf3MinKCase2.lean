module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKCase1
public import Erdos561.Gap3.Leaf3.Gap3Leaf3RemIH
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdrySymm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- A layer `h` is zero-offset covered on `(H, Δ)` if `layerW F h ≤ Δ + tauAB H α β` for some
zero-offset pair `(α, β)` with `α + β = h - 1` and `α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)`. -/
def IsZOCoveredL3 {N : ℕ} (H : SimpleGraph (Fin N)) (Δ : ℕ)
    (F : Finset (List ℕ × List ℕ)) (h : ℕ) : Prop :=
  ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
    layerW F h ≤ Δ + tauAB H α β

/-- If every `h ∈ Icc h_min D` is zero-offset covered and `Icc 1 (h_min - 1)` is untrapped,
`leaf3_close_by_dpZ` closes immediately. -/
lemma leaf3_minK_dpZ_close {N D h_min : ℕ} (hD : 4 ≤ D) (hh2 : 2 ≤ h_min) (hhD : h_min ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks_min : List (Finset (Fin N))} {X_min : Finset (Fin N)}
    (hnd_min : Ks_min.Nodup) (hdisj_min : Ks_min.Pairwise Disjoint)
    (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (hΔ_pos : 1 ≤ (Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card)
    (hW_le_min : layerW (shiftFam n m d S 0) (D + 1) ≤
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (he_del_min : G.edgeSet.ncard = D * (Ks_min.map (fun K => (K.card - 1) / 2)).sum +
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks_min).edgeSet.ncard)
    (he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).edgeSet.ncard ≤
      (delIntEdgesList G Ks_min).edgeSet.ncard)
    (hlo : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) +
        layerW (shiftFam n m (d + ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card))
          (finsetAdd S (achievableSet Ks_min X_min)) 0) h)
    (hzo : ∀ h ∈ Finset.Icc h_min D,
      IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks_min) X_min)
        ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks_min X_min)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks_min) X_min
  set M := h_min - 1
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ D := by omega
  have hMp1 : M + 1 = h_min := by omega
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose_spec.choose else 0
  have hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh
    simp only [αf, βf, dif_pos hh]
    have hs := (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.1⟩
  have hhi : ∀ h ∈ Finset.Icc (M + 1) D, layerW F h ≤ Δ + tauAB H (αf h) (βf h) := by
    intro h hh
    simp only [αf, βf, dif_pos hh]
    exact (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec.2.2
  have hsplit : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_I : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hsum_lo : ∑ h ∈ Finset.Icc 1 M, layerW F h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + layerW F' h) := Finset.sum_le_sum hlo
      _ = (∑ _h ∈ Finset.Icc 1 M, Δ) + ∑ h ∈ Finset.Icc 1 M, layerW F' h := Finset.sum_add_distrib
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  have hsum_hi : ∑ h ∈ Finset.Icc (M + 1) D, layerW F h ≤
      (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, layerW F h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tauAB H (αf h) (βf h)) := Finset.sum_le_sum hhi
      _ = (∑ _h ∈ Finset.Icc (M + 1) D, Δ) + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := Finset.sum_add_distrib
      _ = (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 2; omega
  have hDΔ : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  have hgoal : (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) ≤
      D * Δ + (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc 1 M, layerW F' h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
    rw [hsplit, Finset.sum_union hdisj_I]
    linarith only [hsum_lo, hsum_hi, hDΔ, hW_le_min]
  exact leaf3_close_by_dpZ (by omega) hM1 hMD hn hm hS hG hell hIH hnd_min hdisj_min hcomp_min
    hΔ_pos he_del_min he_X_min αf βf hspec hgoal

/-- Extract a trapped witness `(x, u, v, K_star, Ks₁)` for any trapped layer `h ∈ T_min`,
with exact gap-partition bounds `r_min + 2 ≤ x_u ≤ w*`, `2 ≤ y_v`, `y_v + r_min ≤ w*`, `w* + 2 ≤ x_u + y_v`. -/
lemma leaf3_minK_trapped_witness {N D h : ℕ} (_hD : 4 ≤ D) (hh2 : 2 ≤ h) (_hhD : h ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_min : List (Finset (Fin N))} {X_min : Finset (Fin N)}
    (hnd_min : Ks_min.Nodup) (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (htrap : ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) +
      layerW (shiftFam n m (d + ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card))
        (finsetAdd S (achievableSet Ks_min X_min)) 0) h <
      layerW (shiftFam n m d S 0) h) :
    ∃ (x u v : ℕ) (K_star : Finset (Fin N)) (Ks₁ : Finset (Finset (Fin N))),
      x ∈ S ∧ 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      K_star ∈ Ks_min ∧ Ks₁ ⊆ Ks_min.toFinset.erase K_star ∧
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2
      let w_star := K_star.card / 2
      let a := n.drop x
      let b := m.drop (d - x)
      let x_u := countGe (a.drop W₁) u
      let y_v := countGe (b.drop (W₂ + X_min.card)) v
      (a, b) ∈ shiftFam n m d S 0 ∧
      layerW (shiftFam n m d S 0) h = (W₁ + W₂ + X_min.card) + x_u + y_v - 1 ∧
      X_min.card + 2 ≤ x_u ∧ x_u ≤ w_star ∧ 2 ≤ y_v ∧ y_v + X_min.card ≤ w_star ∧
      w_star + 2 ≤ x_u + y_v := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks_min.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X_min.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks_min X_min)) 0
  have hw_eq : (Ks_min.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_min K hK); omega
  have hWh_pos : 1 ≤ layerW F h := by omega
  obtain ⟨x, hxS, u, v, hu1, hv1, huv, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ h) hWh_pos
  set a := n.drop x
  set b := m.drop (d - x)
  have hxd : x ≤ d := hS x hxS
  have hca_eq : countGe a u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
  have hcb_eq : countGe b v = countGe m v - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hca_pos : 1 ≤ countGe a u := by omega
  have hcb_pos : 1 ≤ countGe b v := by omega
  have hEq' : layerW F h = countGe a u + countGe b v - 1 := by
    dsimp only [F] at hEq ⊢; omega
  have hmem_ab : (a, b) ∈ F := by
    rw [mem_shiftFam_iff]
    refine ⟨?_, x, hxS, 0, le_rfl, ?_, ?_⟩
    · constructor
      · exact List.ne_nil_of_length_pos (by
          have : countGe a u ≤ a.length := List.length_filter_le ..
          dsimp only; omega)
      · exact List.ne_nil_of_length_pos (by
          have : countGe b v ≤ b.length := List.length_filter_le ..
          dsimp only; omega)
    · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
    · rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
  have hno_hit : ∀ y ∈ achievableSet Ks_min X_min, y < countGe a u → Δ - y < countGe b v → False := by
    intro y hyA hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem_ab hnd_min
      (fun K hK => (hcomp_min K hK).hodd) hyA (h := h) (u := u) (v := v) (by omega) (by omega) hya hyb
    change countGe a u + countGe b v - 1 ≤ Δ + layerW F' h at hdrop
    omega
  have hDelta_ach : Δ ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks_min.toFinset, Finset.Subset.rfl, X_min.card, le_rfl, by rw [List.sum_toFinset _ hnd_min, hw_eq]⟩
  have hca_le_Δ : countGe a u ≤ Δ := by
    by_contra hlt; push Not at hlt; exact hno_hit Δ hDelta_ach hlt (by omega)
  have hnot_ach : countGe a u - 1 ∉ achievableSet Ks_min X_min := fun hach =>
    hno_hit (countGe a u - 1) hach (by omega) (by omega)
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hW1_lt, hW1K_ge⟩ :=
    exists_gap_partition_of_not_achievable Ks_min hnd_min X_min (t_val := countGe a u - 1)
      (by omega) hnot_ach
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  have hDelta_split : Δ = W₁ + W₂ + X_min.card + w_star := by
    have hsum_all : ∑ K ∈ Ks_min.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd_min, hw_eq]
    have herase : w_star + ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks_min.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hW1r_ach : W₁ + X_min.card ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X_min.card, le_rfl, by simp [W₁]⟩
  have hcb_le_rem : countGe b v ≤ Δ - (W₁ + X_min.card) := by
    by_contra hlt; push Not at hlt; exact hno_hit (W₁ + X_min.card) hW1r_ach (by omega) hlt
  have hxu_eq : countGe (a.drop W₁) u = countGe a u - W₁ :=
    ns_countGe_drop_antitone (isValidFam_shiftFam hn hm d S 0 _ hmem_ab).1.2.2 W₁ u
  have hyv_eq : countGe (b.drop (W₂ + X_min.card)) v = countGe b v - (W₂ + X_min.card) :=
    ns_countGe_drop_antitone (isValidFam_shiftFam hn hm d S 0 _ hmem_ab).2.2.2 (W₂ + X_min.card) v
  refine ⟨x, u, v, K_star, Ks₁, hxS, hu1, hv1, by omega, hK_mem, hKs₁_sub, hmem_ab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [a, b, W₁, W₂, w_star, Δ, F] at hEq' hxu_eq hyv_eq hDelta_split hcb_le_rem hW1_lt hW1K_ge htrap ⊢; omega

/-- Non-fitting boundary witnesses and even-offset pack-triggered witnesses are automatically
zero-offset covered (`IsZOCoveredL3`). -/
lemma leaf3_minK_zo_of_nonfit_or_evenTrig {N D h : ℕ} (hD : 4 ≤ D) (hh2 : 2 ≤ h)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hG : ArrowsFam G F)
    {Ks_min : List (Finset (Fin N))} {X_min : Finset (Fin N)}
    (hnd_min : Ks_min.Nodup) (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    {a b : List ℕ} (hmem : (a, b) ∈ F) {u v : ℕ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u + v = h + 1)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks_min)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks_min.toFinset.erase K_star)
    (hWh_eq : layerW F h =
      ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card) +
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u +
      countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v - 1)
    (hxu_pos : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hxu_le : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u ≤ K_star.card / 2)
    (hyv_pos : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v)
    (hyv_le : countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v ≤ K_star.card / 2)
    (hcase :
      (u = 1 ∧ K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
        2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) ∨
      (v = 1 ∧ K_star.card < excessSum (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) +
        2 * (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)).length) ∨
      (2 ≤ u ∧ 2 ≤ v ∧ Even (u - 1) ∧ Even (v - 1) ∧
        (gap2Q (K_star.card / 2) (bdryDef G D K_star) u < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u ∨
         gap2Q (K_star.card / 2) (bdryDef G D K_star) v <
           countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v))) :
    IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks_min) X_min)
      ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) F h := by
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  set Δ := (Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card
  set H := deleteVertsEdges (delIntEdgesList G Ks_min) X_min
  have ha_v : IsValidSeq a := (hF_val _ hmem).1
  have hb_v : IsValidSeq b := (hF_val _ hmem).2
  have hArr := hG (a, b) hmem
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp_min K_star hK_mem); omega
  have hΔ_eq : Δ = W₁ + W₂ + X_min.card + w_star := by
    have hw_eq : (Ks_min.map (fun K => K.card / 2)).sum = (Ks_min.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_min K hK); omega
    have hsum_all : ∑ K ∈ Ks_min.toFinset, K.card / 2 = (Ks_min.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ hnd_min, hw_eq]
    have herase : w_star + ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 =
        (Ks_min.map (fun K => (K.card - 1) / 2)).sum := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks_min.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    dsimp only [Δ]; omega
  rcases hcase with ⟨hu_eq, hnot⟩ | ⟨hv_eq, hnot⟩ | ⟨hu2, hv2, heu, hev, htrig⟩
  · subst hu_eq
    have hv_eq : v = h := by omega
    rw [hv_eq] at hWh_eq hyv_pos hyv_le
    have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop ha_v W₁ (by
      have := List.length_filter_le (fun z => decide (1 ≤ z)) (a.drop W₁)
      change countGe (a.drop W₁) 1 ≤ (a.drop W₁).length at this
      rw [List.length_drop] at this; omega)
    have hcg1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := ns_countGe_one_eq_length ha'_v
    have hu43 := u43_m_obstruction_symm ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hh2 hyv_pos hnot
    have hcap := starPackCap_le_half ha'_v w_star
    rw [← hK_card] at hcap
    refine ⟨0, h - 1, by omega, Or.inl rfl, ?_⟩
    dsimp only [W₁, W₂, w_star, H, Δ] at hu43 hWh_eq hΔ_eq hcg1 hcap ⊢; omega
  · subst hv_eq
    have hu_eq : u = h := by omega
    rw [hu_eq] at hWh_eq hxu_pos hxu_le
    have hb'_v : IsValidSeq (b.drop (W₂ + X_min.card)) := isValidSeq_drop hb_v (W₂ + X_min.card) (by
      have := List.length_filter_le (fun z => decide (1 ≤ z)) (b.drop (W₂ + X_min.card))
      change countGe (b.drop (W₂ + X_min.card)) 1 ≤ (b.drop (W₂ + X_min.card)).length at this
      rw [List.length_drop] at this; omega)
    have hcg1 : countGe (b.drop (W₂ + X_min.card)) 1 = (b.drop (W₂ + X_min.card)).length := ns_countGe_one_eq_length hb'_v
    have hu43 := u43_m_obstruction ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hh2 hxu_pos hnot
    have hcap := starPackCap_le_half hb'_v w_star
    rw [← hK_card] at hcap
    refine ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), ?_⟩
    dsimp only [W₁, W₂, w_star, H, Δ] at hu43 hWh_eq hΔ_eq hcg1 hcap ⊢; omega
  · have hbstar_deg : ∑ x ∈ K_star, (delIntEdgesList G Ks_min).degree x ≤ bdryDef G D K_star :=
      sum_degree_delIntEdgesList_le_bdryDef hK_mem ((hcomp_min K_star hK_mem).toSmallBdryComp_one (by omega))
    refine ⟨u - 1, v - 1, by omega, Or.inr (Or.inr ⟨heu, hev⟩), ?_⟩
    rcases htrig with hxgt | hygt
    · have h43 := lemma43_q_obstruction ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hbstar_deg hu2 hv1 hxgt hyv_pos
      dsimp only [W₁, W₂, w_star, H, Δ] at h43 hWh_eq hΔ_eq hxgt hxu_le ⊢
      omega
    · have h43 := lemma43_q_obstruction_symm ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hbstar_deg hu1 hv2 hygt hxu_pos
      dsimp only [W₁, W₂, w_star, H, Δ] at h43 hWh_eq hΔ_eq hygt hyv_le ⊢
      omega

end Erdos561
