module

public import Erdos561.Gap3.Core.Gap3CaseII

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 6. Trapped-Layer Gap Partition Extraction -/

/-- **Trapped-Layer Gap Partition Extraction (`gap_partition_of_trappedLayer`)**:
For any `h ∈ trappedLayers D Δ F F'`, extracts an achiever `(a, b) ∈ F`, indices `u, v ≥ 1`
(`u + v = h + 1`), and a gap partition `(K*, Ks₁)` of `Ks` (`W₁ + w* + W₂ + r = Δ`) with:
- `a' := a.drop W₁`, `b' := b.drop (W₂ + r)`,
- `r + 2 ≤ countGe a' u ≤ w*` and `2 ≤ countGe b' v ≤ w* - r`,
- `layerW F h = (Δ - w*) + (countGe a' u + countGe b' v - 1)`,
- `layerW F' h + w* < countGe a' u + countGe b' v - 1`,
- `layerW F' h + 2 ≤ w*` and `layerW F h ≤ Δ + w* - 1`! -/
theorem gap_partition_of_trappedLayer {N D : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (_hodd : ∀ K ∈ Ks, K.card = 2 * (K.card / 2) + 1)
    (X : Finset (Fin N))
    {h : ℕ}
    (hhT : h ∈ trappedLayers D ((Ks.map (fun K => K.card / 2)).sum + X.card)
      (shiftFam n m d S k)
      (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) k)) :
    let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
    let F := shiftFam n m d S k
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k
    ∃ a b : List ℕ, (a, b) ∈ F ∧
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w_star := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      let a' := a.drop W₁
      let b' := b.drop (W₂ + X.card)
      W₁ + w_star + W₂ + X.card = Δ ∧
      X.card + 2 ≤ countGe a' u ∧ countGe a' u ≤ w_star ∧
      2 ≤ countGe b' v ∧ countGe b' v ≤ w_star - X.card ∧
      layerW F h = (W₁ + W₂ + X.card) + (countGe a' u + countGe b' v - 1) ∧
      layerW F' h + w_star < countGe a' u + countGe b' v - 1 ∧
      layerW F' h + 2 ≤ w_star ∧
      layerW F h ≤ Δ + w_star - 1 := by
  intro Δ F F'
  have hF_val := isValidFam_shiftFam hn hm d S k
  have hF'_val := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) k
  rcases mem_trappedLayers_iff.mp hhT with ⟨hhI, htrap⟩
  have hh1 : 1 ≤ h := by have := (Finset.mem_Icc.mp hhI).1; omega
  have hWh_pos : 1 ≤ layerW F h := by dsimp only [F, F', Δ] at htrap ⊢; omega
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : layerW F h = 0 := by rw [hemp]; unfold layerW; simp [lenFam]
    omega
  obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F hFne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  have hWh_eq : layerW F h = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF_val h hh1, hpmax]
  have ha_val : IsValidSeq a := (hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (hF_val (a, b) hmem).2
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved ha_val hb_val (h := h) hh1 (by omega)
  rw [← hWh_eq] at hWeq
  obtain ⟨_, x₀, hx₀S, c, hc, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp hmem
  dsimp only at ha_eq hb_eq
  have hx₀d := hS x₀ hx₀S
  have htrap' : Δ + layerW F' h < layerW F h := htrap
  have hsum_gt : Δ + layerW F' h < countGe a u + countGe b v - 1 := by rw [← hWeq]; exact htrap'
  -- Any `y ∈ achievableSet Ks X` CANNOT satisfy `Δ - countGe b v < y < countGe a u`!
  have hno_ach : ∀ y ∈ achievableSet Ks X, ¬ (Δ - countGe b v < y ∧ y < countGe a u) := by
    rintro y hyA ⟨hlo, hhi⟩
    have hy_le : y ≤ Δ := achievableSet_le_delta hnd hyA
    have ha_y_ne : a.drop y ≠ [] := by
      intro hnil
      have h0 : countGe (a.drop y) u = 0 := by rw [hnil]; simp [countGe]
      rw [ns_countGe_drop_antitone ha_val.2.2 y u] at h0; omega
    have hb_y_ne : b.drop (Δ - y) ≠ [] := by
      intro hnil
      have h0 : countGe (b.drop (Δ - y)) v = 0 := by rw [hnil]; simp [countGe]
      rw [ns_countGe_drop_antitone hb_val.2.2 (Δ - y) v] at h0; omega
    have hmem' : (a.drop y, b.drop (Δ - y)) ∈ F' := by
      rw [mem_shiftFam_iff]
      refine ⟨⟨ha_y_ne, hb_y_ne⟩, x₀ + y, mem_finsetAdd_iff.mpr ⟨x₀, hx₀S, y, hyA, rfl⟩, c, hc, ?_, ?_⟩
      · change a.drop y = dropSeqIter (n.drop (x₀ + y)) c
        rw [ha_eq, ← dropSeqIter_drop_comm hn.2.2 x₀ c, List.drop_drop,
            dropSeqIter_drop_comm hn.2.2 (x₀ + y) c]
      · change b.drop (Δ - y) = dropSeqIter (m.drop (d + Δ - (x₀ + y))) (k - c)
        rw [hb_eq, ← dropSeqIter_drop_comm hm.2.2 (d - x₀) (k - c), List.drop_drop,
            dropSeqIter_drop_comm hm.2.2 (d - x₀ + (Δ - y)) (k - c)]
        congr 2; omega
    have hcg_a' : countGe (a.drop y) u = countGe a u - y := ns_countGe_drop_antitone ha_val.2.2 y u
    have hcg_b' : countGe (b.drop (Δ - y)) v = countGe b v - (Δ - y) :=
      ns_countGe_drop_antitone hb_val.2.2 (Δ - y) v
    have hW'_ge : countGe (a.drop y) u + countGe (b.drop (Δ - y)) v - 1 ≤ layerW F' h := by
      rw [layerW_eq_sup_singleton hF'_val h hh1]
      refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem')
      have h1a : 1 ≤ countGe (a.drop y) u := by rw [hcg_a']; omega
      have h1b : 1 ≤ countGe (b.drop (Δ - y)) v := by rw [hcg_b']; omega
      have hge := layerW_singleton_ge_of_countGe (hF'_val _ hmem').1 (hF'_val _ hmem').2 h1a h1b
      have huv' : u + v - 1 = h := by omega
      rwa [huv'] at hge
    omega
  -- Check `0 ∈ achievableSet Ks X` and `Δ ∈ achievableSet Ks X`!
  have h0_ach : 0 ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hΔ_ach : Δ ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨Ks.toFinset, Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd]⟩
  have hzb_le : countGe b v ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hb_drop_ne : b.drop Δ ≠ [] := by
      intro hnil
      have h0 : countGe (b.drop Δ) v = 0 := by rw [hnil]; simp [countGe]
      rw [ns_countGe_drop_antitone hb_val.2.2 Δ v] at h0; omega
    have hmem' : (a, b.drop Δ) ∈ F' := by
      rw [mem_shiftFam_iff]
      refine ⟨⟨ha_val.1, hb_drop_ne⟩, x₀, mem_finsetAdd_iff.mpr ⟨x₀, hx₀S, 0, h0_ach, by omega⟩, c, hc, ha_eq, ?_⟩
      change b.drop Δ = dropSeqIter (m.drop (d + Δ - x₀)) (k - c)
      rw [hb_eq, ← dropSeqIter_drop_comm hm.2.2 (d - x₀) (k - c), List.drop_drop,
          dropSeqIter_drop_comm hm.2.2 (d - x₀ + Δ) (k - c)]
      congr 2; omega
    have hcg_b' : countGe (b.drop Δ) v = countGe b v - Δ := ns_countGe_drop_antitone hb_val.2.2 Δ v
    have h1b' : 1 ≤ countGe (b.drop Δ) v := by rw [hcg_b']; omega
    have hW'_ge : countGe a u + countGe (b.drop Δ) v - 1 ≤ layerW F' h := by
      rw [layerW_eq_sup_singleton hF'_val h hh1]
      refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem')
      have hge := layerW_singleton_ge_of_countGe (hF'_val _ hmem').1 (hF'_val _ hmem').2 hAu h1b'
      have huv' : u + v - 1 = h := by omega
      rwa [huv'] at hge
    omega
  have hΔ_pos : 1 ≤ Δ := by omega
  have hza_le : countGe a u ≤ Δ := by
    by_contra hgt; push Not at hgt
    exact hno_ach Δ hΔ_ach ⟨by omega, hgt⟩
  have hnot_za1 : countGe a u - 1 ∉ achievableSet Ks X := fun hmem_a =>
    hno_ach (countGe a u - 1) hmem_a ⟨by omega, by omega⟩
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hw_ge, hW1_lt, hW1_hi⟩ :=
    exists_gap_partition_of_not_achievable Ks hnd X (by omega : countGe a u - 1 ≤ Δ) hnot_za1
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  have hsum_all : W₁ + w_star + W₂ + X.card = Δ := by
    have h1 : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    have h2 : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = ∑ K ∈ Ks.toFinset, K.card / 2 :=
      Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    rw [List.sum_toFinset _ hnd] at h2
    dsimp only [Δ]; omega
  -- Also `W₁ + X.card ∈ achievableSet Ks X`, so `W₁ + X.card ≤ Δ - countGe b v`!
  have hW1r_ach : W₁ + X.card ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨Ks₁, fun K hK => Finset.mem_of_mem_erase (hKs₁_sub hK), X.card, le_rfl, rfl⟩
  have hzb_bound : countGe b v ≤ W₂ + w_star := by
    by_contra hgt; push Not at hgt
    exact hno_ach (W₁ + X.card) hW1r_ach ⟨by omega, by omega⟩
  have hcg_a' : countGe (a.drop W₁) u = countGe a u - W₁ := ns_countGe_drop_antitone ha_val.2.2 W₁ u
  have hcg_b' : countGe (b.drop (W₂ + X.card)) v = countGe b v - (W₂ + X.card) :=
    ns_countGe_drop_antitone hb_val.2.2 (W₂ + X.card) v
  refine ⟨a, b, hmem, u, v, hu1, hv1, huv, K_star, hK_mem, Ks₁, hKs₁_sub, hsum_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change X.card + 2 ≤ countGe (a.drop W₁) u; omega
  · change countGe (a.drop W₁) u ≤ w_star; omega
  · change 2 ≤ countGe (b.drop (W₂ + X.card)) v; omega
  · change countGe (b.drop (W₂ + X.card)) v ≤ w_star - X.card; omega
  · change layerW F h = (W₁ + W₂ + X.card) + (countGe (a.drop W₁) u + countGe (b.drop (W₂ + X.card)) v - 1); omega
  · change layerW F' h + w_star < countGe (a.drop W₁) u + countGe (b.drop (W₂ + X.card)) v - 1; omega
  · change layerW F' h + 2 ≤ w_star; omega
  · change layerW F h ≤ Δ + w_star - 1; omega

end Erdos561
