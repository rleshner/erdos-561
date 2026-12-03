module

public import Erdos561.Step3.Step3Closure

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### Part 1: Structural & Combinatorial Helper Lemmas -/

/-- Exact boundary-deficit and edge-constant identity:
`2 * e_const + b_tot = D * Ks.length`, and `2 * w_tot ≥ D * Ks.length` (with `2 * w_tot ≥ (D + 1) * Ks.length` if `Odd D`),
so `e_const ≤ w_tot` and `2 * Ks.length ≤ w_tot` for `D ≥ 3`. -/
lemma lovasz_nonshift_arith {N D α β : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (Ks.map (bdryDef G D)).sum =
      D * Ks.length ∧
    D * Ks.length ≤ 2 * (Ks.map (fun K => (K.card - 1) / 2)).sum ∧
    2 * Ks.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum ∧
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := hcomp K (List.mem_cons_self ..)
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    have hcard := lovaszComp_card_eq hK
    have hge := hK.hge
    have hble := hK.hb_le
    have hpar := hK.hb_par
    have hwK : 2 ≤ (K.card - 1) / 2 := by
      by_cases hD3 : D = 3
      · have hodd := hK.hge_odd (by rw [hD3]; exact ⟨1, rfl⟩); omega
      · omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hDmul : D * (L.length + 1) = D * L.length + D := by ring
    omega

/-- Unpacking `hnonshift`: there exists `K₁ ∈ Ks` with `r + 2 ≤ K₁.card / 2`, and either
`w_tot + r + 2 ≤ 2 * (K₁.card / 2)` OR there exists `K₂ ∈ Ks` with `K₂ ≠ K₁` and `r + 2 ≤ K₂.card / 2`.
In particular, `r + 2 ≤ w_tot`. -/
lemma nonshift_extract {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (_hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (r : ℕ)
    (hnonshift : ¬ ((∀ K ∈ Ks, K.card / 2 ≤ r + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + r + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ r + 1))) :
    ∃ K₁ ∈ Ks,
      r + 2 ≤ K₁.card / 2 ∧
      r + 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + r + 2 ≤ 2 * (K₁.card / 2) ∨
        ∃ K₂ ∈ Ks, K₂ ≠ K₁ ∧ r + 2 ≤ K₂.card / 2 ∧
          2 * (r + 2) ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum) := by
  have hw_eq := lovasz_sum_half_eq Ks hcomp
  have hnot1 : ¬ (∀ K ∈ Ks, K.card / 2 ≤ r + 1) := fun h => hnonshift (Or.inl h)
  have hnot2 : ¬ (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + r + 1 ∧
      ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ r + 1) := fun h => hnonshift (Or.inr h)
  push Not at hnot1 hnot2
  obtain ⟨K₀, hK₀, hK₀_gt⟩ := hnot1
  have hKne_fs : Ks.toFinset.Nonempty := ⟨K₀, List.mem_toFinset.mpr hK₀⟩
  obtain ⟨K₁, hK₁_fs, hK₁_max⟩ := Finset.exists_max_image Ks.toFinset (fun K => K.card / 2) hKne_fs
  have hK₁ : K₁ ∈ Ks := List.mem_toFinset.mp hK₁_fs
  have hK₁_ge : r + 2 ≤ K₁.card / 2 := by
    have := hK₁_max K₀ (List.mem_toFinset.mpr hK₀); omega
  have hK₁_le_sum : K₁.card / 2 ≤ (Ks.map (fun K => K.card / 2)).sum := by
    rw [← List.sum_toFinset _ hnd]
    exact Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2) (fun _ _ => Nat.zero_le _) hK₁_fs
  refine ⟨K₁, hK₁, hK₁_ge, by omega, ?_⟩
  by_cases hbig : (Ks.map (fun K => (K.card - 1) / 2)).sum + r + 2 ≤ 2 * (K₁.card / 2)
  · exact Or.inl hbig
  · right
    have hle : 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + r + 1 := by omega
    obtain ⟨K₂, hK₂, hne, hgt⟩ := hnot2 K₁ hK₁ hle
    have hK₂_fs : K₂ ∈ Ks.toFinset := List.mem_toFinset.mpr hK₂
    have hpair : K₁.card / 2 + K₂.card / 2 ≤ (Ks.map (fun K => K.card / 2)).sum := by
      rw [← List.sum_toFinset _ hnd]
      have hsub : ({K₁, K₂} : Finset (Finset (Fin N))) ⊆ Ks.toFinset :=
        Finset.insert_subset hK₁_fs (Finset.singleton_subset_iff.mpr hK₂_fs)
      have hle2 := Finset.sum_le_sum_of_subset (f := fun K : Finset (Fin N) => K.card / 2) hsub
      rw [Finset.sum_pair (Ne.symm hne)] at hle2
      exact hle2
    exact ⟨K₂, hK₂, hne, by omega, by omega⟩

/-- For `4 ≤ D` in Branch II (`hno_b1`), we always have `k = 0`! -/
lemma dkFam_branch2_k_eq_zero {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hno_b1 : ∀ p ∈ dkFam n m d k, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d k)
    (ha_star2 : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) = 2)
    (hb_starD : b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) = D) :
    k = 0 := by
  have hDsub : ellFam (dkFam n m d k) 2 - 1 = D := by omega
  rcases Nat.even_or_odd D with hev | hodd
  · exact dkFam_even_D_k_zero hn hm hG (by omega) (by rw [hDsub]; exact hdeg) (by rw [hDsub]; exact hev)
  · by_contra hk0
    have hD5 : 5 ≤ D := by rcases hodd with ⟨t, ht⟩; omega
    have h1 := isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1
    have h2 := isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2
    obtain ⟨q, hqF, hq1, hq2, hq_a, hq_b⟩ :=
      dkFam_odd_D_ge5_branch1 hn hm hG (by omega) (by rw [hDsub]; exact hdeg) (by omega)
        hmem_star h1 h2 ha_star2 (by rw [hDsub]; exact hb_starD)
    have hq_b' : q.2[0]'hq2 = D - 1 := by omega
    exact hno_b1 q hqF hq1 hq2 (by omega) ⟨by omega, by omega⟩

/-- Summed domination bounds on `Ks`:
1. Lower bound: `2 * w_tot + Ks.length ≤ (D + 1) * γ_tot`.
2. Upper bound for `4 ≤ D`: `γ_tot + ((D - 2) / 2) * Ks.length ≤ w_tot`.
3. Upper bound for `D = 3`: `γ_tot ≤ w_tot`, and if some `K ∈ Ks` has `3 ≤ K.card / 2`, then `γ_tot + 1 ≤ w_tot`. -/
lemma lovasz_dom_sum_bounds {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K) :
    (2 * (Ks.map (fun K => (K.card - 1) / 2)).sum + Ks.length ≤
      (D + 1) * (Ks.map (domNumOn G)).sum) ∧
    (4 ≤ D → (Ks.map (domNumOn G)).sum + ((D - 2) / 2) * Ks.length ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum) ∧
    (D = 3 → (Ks.map (domNumOn G)).sum ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum ∧
      ((∃ K ∈ Ks, 3 ≤ (K.card - 1) / 2) →
        (Ks.map (domNumOn G)).sum + 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum)) := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := hcomp K (List.mem_cons_self ..)
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    have hcard := lovaszComp_card_eq hK
    have hdeg_in : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
      rw [← hK.hdeg_G v hv, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun u hu => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2)
    have hlbK := dom_lower_bound_deg G K hdeg_in
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · have hmul : (D + 1) * (domNumOn G K + (L.map (domNumOn G)).sum) =
          (D + 1) * domNumOn G K + (D + 1) * (L.map (domNumOn G)).sum := Nat.mul_add _ _ _
      omega
    · intro hD4
      have hdefK : ∑ v ∈ K, (D - degIn G K v) ≤ D - 1 := by
        change bdryDef G D K ≤ D - 1; have := hK.hb_le; omega
      have hubK := small_comp_domination hD4 G K hcard hK.hge hdeg_in hdefK
      have hge_w : (D - 2) / 2 ≤ (K.card - 1) / 2 := by have := hK.hge; omega
      have hih2 := hih.2.1 hD4
      have hmul : (D - 2) / 2 * (L.length + 1) = (D - 2) / 2 * L.length + (D - 2) / 2 := by ring
      omega
    · intro hD3
      subst hD3
      have hih3 := hih.2.2 rfl
      have hnoiso : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := fun v hv => by
        have hdef : 3 - degIn G K v ≤ bdryDef G 3 K :=
          Finset.single_le_sum (f := fun x => 3 - degIn G K x) (fun _ _ => Nat.zero_le _) hv
        have hpos : 0 < degIn G K v := by have := hK.hb_le; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      have hore : 2 * domNumOn G K ≤ K.card := ore_domination_le_half G K hnoiso
      have hleK : domNumOn G K ≤ (K.card - 1) / 2 := by omega
      refine ⟨by omega, ?_⟩
      rintro ⟨C, hC, hwC⟩
      rcases List.mem_cons.mp hC with rfl | hCL
      · have hcb := cubic_bridge_domination_full G C hK hcard hwC
        omega
      · have := hih3.2 ⟨C, hCL, hwC⟩
        omega

/-- For every `D ≥ 3` in Branch II, `layerW F (D + 1) ≤ X.card + γ_tot` (via `exact_hitting_deg_D_uncond`). -/
lemma layerW_top_le_r_add_gam {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hell : ellFam F 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hno_b1 : ∀ p ∈ F, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2))
    (Ks : List (Finset (Fin N))) (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    layerW F (D + 1) ≤ X.card + (Ks.map (domNumOn G)).sum := by
  refine layerW_le_of_forall_mem hF (by omega) (fun p hp => ?_)
  by_cases hpos : 1 ≤ layerW ({p} : Finset (List ℕ × List ℕ)) (D + 1)
  · have hp1 := (hF p hp).1; have hp2 := (hF p hp).2
    have h01 := isValidSeq_length_pos hp1; have h02 := isValidSeq_length_pos hp2
    obtain ⟨hhead1, hhead2⟩ := head_le_of_arrows_deg_le hp1 hp2 hdeg (hG p hp)
    have hsum_le : p.1[0]'h01 + p.2[0]'h02 - 1 ≤ D + 1 := by
      have h1 : p.1[0]'h01 + p.2[0]'h02 - 1 ≤ ellPair p.1 p.2 2 := by
        simpa [ellPair] using le_ell_of_add (n := fun i => p.1[i]) (m := fun j => p.2[j]) ⟨0, h01⟩ ⟨0, h02⟩ rfl
      have h2 : ellPair p.1 p.2 2 ≤ ellFam F 2 := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hp
      omega
    obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ := layerW_singleton_achieved hp1 hp2 (by omega) hpos
    have hu_le : u ≤ p.1[0]'h01 := by
      rw [countGe_eq_card_fin] at hAu
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hAu
      exact le_trans (Finset.mem_filter.mp hi).2
        (isValidSeq_antitone hp1 (show (⟨0, h01⟩ : Fin p.1.length) ≤ i from Nat.zero_le _))
    have hv_le : v ≤ p.2[0]'h02 := by
      rw [countGe_eq_card_fin] at hBv
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hBv
      exact le_trans (Finset.mem_filter.mp hj).2
        (isValidSeq_antitone hp2 (show (⟨0, h02⟩ : Fin p.2.length) ≤ j from Nat.zero_le _))
    have hsum_eq : p.1[0]'h01 + p.2[0]'h02 = D + 2 := by omega
    have hnot3 : ¬ (3 ≤ p.1[0]'h01 ∧ 3 ≤ p.2[0]'h02) := hno_b1 p hp h01 h02 hsum_eq
    have huv_cases : (u = 2 ∧ v = D) ∨ (u = D ∧ v = 2) := by omega
    rw [hWeq]
    rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hhit := exact_hitting_deg_D_uncond hD hp1 (hG p hp) hBv Ks hcomp X hHdeg
      have hle : countGe p.1 2 ≤ p.1.length := List.length_filter_le _ _
      omega
    · have hhit := exact_hitting_deg_D_uncond hD hp2 (arrows_symm (hG p hp)) hAu Ks hcomp X hHdeg
      have hle : countGe p.2 2 ≤ p.2.length := List.length_filter_le _ _
      omega
  · omega

/-- Boundary-edge floor: `D * w_tot + e_const + (b_tot + 1) / 2 ≤ G.edgeSet.ncard`. -/
lemma bdry_floor_edge_bound {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard) :
    D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ((Ks.map (bdryDef G D)).sum + 1) / 2 ≤ G.edgeSet.ncard := by
  have hb := bdry_edges_le_twice_Grem G D α β Ks hdisj hcomp
  omega

/-- Family-level Component-Split Arrowing for `dkFam`:
for ANY `Ks_R ⊆ Ks.toFinset` with `wR := ∑ K ∈ Ks_R, K.card / 2` and `wB := ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2`,
`delIntEdgesList G Ks` arrows `dkFam (n.drop wR) (m.drop wB) d k`! -/
theorem ns_arrowsFam_dkFam_comp_split {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (_hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset) :
    ArrowsFam (delIntEdgesList G Ks)
      (dkFam (n.drop (∑ K ∈ Ks_R, K.card / 2))
             (m.drop (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2)) d k) := by
  set wR := ∑ K ∈ Ks_R, K.card / 2
  set wB := ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2
  set G_rem := delIntEdgesList G Ks
  intro p hp
  rcases mem_dkFam_iff.mp hp with ⟨⟨hp1_ne, hp2_ne⟩, x, c, hxd, hck, hp1_eq, hp2_eq⟩
  have ha_eq : p.1 = (dropSeqIter (n.drop x) c).drop wR := by
    rw [hp1_eq, List.drop_drop, add_comm wR x, ← List.drop_drop, dropSeqIter_drop_comm hn.2.2.drop]
  have hb_eq : p.2 = (dropSeqIter (m.drop (d - x)) (k - c)).drop wB := by
    rw [hp2_eq, List.drop_drop, add_comm wB (d - x), ← List.drop_drop, dropSeqIter_drop_comm hm.2.2.drop]
  set a := dropSeqIter (n.drop x) c
  set b := dropSeqIter (m.drop (d - x)) (k - c)
  have ha_ne : a ≠ [] := by intro h; rw [h, List.drop_nil] at ha_eq; exact hp1_ne ha_eq
  have hb_ne : b ≠ [] := by intro h; rw [h, List.drop_nil] at hb_eq; exact hp2_ne hb_eq
  have hab_mem : (a, b) ∈ dkFam n m d k :=
    mem_dkFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x, c, hxd, hck, rfl, rfl⟩
  have hArr_ab : Arrows G (starForestL a) (starForestL b) := hG (a, b) hab_mem
  have hval := isValidFam_dkFam hn hm d k (a, b) hab_mem
  have ha_len : wR < a.length := by
    by_contra hge; push Not at hge
    exact hp1_ne (ha_eq.trans (List.drop_eq_nil_iff.mpr (by omega)))
  have hb_len : wB < b.length := by
    by_contra hge; push Not at hge
    exact hp2_ne (hb_eq.trans (List.drop_eq_nil_iff.mpr (by omega)))
  -- Apply `arrows_of_comp_bipartition` with `X = ∅`!
  have hcb := arrows_of_comp_bipartition hval.1 hval.2 hArr_ab Ks hdisj ∅ Ks_R hKsR ∅ Subset.rfl
    (by simp; exact ha_len) (by simp; exact hb_len)
  have hdel0 : deleteVertsEdges (delIntEdgesList G Ks) ∅ = delIntEdgesList G Ks := by
    ext u v; simp [deleteVertsEdges]
  have h1eq : a.drop ((∑ K ∈ Ks_R, K.card / 2) + (∅ : Finset (Fin N)).card) = p.1 := by
    simpa [wR] using ha_eq.symm
  have h2eq : b.drop ((∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + ((∅ : Finset (Fin N)) \ ∅).card) = p.2 := by
    simpa [wB] using hb_eq.symm
  rw [hdel0] at hcb
  rcases p with ⟨p1, p2⟩
  dsimp only at h1eq h2eq ⊢
  subst h1eq; subst h2eq
  exact hcb

/-- Strict `targetLFam` drop when dropping `wR` from `n` and `wB` from `m` (with `1 ≤ wR + wB`,
`n.drop wR ≠ []`, `m.drop wB ≠ []`) and optionally shifting `d ↦ d + r`! -/
lemma ns_targetLFam_dkFam_drop_lt {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k wR wB r : ℕ} (hne_F : (dkFam n m d k).Nonempty)
    (hw : 1 ≤ wR + wB)
    (_hn' : n.drop wR ≠ []) (_hm' : m.drop wB ≠ []) :
    targetLFam (dkFam (n.drop wR) (m.drop wB) (d + r) k) < targetLFam (dkFam n m d k) := by
  set F := dkFam n m d k
  set F' := dkFam (n.drop wR) (m.drop wB) (d + r) k
  have hF := isValidFam_dkFam hn hm d k
  have hdrop_mem : ∀ q ∈ F', ∃ (a b : List ℕ) (da db : ℕ),
      (a, b) ∈ F ∧ 1 ≤ da + db ∧ q.1 = a.drop da ∧ q.2 = b.drop db := by
    intro q hq
    rcases mem_dkFam_iff.mp hq with ⟨⟨hq1_ne, hq2_ne⟩, x, c, hxd, hck, hq1_eq, hq2_eq⟩
    set x₀ := min x d
    set da := wR + (x - x₀)
    set db := wB + ((d + r - x) - (d - x₀))
    set a := dropSeqIter (n.drop x₀) c
    set b := dropSeqIter (m.drop (d - x₀)) (k - c)
    have hq1_a : q.1 = a.drop da := by
      rw [hq1_eq, List.drop_drop]
      have h1 : wR + x = x₀ + da := by dsimp only [x₀, da]; omega
      rw [h1, ← List.drop_drop, dropSeqIter_drop_comm hn.2.2.drop]
    have hq2_b : q.2 = b.drop db := by
      rw [hq2_eq, List.drop_drop]
      have h2 : wB + (d + r - x) = (d - x₀) + db := by dsimp only [x₀, db]; omega
      rw [h2, ← List.drop_drop, dropSeqIter_drop_comm hm.2.2.drop]
    have ha_ne : a ≠ [] := by intro h; rw [h, List.drop_nil] at hq1_a; exact hq1_ne hq1_a
    have hb_ne : b ≠ [] := by intro h; rw [h, List.drop_nil] at hq2_b; exact hq2_ne hq2_b
    exact ⟨a, b, da, db, mem_dkFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x₀, c, Nat.min_le_right x d, hck, rfl, rfl⟩,
      by dsimp only [da, db]; omega, hq1_a, hq2_b⟩
  have hlen_lt : ∀ q ∈ F', q.1.length + q.2.length - 1 < lenFam F := by
    intro q hq
    obtain ⟨a, b, da, db, hp_mem, hpos_d, hq1_a, hq2_b⟩ := hdrop_mem q hq
    have hlen_p : a.length + b.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hp_mem
    have hq1_len : q.1.length = a.length - da := by rw [hq1_a, List.length_drop]
    have hq2_len : q.2.length = b.length - db := by rw [hq2_b, List.length_drop]
    have hq1_pos : 1 ≤ q.1.length := List.length_pos_iff.mpr (mem_dkFam_iff.mp hq).1.1
    have hq2_pos : 1 ≤ q.2.length := List.length_pos_iff.mpr (mem_dkFam_iff.mp hq).1.2
    omega
  have hell_le : ∀ t, ellFam F' t ≤ ellFam F t := by
    intro t
    unfold ellFam
    refine Finset.sup_le (fun q hq => ?_)
    obtain ⟨a, b, da, db, hp_mem, _, hq1_a, hq2_b⟩ := hdrop_mem q hq
    have hval := hF (a, b) hp_mem
    have hle_ab : ellPair q.1 q.2 t ≤ ellPair a b t := by
      unfold ellPair ell
      refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
      have hlen1 : q.1.length = a.length - da := by rw [hq1_a, List.length_drop]
      have hlen2 : q.2.length = b.length - db := by rw [hq2_b, List.length_drop]
      have hi_lt : i.val < a.length := by have := i.isLt; omega
      have hj_lt : j.val < b.length := by have := j.isLt; omega
      have hmem : ((⟨i.val, hi_lt⟩ : Fin a.length), (⟨j.val, hj_lt⟩ : Fin b.length)) ∈
          Finset.univ.filter (fun ij : Fin a.length × Fin b.length => ij.1.val + 1 + (ij.2.val + 1) = t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
      have hsup := Finset.le_sup (f := fun ij : Fin a.length × Fin b.length => a[ij.1] + b[ij.2] - 1) hmem
      have hqa : q.1[i.val] ≤ a[i.val]'hi_lt := by
        have hdrop_elem : (a.drop da)[i.val]'(by rw [← hq1_a]; exact i.isLt) =
            a[da + i.val]'(by have := i.isLt; omega) := List.getElem_drop
        have hq1_i : q.1[i.val] = a[da + i.val]'(by have := i.isLt; omega) := by
          simp [hq1_a]
        rw [hq1_i]
        exact isValidSeq_antitone hval.1
          (show (⟨i.val, hi_lt⟩ : Fin a.length) ≤ ⟨da + i.val, by have := i.isLt; omega⟩ from Fin.mk_le_mk.mpr (by omega))
      have hqb : q.2[j.val] ≤ b[j.val]'hj_lt := by
        have hdrop_elem : (b.drop db)[j.val]'(by rw [← hq2_b]; exact j.isLt) =
            b[db + j.val]'(by have := j.isLt; omega) := List.getElem_drop
        have hq2_j : q.2[j.val] = b[db + j.val]'(by have := j.isLt; omega) := by
          simp [hq2_b]
        rw [hq2_j]
        exact isValidSeq_antitone hval.2
          (show (⟨j.val, hj_lt⟩ : Fin b.length) ≤ ⟨db + j.val, by have := j.isLt; omega⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [Fin.getElem_fin] at hsup ⊢; omega
    have hsupF : ellPair a b t ≤ F.sup (fun p : List ℕ × List ℕ => ellPair p.1 p.2 t) :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => ellPair p.1 p.2 t) hp_mem
    exact le_trans hle_ab hsupF
  have hlenF_pos : 1 ≤ lenFam F := by
    obtain ⟨p, hp⟩ := hne_F
    have h1 := isValidSeq_length_pos (hF p hp).1; have h2 := isValidSeq_length_pos (hF p hp).2
    have := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at this; omega
  have hlenF'_lt : lenFam F' < lenFam F := by
    by_cases hemp : F' = ∅
    · have h0 : lenFam (∅ : Finset (List ℕ × List ℕ)) = 0 := rfl
      rw [hemp, h0]; omega
    · obtain ⟨q, hq, hqmax⟩ := Finset.exists_mem_eq_sup F' (Finset.nonempty_iff_ne_empty.mpr hemp)
        (fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1)
      change lenFam F' = q.1.length + q.2.length - 1 at hqmax
      rw [hqmax]; exact hlen_lt q hq
  rw [targetLFam_eq_sum_of_ge (M := lenFam F + 1) (by omega),
      targetLFam_eq_sum_of_ge (M := lenFam F + 1) le_rfl]
  refine Finset.sum_lt_sum (fun t _ => hell_le t) ⟨lenFam F + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
  rw [ellFam_eq_zero_of_gt (by omega)]
  exact ellFam_pos_of_mem_Icc hF hne_F (by omega) le_rfl

/-- Family-level IH wrapper for `dkFam` Comp-Split (both `r = 0` on `G_rem` and `+ D * r` on `H`)! -/
theorem dkFam_comp_split_ih {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k)) (hne_F : (dkFam n m d k).Nonempty)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hKne : Ks ≠ []) (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset)
    (hD : 3 ≤ D) :
    let wR := ∑ K ∈ Ks_R, K.card / 2
    let wB := ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    D * w_tot + e_const + targetLFam (dkFam (n.drop wR) (m.drop wB) d k) ≤ G.edgeSet.ncard ∧
    D * w_tot + e_const + D * X.card +
      targetLFam (dkFam (n.drop wR) (m.drop wB) (d + X.card) k) ≤ G.edgeSet.ncard := by
  intro wR wB w_tot e_const
  have hw_sum : wR + wB = w_tot := by
    have h1 := Finset.sum_sdiff hKsR (f := fun K : Finset (Fin N) => K.card / 2)
    rw [List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp] at h1
    dsimp only [wR, wB, w_tot]; omega
  have hw_pos : 1 ≤ wR + wB := by
    have h2 := (lovasz_nonshift_arith hD Ks hcomp).2.2.1
    have hlen : 1 ≤ Ks.length := List.length_pos_iff.mpr hKne
    dsimp only [w_tot] at h2 hw_sum; omega
  have hArr_rem := ns_arrowsFam_dkFam_comp_split hn hm hG Ks hdisj hcomp Ks_R hKsR
  by_cases hn_emp : n.drop wR = []
  · have he1 : dkFam (n.drop wR) (m.drop wB) d k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      rcases mem_dkFam_iff.mp hp with ⟨⟨h1, _⟩, x, c, _, _, hp1, _⟩
      rw [hn_emp, List.drop_nil] at hp1
      have : dropSeqIter [] c = [] := by induction c with | zero => rfl | succ c _ => simp [dropSeqIter]
      exact h1 (hp1.trans this)
    have he2 : dkFam (n.drop wR) (m.drop wB) (d + X.card) k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      rcases mem_dkFam_iff.mp hp with ⟨⟨h1, _⟩, x, c, _, _, hp1, _⟩
      rw [hn_emp, List.drop_nil] at hp1
      have : dropSeqIter [] c = [] := by induction c with | zero => rfl | succ c _ => simp [dropSeqIter]
      exact h1 (hp1.trans this)
    rw [he1, he2, targetLFam_empty]; dsimp only [w_tot, e_const] at he_del ⊢; omega
  · by_cases hm_emp : m.drop wB = []
    · have he1 : dkFam (n.drop wR) (m.drop wB) d k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rcases mem_dkFam_iff.mp hp with ⟨⟨_, h2⟩, x, c, _, _, _, hp2⟩
        rw [hm_emp, List.drop_nil] at hp2
        have : dropSeqIter [] (k - c) = [] := by
          generalize k - c = t; induction t with | zero => rfl | succ t _ => simp [dropSeqIter]
        exact h2 (hp2.trans this)
      have he2 : dkFam (n.drop wR) (m.drop wB) (d + X.card) k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rcases mem_dkFam_iff.mp hp with ⟨⟨_, h2⟩, x, c, _, _, _, hp2⟩
        rw [hm_emp, List.drop_nil] at hp2
        have : dropSeqIter [] (k - c) = [] := by
          generalize k - c = t; induction t with | zero => rfl | succ t _ => simp [dropSeqIter]
        exact h2 (hp2.trans this)
      rw [he1, he2, targetLFam_empty]; dsimp only [w_tot, e_const] at he_del ⊢; omega
    · have hn' : IsValidSeq (n.drop wR) :=
        isValidSeq_drop hn wR (by have := List.length_pos_iff.mpr hn_emp; rw [List.length_drop] at this; omega)
      have hm' : IsValidSeq (m.drop wB) :=
        isValidSeq_drop hm wB (by have := List.length_pos_iff.mpr hm_emp; rw [List.length_drop] at this; omega)
      have hArr_H := arrowsFam_deleteVertsEdges_dkFam hn' hm' hArr_rem X
      have hlt0 := ns_targetLFam_dkFam_drop_lt hn hm (d := d) (k := k) (wR := wR) (wB := wB) (r := 0)
        hne_F hw_pos hn_emp hm_emp
      rw [Nat.add_zero] at hlt0
      have hltX := ns_targetLFam_dkFam_drop_lt hn hm (d := d) (k := k) (wR := wR) (wB := wB) (r := X.card)
        hne_F hw_pos hn_emp hm_emp
      have hlb0 := hIH hn' hm' hArr_rem hlt0
      have hlbX := hIH hn' hm' hArr_H hltX
      dsimp only [w_tot, e_const] at he_del ⊢
      exact ⟨by omega, by omega⟩

/-! ### Part 2: Single-Pair Exact IH Wrappers, Simultaneous `tau_k` on `H`, and `dkFam` Layer Bounds -/

/-- `countGe (a.drop k) u = countGe a u - k` for any antitone list `a`! -/
lemma ns_countGe_drop_antitone {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (k u : ℕ) :
    countGe (a.drop k) u = countGe a u - k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    cases a with
    | nil => simp [countGe]
    | cons x xs =>
      have hxs : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha).2
      have hxge : ∀ y ∈ xs, x ≥ y := (List.pairwise_cons.mp ha).1
      rw [List.drop_succ_cons, ih hxs]
      simp only [countGe, List.filter_cons]
      by_cases hux : u ≤ x
      · simp only [hux, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hux, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hzero : (xs.filter (fun y => decide (u ≤ y))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy
          have := hxge y hy
          simp only [decide_eq_true_eq]; omega
        omega

/-- Deleting `X` drops `tauK` by at most `X.card`: `tauK G k ≤ X.card + tauK (deleteVertsEdges G X) k`. -/
lemma tauK_le_card_add_deleteVertsEdges {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N)) (k : ℕ) :
    tauK G k ≤ X.card + tauK (deleteVertsEdges G X) k := by
  induction X using Finset.induction with
  | empty =>
    have h0 : deleteVertsEdges G ∅ = G := by ext u v; simp [deleteVertsEdges]
    rw [h0]; simp
  | @insert v S hvS ih =>
    rw [Finset.card_insert_of_notMem hvS, deleteVertsEdges_insert]
    have h1 := tauK_deleteVertex_le (deleteVertsEdges G S) v k
    omega

/-- Simultaneous `tau_k` lower bound on `H := deleteVertsEdges (delIntEdgesList G Ks) X` (`Δ(H) ≤ D - 1`):
for any valid family `F_H` with `ArrowsFam H F_H`,
`D * w_tot + e_const + D * X.card + max (lenFam F_H) (tauK H 1) + ∑ k ∈ Icc 1 (D - 2), tauK H k ≤ e(G)`. -/
lemma sim_tau_H_edge_bound {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N)))
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (F_H : Finset (List ℕ × List ℕ)) (hFH : IsValidFam F_H)
    (hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_H) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + D * X.card +
      max (lenFam F_H) (tauK H 1) + ∑ k ∈ Finset.Icc 1 (D - 2), tauK H k ≤
      G.edgeSet.ncard := by
  intro H
  have hst := edges_ge_sim_tau H (D - 1) (by omega) hHdeg F_H hFH hArrH
  have hsub : D - 1 - 1 = D - 2 := by omega
  rw [hsub] at hst
  dsimp only [H] at hst ⊢
  omega

/-- Single-pair `exactRemSeq` IH wrapper for `arrows_comp_split_exact` (gives BOTH `G_rem` and `H` shifted by `X.card`!). -/
lemma single_pair_comp_split_ih {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    (hIH : IH_dk (targetLFam F))
    {a b : List ℕ} (hab : (a, b) ∈ F)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset)
    (hposA : 1 ≤ remCountAt a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0 1)
    (hposB : 1 ≤ remCountAt b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
      (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0 1)
    (hstrict : (exactRemSeq a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0).length +
      (exactRemSeq b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
        (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0).length < a.length + b.length) :
    let a' := exactRemSeq a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0
    let b' := exactRemSeq b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
      (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0
    D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) ≤ G.edgeSet.ncard ∧
    D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + D * X.card +
      targetLFam (dkFam a' b' X.card 0) ≤ G.edgeSet.ncard := by
  intro a' b'
  have ha := (hF (a, b) hab).1; have hb := (hF (a, b) hab).2
  have ha' : IsValidSeq a' := isValidSeq_exactRemSeq a _ _ D 0 hposA
  have hb' : IsValidSeq b' := isValidSeq_exactRemSeq b _ _ D 0 hposB
  have hArr_rem : Arrows (delIntEdgesList G Ks) (starForestL a') (starForestL b') :=
    arrows_comp_split_exact ha hb hArr Ks hdisj hcomp Ks_R hKsR hposA hposB
  have hca : ∀ x, 1 ≤ x → countGe a' x ≤ countGe a x := fun x hx => by
    rw [countGe_exactRemSeq _ _ _ _ _ hx]
    unfold remCountAt
    refine Finset.sup_le (fun u hu => ?_)
    have hux : x ≤ u := (Finset.mem_Icc.mp hu).1
    have hmono : countGe a u ≤ countGe a x := by
      rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hux (Finset.mem_filter.mp hi).2⟩)
    omega
  have hcb : ∀ x, 1 ≤ x → countGe b' x ≤ countGe b x := fun x hx => by
    rw [countGe_exactRemSeq _ _ _ _ _ hx]
    unfold remCountAt
    refine Finset.sup_le (fun u hu => ?_)
    have hux : x ≤ u := (Finset.mem_Icc.mp hu).1
    have hmono : countGe b u ≤ countGe b x := by
      rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hux (Finset.mem_filter.mp hi).2⟩)
    omega
  have hlt0 : targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) < targetLFam F := by
    rw [← dkFam_zero_zero ha' hb']
    exact targetLFam_dkFam_lt_of_countGe_le hF hab ha' hb' 0 hca hcb (Or.inl hstrict)
  have hltX : targetLFam (dkFam a' b' X.card 0) < targetLFam F :=
    targetLFam_dkFam_lt_of_countGe_le hF hab ha' hb' X.card hca hcb (Or.inl hstrict)
  have hlb0 := single_pair_ih_bound hIH ha' hb' hArr_rem hlt0
  have hArrH := arrowsFam_deleteVertsEdges_pair ha' hb' hArr_rem X
  have hlbX := hIH ha' hb' hArrH hltX
  exact ⟨by omega, by omega⟩

/-- Single-pair `exactRemSeq` IH wrapper for `arrows_subset_peel_exact` (Global Subset-Peel & Interval-Split!). -/
lemma single_pair_subset_peel_ih {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    (hIH : IH_dk (targetLFam F))
    {a b : List ℕ} (hab : (a, b) ∈ F)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ks_S Ks_R_ex : Finset (Finset (Fin N)))
    (hKsS : Ks_S ⊆ Ks.toFinset) (hKsR : Ks_R_ex ⊆ Ks.toFinset \ Ks_S)
    {j : ℕ} (hj : j ≤ ∑ K ∈ Ks_S, K.card)
    (hposA : 1 ≤ remCountAt a
      (∑ K ∈ Ks_S ∪ Ks_R_ex, (K.card + bdryDef G D K))
      (min j (∑ K ∈ Ks_S, K.card / 2) + ∑ K ∈ Ks_R_ex, K.card / 2) D 0 1)
    (hposB : 1 ≤ remCountAt b
      (((∑ K ∈ Ks_S, K.card) - j) + ((∑ K ∈ Ks_S, bdryDef G D K) - j) +
        ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, (K.card + bdryDef G D K))
      (((∑ K ∈ Ks_S, K.card) - j) / 2 + ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, K.card / 2) D 0 1)
    (hstrict : (exactRemSeq a
        (∑ K ∈ Ks_S ∪ Ks_R_ex, (K.card + bdryDef G D K))
        (min j (∑ K ∈ Ks_S, K.card / 2) + ∑ K ∈ Ks_R_ex, K.card / 2) D 0).length +
      (exactRemSeq b
        (((∑ K ∈ Ks_S, K.card) - j) + ((∑ K ∈ Ks_S, bdryDef G D K) - j) +
          ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, (K.card + bdryDef G D K))
        (((∑ K ∈ Ks_S, K.card) - j) / 2 + ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, K.card / 2) D 0).length <
      a.length + b.length) :
    let a' := exactRemSeq a
      (∑ K ∈ Ks_S ∪ Ks_R_ex, (K.card + bdryDef G D K))
      (min j (∑ K ∈ Ks_S, K.card / 2) + ∑ K ∈ Ks_R_ex, K.card / 2) D 0
    let b' := exactRemSeq b
      (((∑ K ∈ Ks_S, K.card) - j) + ((∑ K ∈ Ks_S, bdryDef G D K) - j) +
        ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, (K.card + bdryDef G D K))
      (((∑ K ∈ Ks_S, K.card) - j) / 2 + ∑ K ∈ (Ks.toFinset \ Ks_S) \ Ks_R_ex, K.card / 2) D 0
    D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) ≤ G.edgeSet.ncard ∧
    D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + D * X.card +
      targetLFam (dkFam a' b' X.card 0) ≤ G.edgeSet.ncard := by
  intro a' b'
  have ha := (hF (a, b) hab).1; have hb := (hF (a, b) hab).2
  have ha' : IsValidSeq a' := isValidSeq_exactRemSeq a _ _ D 0 hposA
  have hb' : IsValidSeq b' := isValidSeq_exactRemSeq b _ _ D 0 hposB
  have hArr_rem : Arrows (delIntEdgesList G Ks) (starForestL a') (starForestL b') :=
    arrows_subset_peel_exact ha hb hArr Ks hdisj hcomp Ks_S Ks_R_ex hKsS hKsR hj hposA hposB
  have hca : ∀ x, 1 ≤ x → countGe a' x ≤ countGe a x := fun x hx => by
    rw [countGe_exactRemSeq _ _ _ _ _ hx]
    unfold remCountAt
    refine Finset.sup_le (fun u hu => ?_)
    have hux : x ≤ u := (Finset.mem_Icc.mp hu).1
    have hmono : countGe a u ≤ countGe a x := by
      rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hux (Finset.mem_filter.mp hi).2⟩)
    omega
  have hcb : ∀ x, 1 ≤ x → countGe b' x ≤ countGe b x := fun x hx => by
    rw [countGe_exactRemSeq _ _ _ _ _ hx]
    unfold remCountAt
    refine Finset.sup_le (fun u hu => ?_)
    have hux : x ≤ u := (Finset.mem_Icc.mp hu).1
    have hmono : countGe b u ≤ countGe b x := by
      rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hux (Finset.mem_filter.mp hi).2⟩)
    omega
  have hlt0 : targetLFam ({(a', b')} : Finset (List ℕ × List ℕ)) < targetLFam F := by
    rw [← dkFam_zero_zero ha' hb']
    exact targetLFam_dkFam_lt_of_countGe_le hF hab ha' hb' 0 hca hcb (Or.inl hstrict)
  have hltX : targetLFam (dkFam a' b' X.card 0) < targetLFam F :=
    targetLFam_dkFam_lt_of_countGe_le hF hab ha' hb' X.card hca hcb (Or.inl hstrict)
  have hlb0 := single_pair_ih_bound hIH ha' hb' hArr_rem hlt0
  have hArrH := arrowsFam_deleteVertsEdges_pair ha' hb' hArr_rem X
  have hlbX := hIH ha' hb' hArrH hltX
  exact ⟨by omega, by omega⟩

/-- From `hcol_rem : HasABColoring (delIntEdgesList G Ks) 1 (D - 1)`, deleting 1 vertex from each
`b = 0` component and all boundary vertices (`degIn < D`, at most `b_K`) from each `b ≥ 1` component
yields a `(1, D - 1)`-coloring of `G`, so `tauAB G 1 (D - 1) ≤ ∑ K ∈ Ks, max 1 (bdryDef G D K)`! -/
theorem ns_tauAB_le_sum_max_one_bdry {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (hcol_rem : HasABColoring (delIntEdgesList G Ks) 1 (D - 1)) :
    tauAB G 1 (D - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
  set G_rem := delIntEdgesList G Ks
  -- For each `K ∈ Ks`, pick `U_K ⊆ K` of size `≤ max 1 (bdryDef G D K)` containing all vertices with `degIn < D`,
  -- AND a `(1, D - 1)`-coloring `R_K` of `deleteVertsEdges (inducedOn G K) U_K`!
  have hex_K : ∀ K : {K // K ∈ Ks}, ∃ (U_K : Finset (Fin N)) (R_K : SimpleGraph (Fin N)),
      U_K ⊆ K.1 ∧ U_K.card ≤ max 1 (bdryDef G D K.1) ∧
      (∀ v ∈ K.1, degIn G K.1 v < D → v ∈ U_K) ∧
      R_K ≤ deleteVertsEdges (inducedOn G K.1) U_K ∧
      (∀ v : Fin N, R_K.degree v ≤ 1) ∧
      (∀ v : Fin N, (deleteVertsEdges (inducedOn G K.1) U_K \ R_K).degree v ≤ D - 1) := by
    rintro ⟨K, hK⟩
    have hKc := hcomp K hK
    by_cases hb0 : bdryDef G D K = 0
    · have hne : K.Nonempty := Finset.card_pos.mp (by have := hKc.hge; omega)
      obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨R_K, hRle, hRdeg, hBdeg⟩ := hKc.hcol_b0 hb0 v₀ hv₀
      refine ⟨{v₀}, R_K, Finset.singleton_subset_iff.mpr hv₀, by simp, ?_, hRle, hRdeg, hBdeg⟩
      intro v hv hlt
      have h0 : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      dsimp only at hlt; omega
    · set U_K := K.filter (fun v => degIn G K v < D)
      have hUcard : U_K.card ≤ bdryDef G D K := by
        calc U_K.card = ∑ _v ∈ U_K, 1 := by simp
          _ ≤ ∑ v ∈ U_K, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => by
                have := (Finset.mem_filter.mp hv).2; omega)
          _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      obtain ⟨R_K, hRle, hRdeg, hBdeg⟩ := hasABColoring_mono (deleteVertsEdges_le (inducedOn G K) U_K)
        (hKc.hcol_bpos (by omega))
      exact ⟨U_K, R_K, Finset.filter_subset _ _, le_trans hUcard (le_max_right _ _),
        fun v hv hlt => Finset.mem_filter.mpr ⟨hv, hlt⟩, hRle, hRdeg, hBdeg⟩
  choose fU fR hfU_sub hfU_card hfU_bdry hfR_le hfR_deg hfB_deg using hex_K
  obtain ⟨R_rem, hRrem_le, hRrem_deg, hBrem_deg⟩ := hcol_rem
  let U : Finset (Fin N) := Ks.toFinset.attach.biUnion (fun K => fU ⟨K.1, List.mem_toFinset.mp K.2⟩)
  have hU_card : U.card ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
    calc U.card ≤ ∑ K ∈ Ks.toFinset.attach, (fU ⟨K.1, List.mem_toFinset.mp K.2⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ K ∈ Ks.toFinset.attach, max 1 (bdryDef G D K.1) := Finset.sum_le_sum (fun K _ => hfU_card _)
      _ = ∑ K ∈ Ks.toFinset, max 1 (bdryDef G D K) :=
          Finset.sum_attach Ks.toFinset (fun K => max 1 (bdryDef G D K))
      _ = (Ks.map (fun K => max 1 (bdryDef G D K))).sum := List.sum_toFinset _ hnd
  -- Pairwise disjointness helper for `Ks`
  have hpw : ∀ K₁ ∈ Ks, ∀ K₂ ∈ Ks, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ K₁ ∈ L, ∀ K₂ ∈ L, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ _ h; simp at h
      | cons A L' ih =>
        intro hP K₁ h₁ K₂ h₂ hne
        rcases List.pairwise_cons.mp hP with ⟨hA, hL'⟩
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · exact hA K₂ h₂'
        · exact (hA K₁ h₁').symm
        · exact ih hL' K₁ h₁' K₂ h₂' hne
    exact haux Ks hdisj
  -- Key separation: NO edge of `deleteVertsEdges G_rem U` touches ANY `K ∈ Ks`!
  have hGremU_disj : ∀ K ∈ Ks, ∀ v ∈ K, ∀ w, ¬ (deleteVertsEdges G_rem U).Adj v w := by
    intro K hK v hv w hadj
    have hrem : G_rem.Adj v w := hadj.1
    have hvnotU : v ∉ U := hadj.2.1
    have hpos : 0 < G_rem.degree v := by
      rw [← G_rem.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hrem⟩
    have hdeg_le : G_rem.degree v ≤ D - degIn G K v := by
      have hsp := delIntEdges_degree_inside G K v hv
      rw [(hcomp K hK).hdeg_G v hv] at hsp
      have hsub : G_rem.neighborFinset v ⊆ (delIntEdges G K).neighborFinset v := fun u hu => by
        rw [mem_neighborFinset] at hu ⊢
        refine ⟨delIntEdgesList_le G Ks hu, fun ⟨_, huK, _⟩ => ?_⟩
        have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v u := by
          intro L hKL; induction L with
          | nil => simp at hKL
          | cons K' L' ihL =>
            intro H; rcases List.mem_cons.mp hKL with rfl | hmem
            · intro h1; exact ((delIntEdges_adj H K v u).mp (delIntEdgesList_le (delIntEdges H K) L' h1)).2 ⟨hv, huK⟩
            · exact ihL hmem (delIntEdges H K')
        exact haux Ks hK G hu
      have hc := Finset.card_le_card hsub
      rw [G_rem.card_neighborFinset_eq_degree, (delIntEdges G K).card_neighborFinset_eq_degree] at hc
      omega
    have hlt : degIn G K v < D := by omega
    have hvUK : v ∈ fU ⟨K, hK⟩ := hfU_bdry ⟨K, hK⟩ v hv hlt
    exact hvnotU (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, hvUK⟩)
  -- Define `R` on `G' := deleteVertsEdges G U` as disjoint union of `fR K` (restricted to `G'`) and `R_rem ⊓ deleteVertsEdges G_rem U`!
  set G' := deleteVertsEdges G U
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => (G'.Adj x y ∧ (∃ K : {K // K ∈ Ks}, (fR K).Adj x y)) ∨
        ((deleteVertsEdges G_rem U).Adj x y ∧ R_rem.Adj x y)
      symm := ⟨fun _ _ h => h.elim (fun ⟨h1, K, h2⟩ => Or.inl ⟨h1.symm, K, h2.symm⟩)
        (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => h.elim (fun ⟨h1, _⟩ => G'.loopless.irrefl x h1) (fun ⟨h1, _⟩ => (deleteVertsEdges G_rem U).loopless.irrefl x h1)⟩ }
  have hR_le : R ≤ G' := fun x y h => h.elim (fun h1 => h1.1) (fun ⟨h1, _⟩ => ⟨delIntEdgesList_le G Ks h1.1, h1.2⟩)
  have hR_deg : ∀ v : Fin N, R.degree v ≤ 1 := by
    intro v
    by_cases hvK : ∃ K ∈ Ks, v ∈ K
    · obtain ⟨K, hK, hvK⟩ := hvK
      have hsub : R.neighborFinset v ⊆ (fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
        rw [mem_neighborFinset] at hw ⊢
        rcases hw with ⟨_, ⟨K', hK'⟩, hRK'⟩ | ⟨hremU, _⟩
        · have hvK' : v ∈ K' := (hfR_le ⟨K', hK'⟩ hRK').1.1
          have hEq : K' = K := by
            by_contra hne; exact Finset.disjoint_left.mp (hpw K' hK' K hK hne) hvK' hvK
          subst hEq; exact hRK'
        · exact absurd hremU (hGremU_disj K hK v hvK w)
      have hc := Finset.card_le_card hsub
      rw [R.card_neighborFinset_eq_degree, (fR ⟨K, hK⟩).card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hfR_deg ⟨K, hK⟩ v)
    · push Not at hvK
      have hsub : R.neighborFinset v ⊆ R_rem.neighborFinset v := fun w hw => by
        rw [mem_neighborFinset] at hw ⊢
        rcases hw with ⟨_, ⟨K', hK'⟩, hRK'⟩ | ⟨_, hRr⟩
        · exact absurd (hfR_le ⟨K', hK'⟩ hRK').1.1 (hvK K' hK')
        · exact hRr
      have hc := Finset.card_le_card hsub
      rw [R.card_neighborFinset_eq_degree, R_rem.card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hRrem_deg v)
  have hB_deg : ∀ v : Fin N, (G' \ R).degree v ≤ D - 1 := by
    intro v
    by_cases hvK : ∃ K ∈ Ks, v ∈ K
    · obtain ⟨K, hK, hvK⟩ := hvK
      have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
        rw [mem_neighborFinset] at hw ⊢
        rcases hw with ⟨hG'vw, hnotR⟩
        have hnot_rem : ¬ G_rem.Adj v w := fun hrem => hGremU_disj K hK v hvK w ⟨hrem, hG'vw.2⟩
        obtain ⟨_, K', hK', hvK', hwK'⟩ := adj_sdiff_delIntEdgesList ⟨hG'vw.1, hnot_rem⟩
        have hEq : K' = K := by
          by_contra hne; exact Finset.disjoint_left.mp (hpw K' hK' K hK hne) hvK' hvK
        subst hEq
        have hvnotUK : v ∉ fU ⟨K', hK'⟩ := fun h => hG'vw.2.1 (Finset.mem_biUnion.mpr ⟨⟨K', List.mem_toFinset.mpr hK'⟩, Finset.mem_attach _ _, h⟩)
        have hwnotUK : w ∉ fU ⟨K', hK'⟩ := fun h => hG'vw.2.2 (Finset.mem_biUnion.mpr ⟨⟨K', List.mem_toFinset.mpr hK'⟩, Finset.mem_attach _ _, h⟩)
        exact ⟨⟨⟨hvK, hwK', hG'vw.1⟩, hvnotUK, hwnotUK⟩, fun hRK => hnotR (Or.inl ⟨hG'vw, ⟨K', hK'⟩, hRK⟩)⟩
      have hc := Finset.card_le_card hsub
      rw [(G' \ R).card_neighborFinset_eq_degree, (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hfB_deg ⟨K, hK⟩ v)
    · push Not at hvK
      have hsub : (G' \ R).neighborFinset v ⊆ (G_rem \ R_rem).neighborFinset v := fun w hw => by
        rw [mem_neighborFinset] at hw ⊢
        rcases hw with ⟨hG'vw, hnotR⟩
        have hrem : G_rem.Adj v w := by
          by_contra hnot
          obtain ⟨_, K', hK', hvK', _⟩ := adj_sdiff_delIntEdgesList ⟨hG'vw.1, hnot⟩
          exact hvK K' hK' hvK'
        exact ⟨hrem, fun hRr => hnotR (Or.inr ⟨⟨hrem, hG'vw.2⟩, hRr⟩)⟩
      have hc := Finset.card_le_card hsub
      rw [(G' \ R).card_neighborFinset_eq_degree, (G_rem \ R_rem).card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hBrem_deg v)
  exact le_trans (tauAB_le_of_coloring ⟨R, hR_le, fun v => by convert hR_deg v, fun v => by convert hB_deg v⟩) hU_card

/-! ### Part 3: CPW Linear Corollaries & `k = 0` Multi-Pair `dkFam` Structure -/

/-- From `cpw_sum_ge3_le`: for ANY `3 ≤ D` and `(a, b)` with `matchingNum G ≤ a.length + b.length - 2`,
1. `∑ j : Fin b.length, (b[j] - 2) ≤ a.length - 2 - (a.length - 1) / D`,
2. For `4 ≤ D`: `2 * countGe b (D - 1) ≤ a.length - 2 - (a.length - 1) / D`,
3. `∑ h ∈ Finset.Icc 3 D, countGe b h = ∑ j : Fin b.length, (b[j] - 2)` (when `∀ j, b[j] ≤ D`). -/
lemma cpw_corollaries {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    (∑ j : Fin b.length, (b[j] - 2)) ≤ a.length - 2 - (a.length - 1) / D ∧
    (4 ≤ D → 2 * countGe b (D - 1) ≤ a.length - 2 - (a.length - 1) / D) ∧
    (∑ h ∈ Finset.Icc 3 D, countGe b h = ∑ j : Fin b.length, (b[j] - 2)) := by
  have hcpw := cpw_sum_ge3_le hD G hdeg ha hb hArr hnu
  have hb_leD : ∀ j : Fin b.length, b[j] ≤ D := fun j => by
    have h0 := (head_le_of_arrows_deg_le ha hb hdeg hArr).2
    have hanti := isValidSeq_antitone hb (show (⟨0, isValidSeq_length_pos hb⟩ : Fin b.length) ≤ j from Nat.zero_le _)
    exact le_trans hanti h0
  have h1 : ∑ j : Fin b.length, (b[j] - 2) ≤
      ∑ j : Fin b.length, ((b[j] - 1) - if Even b[j] then 1 else 0) :=
    Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
  refine ⟨le_trans h1 hcpw, ?_, ?_⟩
  · intro hD4
    have h2 : 2 * countGe b (D - 1) ≤ ∑ j : Fin b.length, ((b[j] - 1) - if Even b[j] then 1 else 0) := by
      rw [countGe_eq_card_fin, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      split_ifs with hge hev
      · rcases hev with ⟨t, ht⟩; omega
      · omega
      · omega
      · omega
    exact le_trans h2 hcpw
  · simp_rw [countGe_eq_card_fin, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hle := hb_leD j
    rw [← Finset.card_filter]
    have hflt : (Finset.Icc 3 D).filter (fun h => h ≤ b[j]) = Finset.Icc 3 b[j] := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hflt, Nat.card_Icc]; omega

/-- Sum of `countGe b h` over `h ∈ Icc 2 D` equals `∑ j : Fin b.length, (b[j] - 1)` when `b[0] ≤ D`. -/
lemma sum_countGe_Icc2 {D : ℕ} {b : List ℕ} (hb : IsValidSeq b) (hbD : ∀ j : Fin b.length, b[j] ≤ D) :
    ∑ h ∈ Finset.Icc 2 D, countGe b h = ∑ j : Fin b.length, (b[j] - 1) := by
  simp_rw [countGe_eq_card_fin, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hle := hbD j
  have hpos := isValidSeq_pos hb j
  rw [← Finset.card_filter]
  have hflt : (Finset.Icc 2 D).filter (fun h => h ≤ b[j]) = Finset.Icc 2 b[j] := by
    ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hflt, Nat.card_Icc]; omega

/-- For `k = 0` (`F = dkFam n m d 0`) with `(a_star, b_star) ∈ F` having `a_star[0] = 2`, `b_star[0] = D`:
1. `lenFam F = a_star.length + b_star.length - 1` and `layerW F 1 = a_star.length + b_star.length - 1`,
2. For every `h ∈ [2, D]`, either `layerW F h ≤ max (a_star.length + countGe b_star h - 1) (countGe a_star 2 + countGe b_star (h - 1) - 1)`,
   OR (`layerW F h ≤ b_star.length - 1` AND for EVERY `w : ℕ`, `layerW F h - w ≤ layerW (dkFam n (m.drop w) d 0) h`)!
3. For `h = 2`: `layerW F 2 ≤ max (a_star.length + countGe b_star 2 - 1) (countGe a_star 2 + b_star.length - 1)` ALWAYS! -/
lemma dkFam_zero_layerW_structure {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d D : ℕ}
    (hD : 3 ≤ D) (hell : ellFam (dkFam n m d 0) 2 = D + 1)
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d 0)
    (ha_star2 : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).1) = 2) :
    let F := dkFam n m d 0
    lenFam F = a_star.length + b_star.length - 1 ∧
    layerW F 1 = a_star.length + b_star.length - 1 ∧
    (∀ h, 2 ≤ h → h ≤ D →
      layerW F h ≤ max (a_star.length + countGe b_star h - 1) (countGe a_star 2 + countGe b_star (h - 1) - 1) ∨
      (layerW F h ≤ b_star.length - 1 ∧ ∀ w : ℕ, layerW F h - w ≤ layerW (dkFam n (m.drop w) d 0) h)) ∧
    layerW F 2 ≤ max (a_star.length + countGe b_star 2 - 1) (countGe a_star 2 + b_star.length - 1) := by
  intro F
  have hF := isValidFam_dkFam hn hm d 0
  have ha_v := (hF (a_star, b_star) hmem_star).1
  have hb_v := (hF (a_star, b_star) hmem_star).2
  have ha_pos : 1 ≤ a_star.length := isValidSeq_length_pos ha_v
  have hb_pos : 1 ≤ b_star.length := isValidSeq_length_pos hb_v
  rcases mem_dkFam_iff.mp hmem_star with ⟨_, x₀, c₀, hx₀d, hc₀0, ha_eq0, hb_eq0⟩
  dsimp only at ha_eq0 hb_eq0
  have hc₀ : c₀ = 0 := by omega
  subst hc₀
  have ha_drop : a_star = n.drop x₀ := by
    rw [ha_eq0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
  have hb_drop : b_star = m.drop (d - x₀) := by
    rw [hb_eq0, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
  have ha_len : a_star.length = n.length - x₀ := by rw [ha_drop, List.length_drop]
  have hb_len : b_star.length = m.length - (d - x₀) := by rw [hb_drop, List.length_drop]
  have hx₀_lt : x₀ < n.length := by omega
  have hdx₀_lt : d - x₀ < m.length := by omega
  have hlen_eq : lenFam F = a_star.length + b_star.length - 1 := by
    apply le_antisymm
    · unfold lenFam; refine Finset.sup_le (fun q hq => ?_)
      rcases mem_dkFam_iff.mp hq with ⟨⟨h1, h2⟩, x, c, hxd, hc0, hq1, hq2⟩
      have hc : c = 0 := by omega
      subst hc
      have hq1_d : q.1 = n.drop x := by rw [hq1, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
      have hq2_d : q.2 = m.drop (d - x) := by rw [hq2, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
      have h1p : 1 ≤ q.1.length := List.length_pos_iff.mpr h1
      have h2p : 1 ≤ q.2.length := List.length_pos_iff.mpr h2
      rw [hq1_d, List.length_drop] at h1p ⊢
      rw [hq2_d, List.length_drop] at h2p ⊢
      omega
    · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem_star
  have hW1_eq : layerW F 1 = a_star.length + b_star.length - 1 := by
    unfold layerW
    have hflt : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => 1 ≤ ellFam F k) = Finset.Icc 2 (lenFam F + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      rintro ⟨hk2, hkle⟩
      exact ellFam_pos_of_mem_Icc hF ⟨(a_star, b_star), hmem_star⟩ hk2 hkle
    rw [hflt, Nat.card_Icc, hlen_eq]; omega
  -- Key: `countGe n u ≤ x₀` for every `3 ≤ u` (since `n[x₀] = a_star[0] = 2 < 3 ≤ u`!).
  have hNu_le_x₀ : ∀ u, 3 ≤ u → countGe n u ≤ x₀ := fun u hu => by
    rw [countGe_eq_card_fin]
    have hnx0 : n[x₀]'hx₀_lt = 2 := by
      have h1 : (n.drop x₀)[0]'(by rw [← ha_drop]; exact ha_pos) = n[x₀ + 0]'hx₀_lt := List.getElem_drop
      have h2 : a_star[0]'ha_pos = n[x₀]'hx₀_lt := by simp [ha_drop]
      omega
    have hsub : Finset.univ.filter (fun i : Fin n.length => u ≤ n[i]) ⊆
        Finset.univ.filter (fun i : Fin n.length => i.val < x₀) := fun i hi => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      have hanti := isValidSeq_antitone hn (show (⟨x₀, hx₀_lt⟩ : Fin n.length) ≤ i from Fin.mk_le_mk.mpr hge)
      have hni := (Finset.mem_filter.mp hi).2
      simp only [Fin.getElem_fin] at hanti hni; omega
    have hcard : (Finset.univ.filter (fun i : Fin n.length => i.val < x₀)).card = x₀ := by
      have hbij : Finset.univ.filter (fun i : Fin n.length => i.val < x₀) =
          (Finset.range x₀).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun h => ⟨i.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
               fun ⟨k, hk, hEq⟩ => by have h1 := Finset.mem_range.mp hk; have h2 : k = i.val := congrArg Fin.val hEq; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  -- Helper: `countGe a_star 1 = a_star.length`, `countGe b_star 1 = b_star.length`, `countGe n u - x₀ = countGe a_star u`, `countGe m v - (d - x₀) = countGe b_star v`.
  have hca_drop : ∀ u, countGe a_star u = countGe n u - x₀ := fun u => by
    rw [ha_drop]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
  have hcb_drop : ∀ v, countGe b_star v = countGe m v - (d - x₀) := fun v => by
    rw [hb_drop]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) v
  have hM1 : countGe m 1 = m.length := by
    rw [countGe_eq_card_fin]
    have : Finset.univ.filter (fun j : Fin m.length => 1 ≤ m[j]) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hm j
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hN1 : countGe n 1 = n.length := by
    rw [countGe_eq_card_fin]
    have : Finset.univ.filter (fun i : Fin n.length => 1 ≤ n[i]) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hn i
    rw [this, Finset.card_univ, Fintype.card_fin]
  -- Core analysis of `layerW F h` for any `2 ≤ h ≤ D`!
  have hWh : ∀ h, 2 ≤ h → h ≤ D →
      layerW F h ≤ max (a_star.length + countGe b_star h - 1) (countGe a_star 2 + countGe b_star (h - 1) - 1) ∨
      (3 ≤ h ∧ layerW F h ≤ b_star.length - 1 ∧ ∀ w : ℕ, layerW F h - w ≤ layerW (dkFam n (m.drop w) d 0) h) := by
    intro h hh2 hhD
    by_cases hpos : 1 ≤ layerW F h
    · obtain ⟨q, hqF, hqmax⟩ := Finset.exists_mem_eq_sup F ⟨(a_star, b_star), hmem_star⟩
        (fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h)
      have hW_eq : layerW F h = layerW ({q} : Finset (List ℕ × List ℕ)) h := by
        rw [layerW_eq_sup_singleton hF h (by omega)]; exact hqmax
      have hqv := hF q hqF
      obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
        layerW_singleton_achieved hqv.1 hqv.2 (h := h) (by omega) (by rw [← hW_eq]; exact hpos)
      rcases mem_dkFam_iff.mp hqF with ⟨_, x, c, hxd, hc0, hq1, hq2⟩
      have hc : c = 0 := by omega
      subst hc
      have hq1_d : q.1 = n.drop x := by rw [hq1, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
      have hq2_d : q.2 = m.drop (d - x) := by rw [hq2, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
      have hAu_eq : countGe q.1 u = countGe n u - x := by rw [hq1_d]; exact ns_countGe_drop_antitone hn.2.2 x u
      have hBv_eq : countGe q.2 v = countGe m v - (d - x) := by rw [hq2_d]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
      have hW_val : layerW F h = countGe n u + countGe m v - d - 1 := by
        rw [hW_eq]; change layerW ({(q.1, q.2)} : Finset (List ℕ × List ℕ)) h = _; rw [hWeq]; omega
      have hNu_gt : x < countGe n u := by omega
      have hMv_gt : d - x < countGe m v := by omega
      by_cases hu_le2 : u ≤ 2
      · left
        have hcase : (u = 1 ∧ v = h) ∨ (u = 2 ∧ v = h - 1) := by omega
        rcases hcase with ⟨hu1', hv_eq⟩ | ⟨hu2', hv_eq⟩
        · subst hu1'; subst hv_eq
          have h1 := hcb_drop v; have h2 := hca_drop 1
          have hle : countGe n 1 + countGe m v - d - 1 ≤ a_star.length + countGe b_star v - 1 := by omega
          exact le_trans (le_of_eq hW_val) (le_trans hle (le_max_left _ _))
        · subst hu2'; subst hv_eq
          have h1 := hcb_drop (h - 1); have h2 := hca_drop 2
          have hle : countGe n 2 + countGe m (h - 1) - d - 1 ≤ countGe a_star 2 + countGe b_star (h - 1) - 1 := by omega
          exact le_trans (le_of_eq hW_val) (le_trans hle (le_max_right _ _))
      · right
        have hu3 : 3 ≤ u := by omega
        have hNu_x0 := hNu_le_x₀ u hu3
        have hMv_le : countGe m v ≤ m.length := List.length_filter_le _ _
        have hW_le_b : layerW F h ≤ b_star.length - 1 := by omega
        refine ⟨by omega, hW_le_b, fun w => ?_⟩
        by_cases hgt : w < layerW F h
        · -- Pick `x' := countGe n u - 1 ≤ x₀ - 1 < d`!
          set x' := countGe n u - 1
          have hx'd : x' ≤ d := by dsimp only [x']; omega
          have hx'n : x' < n.length := by
            have : countGe n u ≤ n.length := List.length_filter_le _ _
            dsimp only [x']; omega
          have hdx'm : w + (d - x') < m.length := by dsimp only [x']; omega
          have ha'_ne : n.drop x' ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop]; omega)
          have hb'_ne : (m.drop w).drop (d - x') ≠ [] :=
            List.length_pos_iff.mp (by rw [List.drop_drop, List.length_drop]; omega)
          have ha'_eq : dropSeqIter (n.drop x') 0 = n.drop x' :=
            dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))
          have hb'_eq : dropSeqIter ((m.drop w).drop (d - x')) 0 = m.drop (w + (d - x')) := by
            rw [List.drop_drop, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
          have hp'_mem : (n.drop x', m.drop (w + (d - x'))) ∈ dkFam n (m.drop w) d 0 :=
            mem_dkFam_iff.mpr ⟨⟨ha'_ne, by rwa [List.drop_drop] at hb'_ne⟩, x', 0, hx'd, le_rfl, ha'_eq.symm, hb'_eq.symm⟩
          have hca' : countGe (n.drop x') u = 1 := by
            rw [ns_countGe_drop_antitone hn.2.2 x' u]; dsimp only [x']; omega
          have hcb' : countGe (m.drop (w + (d - x'))) v = layerW F h - w := by
            rw [ns_countGe_drop_antitone hm.2.2 (w + (d - x')) v]; dsimp only [x']; omega
          have hF' : IsValidFam (dkFam n (m.drop w) d 0) :=
            isValidFam_dkFam hn (isValidSeq_drop hm w (by omega)) d 0
          have hval' := hF' _ hp'_mem
          have hsing := layerW_singleton_ge_of_countGe hval'.1 hval'.2 (u := u) (v := v)
            (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hsing
          rw [show u + v - 1 = h by omega, hca', hcb'] at hsing
          rw [layerW_eq_sup_singleton hF' h (by omega)]
          have hsup := Finset.le_sup (f := fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h) hp'_mem
          omega
        · omega
    · left; omega
  refine ⟨hlen_eq, hW1_eq, fun h h1 h2 => (hWh h h1 h2).imp id (fun x => x.2), ?_⟩
  rcases hWh 2 le_rfl (by omega) with h | ⟨h3, _⟩
  · have hb1 : countGe b_star 1 = b_star.length := by
      rw [countGe_eq_card_fin]
      have : Finset.univ.filter (fun j : Fin b_star.length => 1 ≤ b_star[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb_v j
      rw [this, Finset.card_univ, Fintype.card_fin]
    simpa [hb1] using h
  · omega

/-! ### Part 4: Closed-Form Bounds for All-Red, All-Blue, Matching Conservation, and Boxes 0–3 -/

/-- Closed-form `All-Red + X`-shift lower bound for `k = 0` when `w_tot < a_star.length`:
`e_const + ∑ h ∈ Icc 1 D, max (w_tot + X.card) (a_star.length + countGe b_star h - 1) ≤ G.edgeSet.ncard`. -/
lemma allRed_X_closed_bound {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    (hG : ArrowsFam G (dkFam n m d 0))
    (hIH : IH_dk (targetLFam (dkFam n m d 0)))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d 0)
    (hb_starD : b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).2) = D)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hKne : Ks ≠ []) (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hw_lt_s : (Ks.map (fun K => (K.card - 1) / 2)).sum < a_star.length) :
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    e_const + ∑ h ∈ Finset.Icc 1 D, max (w_tot + X.card) (a_star.length + countGe b_star h - 1) ≤
      G.edgeSet.ncard := by
  intro w_tot e_const
  have hF := isValidFam_dkFam hn hm d 0
  have ha_v := (hF (a_star, b_star) hmem_star).1
  have hb_v := (hF (a_star, b_star) hmem_star).2
  have hb_pos : 1 ≤ b_star.length := isValidSeq_length_pos hb_v
  have hcs := (dkFam_comp_split_ih hn hm hG ⟨(a_star, b_star), hmem_star⟩ hIH Ks hnd hdisj hKne
    hcomp he_del X he_X Ks.toFinset Subset.rfl hD).2
  have hwR_eq : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by
    rw [List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp]
  have hwB_eq : ∑ K ∈ Ks.toFinset \ Ks.toFinset, K.card / 2 = 0 := by simp
  rw [hwR_eq, hwB_eq, List.drop_zero] at hcs
  rcases mem_dkFam_iff.mp hmem_star with ⟨_, x₀, c₀, hx₀d, hc₀0, ha_eq0, hb_eq0⟩
  dsimp only at ha_eq0 hb_eq0
  have hc₀ : c₀ = 0 := by omega
  subst hc₀
  have ha_drop : a_star = n.drop x₀ := by
    rw [ha_eq0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
  have hb_drop : b_star = m.drop (d - x₀) := by
    rw [hb_eq0, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
  have ha_len : a_star.length = n.length - x₀ := by rw [ha_drop, List.length_drop]
  have hn_lt : w_tot < n.length := by omega
  have hn' : IsValidSeq (n.drop w_tot) := isValidSeq_drop hn w_tot hn_lt
  have hshift := targetLFam_dkFam_shift hn' hm d 0 X.card
  set F_AR := dkFam (n.drop w_tot) m d 0
  have hF_AR : IsValidFam F_AR := isValidFam_dkFam hn' hm d 0
  have ha_ar_ne : a_star.drop w_tot ≠ [] :=
    List.length_pos_iff.mp (by rw [List.length_drop]; omega)
  have ha_ar_eq : dropSeqIter ((n.drop w_tot).drop x₀) 0 = a_star.drop w_tot := by
    rw [dropSeqIter_zero (fun y hy => hn'.2.1 y (List.mem_of_mem_drop hy)), List.drop_drop, add_comm w_tot x₀,
        ← List.drop_drop, ← ha_drop]
  have hb_ar_eq : dropSeqIter (m.drop (d - x₀)) 0 = b_star := by
    rw [dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy)), ← hb_drop]
  have hmem_AR : (a_star.drop w_tot, b_star) ∈ F_AR :=
    mem_dkFam_iff.mpr ⟨⟨ha_ar_ne, hb_v.1⟩, x₀, 0, hx₀d, le_rfl, ha_ar_eq.symm, hb_ar_eq.symm⟩
  have hell_ge_D : D ≤ ellFam F_AR 2 := by
    have h1 := isValidSeq_length_pos (hF_AR _ hmem_AR).1
    have hp1 : 1 ≤ (a_star.drop w_tot)[0]'h1 := isValidSeq_pos (hF_AR _ hmem_AR).1 ⟨0, h1⟩
    have hle1 : (a_star.drop w_tot)[0]'h1 + b_star[0]'hb_pos - 1 ≤ ellPair (a_star.drop w_tot) b_star 2 := by
      simpa [ellPair] using le_ell_of_add (n := fun i => (a_star.drop w_tot)[i]) (m := fun j => b_star[j]) ⟨0, h1⟩ ⟨0, hb_pos⟩ rfl
    have hle2 : ellPair (a_star.drop w_tot) b_star 2 ≤ ellFam F_AR 2 :=
      Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hmem_AR
    omega
  have hW_AR : ∀ h ∈ Finset.Icc 1 D,
      (a_star.length + countGe b_star h - 1) - w_tot ≤ layerW F_AR h := by
    intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhD⟩
    have hBh : 1 ≤ countGe b_star h := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, hb_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb_starD]; exact hhD⟩⟩
    have hA1 : countGe (a_star.drop w_tot) 1 = a_star.length - w_tot := by
      rw [ns_countGe_drop_antitone ha_v.2.2]
      have h1 : countGe a_star 1 = a_star.length := by
        rw [countGe_eq_card_fin]
        have : Finset.univ.filter (fun i : Fin a_star.length => 1 ≤ a_star[i]) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha_v i
        rw [this, Finset.card_univ, Fintype.card_fin]
      rw [h1]
    have hsing := layerW_singleton_ge_of_countGe (hF_AR _ hmem_AR).1 (hF_AR _ hmem_AR).2
      (u := 1) (v := h) (by dsimp only; omega) hBh
    dsimp only at hsing
    rw [show 1 + h - 1 = h by omega, hA1] at hsing
    rw [layerW_eq_sup_singleton hF_AR h hh1]
    have hsup := Finset.le_sup (f := fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h) hmem_AR
    omega
  have hsum_AR : ∑ h ∈ Finset.Icc 1 D, ((a_star.length + countGe b_star h - 1) - (w_tot + X.card)) ≤
      targetLFam (dkFam (n.drop w_tot) m (d + X.card) 0) := by
    rw [hshift]
    have hsub : Finset.Icc 1 D ⊆ Finset.Icc 1 (ellFam F_AR 2) :=
      Finset.Icc_subset_Icc_right hell_ge_D
    calc ∑ h ∈ Finset.Icc 1 D, ((a_star.length + countGe b_star h - 1) - (w_tot + X.card))
        ≤ ∑ h ∈ Finset.Icc 1 D, (layerW F_AR h - X.card) :=
          Finset.sum_le_sum (fun h hh => by have := hW_AR h hh; omega)
      _ ≤ ∑ h ∈ Finset.Icc 1 (ellFam F_AR 2), (layerW F_AR h - X.card) :=
          Finset.sum_le_sum_of_subset hsub
  have hmax_eq : ∑ h ∈ Finset.Icc 1 D, max (w_tot + X.card) (a_star.length + countGe b_star h - 1) =
      D * (w_tot + X.card) + ∑ h ∈ Finset.Icc 1 D, ((a_star.length + countGe b_star h - 1) - (w_tot + X.card)) := by
    have h1 : D * (w_tot + X.card) = ∑ _h ∈ Finset.Icc 1 D, (w_tot + X.card) := by
      simp [Nat.card_Icc]
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by omega)
  have hDmul : D * (w_tot + X.card) = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
  dsimp only [w_tot, e_const] at hmax_eq hDmul hsum_AR hcs ⊢
  omega

/-- Closed-form `All-Blue` layer lower bounds for `k = 0` when `w_tot < b_star.length`. -/
lemma allBlue_layerW_ge {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d D : ℕ}
    (hD : 3 ≤ D) (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d 0)
    (ha_star2 : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).1) = 2)
    (w_tot : ℕ) (hw_lt_t : w_tot < b_star.length) :
    let F_AB := dkFam n (m.drop w_tot) d 0
    (a_star.length + b_star.length - 1) - w_tot ≤ layerW F_AB 1 ∧
    (countGe a_star 2 + b_star.length - 1) - w_tot ≤ layerW F_AB 2 ∧
    (∀ h, 1 ≤ h → h ≤ D → w_tot < countGe b_star h →
      (a_star.length + countGe b_star h - 1) - w_tot ≤ layerW F_AB h) ∧
    (∀ h, 2 ≤ h → h ≤ D → w_tot < countGe b_star (h - 1) →
      (countGe a_star 2 + countGe b_star (h - 1) - 1) - w_tot ≤ layerW F_AB h) := by
  intro F_AB
  have hF := isValidFam_dkFam hn hm d 0
  have ha_v := (hF (a_star, b_star) hmem_star).1
  have hb_v := (hF (a_star, b_star) hmem_star).2
  have ha_pos : 1 ≤ a_star.length := isValidSeq_length_pos ha_v
  rcases mem_dkFam_iff.mp hmem_star with ⟨_, x₀, c₀, hx₀d, hc₀0, ha_eq0, hb_eq0⟩
  dsimp only at ha_eq0 hb_eq0
  have hc₀ : c₀ = 0 := by omega
  subst hc₀
  have ha_drop : a_star = n.drop x₀ := by
    rw [ha_eq0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
  have hb_drop : b_star = m.drop (d - x₀) := by
    rw [hb_eq0, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
  have hb_len : b_star.length = m.length - (d - x₀) := by rw [hb_drop, List.length_drop]
  have hm' : IsValidSeq (m.drop w_tot) := isValidSeq_drop hm w_tot (by omega)
  have hF_AB : IsValidFam F_AB := isValidFam_dkFam hn hm' d 0
  have hb_ab_ne : b_star.drop w_tot ≠ [] :=
    List.length_pos_iff.mp (by rw [List.length_drop]; omega)
  have ha_ab_eq : dropSeqIter (n.drop x₀) 0 = a_star := by
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy)), ← ha_drop]
  have hb_ab_eq : dropSeqIter ((m.drop w_tot).drop (d - x₀)) 0 = b_star.drop w_tot := by
    rw [dropSeqIter_zero (fun y hy => hm'.2.1 y (List.mem_of_mem_drop hy)), List.drop_drop,
        add_comm w_tot (d - x₀), ← List.drop_drop, ← hb_drop]
  have hmem_AB : (a_star, b_star.drop w_tot) ∈ F_AB :=
    mem_dkFam_iff.mpr ⟨⟨ha_v.1, hb_ab_ne⟩, x₀, 0, hx₀d, le_rfl, ha_ab_eq.symm, hb_ab_eq.symm⟩
  have hA1 : countGe a_star 1 = a_star.length := by
    rw [countGe_eq_card_fin]
    have : Finset.univ.filter (fun i : Fin a_star.length => 1 ≤ a_star[i]) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha_v i
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hB1 : countGe b_star 1 = b_star.length := by
    rw [countGe_eq_card_fin]
    have : Finset.univ.filter (fun j : Fin b_star.length => 1 ≤ b_star[j]) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb_v j
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hA2 : 1 ≤ countGe a_star 2 := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, ha_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha_star2]⟩⟩
  have hcase_u1 : ∀ h, 1 ≤ h → h ≤ D → w_tot < countGe b_star h →
      (a_star.length + countGe b_star h - 1) - w_tot ≤ layerW F_AB h := by
    intro h hh1 _ hBh
    have hcb : countGe (b_star.drop w_tot) h = countGe b_star h - w_tot :=
      ns_countGe_drop_antitone hb_v.2.2 w_tot h
    have hsing := layerW_singleton_ge_of_countGe (hF_AB _ hmem_AB).1 (hF_AB _ hmem_AB).2
      (u := 1) (v := h) (by dsimp only; rw [hA1]; exact ha_pos) (by dsimp only; omega)
    dsimp only at hsing; rw [show 1 + h - 1 = h by omega, hA1, hcb] at hsing
    rw [layerW_eq_sup_singleton hF_AB h hh1]
    have hsup := Finset.le_sup (f := fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h) hmem_AB
    omega
  have hcase_u2 : ∀ h, 2 ≤ h → h ≤ D → w_tot < countGe b_star (h - 1) →
      (countGe a_star 2 + countGe b_star (h - 1) - 1) - w_tot ≤ layerW F_AB h := by
    intro h hh2 _ hBh
    have hcb : countGe (b_star.drop w_tot) (h - 1) = countGe b_star (h - 1) - w_tot :=
      ns_countGe_drop_antitone hb_v.2.2 w_tot (h - 1)
    have hsing := layerW_singleton_ge_of_countGe (hF_AB _ hmem_AB).1 (hF_AB _ hmem_AB).2
      (u := 2) (v := h - 1) hA2 (by dsimp only; omega)
    dsimp only at hsing; rw [show 2 + (h - 1) - 1 = h by omega, hcb] at hsing
    rw [layerW_eq_sup_singleton hF_AB h (by omega)]
    have hsup := Finset.le_sup (f := fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h) hmem_AB
    omega
  refine ⟨?_, ?_, hcase_u1, hcase_u2⟩
  · simpa [hB1] using hcase_u1 1 le_rfl (by omega) (by omega)
  · simpa [hB1] using hcase_u2 2 le_rfl (by omega) (by rw [show 2 - 1 = 1 by rfl, hB1]; exact hw_lt_t)

/-- **Closed-Form `All-Blue + X`-shift bound** for `k = 0` when `w_tot < b_star.length`:
for any function `g : ℕ → ℕ` with `∀ h ∈ Icc 1 D, g h ≤ layerW (dkFam n (m.drop w_tot) d 0) h`,
`D * (w_tot + X.card) + e_const + ∑ h ∈ Icc 1 D, (g h - X.card) ≤ G.edgeSet.ncard`. -/
lemma allBlue_X_closed_bound {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    (hG : ArrowsFam G (dkFam n m d 0))
    (hIH : IH_dk (targetLFam (dkFam n m d 0)))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d 0)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hKne : Ks ≠ []) (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hw_lt_t : (Ks.map (fun K => (K.card - 1) / 2)).sum < b_star.length) :
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let F_AB := dkFam n (m.drop w_tot) d 0
    D * (w_tot + X.card) + e_const +
      ∑ h ∈ Finset.Icc 1 (D + 1), (layerW F_AB h - X.card) ≤ G.edgeSet.ncard := by
  intro w_tot e_const F_AB
  have hcs := (dkFam_comp_split_ih hn hm hG ⟨(a_star, b_star), hmem_star⟩ hIH Ks hnd hdisj hKne
    hcomp he_del X he_X ∅ (Finset.empty_subset _) hD).2
  have hwR_eq : ∑ K ∈ (∅ : Finset (Finset (Fin N))), K.card / 2 = 0 := by simp
  have hwB_eq : ∑ K ∈ Ks.toFinset \ ∅, K.card / 2 = w_tot := by
    rw [Finset.sdiff_empty, List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp]
  rw [hwR_eq, hwB_eq, List.drop_zero] at hcs
  rcases mem_dkFam_iff.mp hmem_star with ⟨_, x₀, c₀, _, hc₀0, _, hb_eq0⟩
  dsimp only at hb_eq0
  have hc₀ : c₀ = 0 := by omega
  subst hc₀
  have hb_drop : b_star = m.drop (d - x₀) := by
    rw [hb_eq0, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
  have hb_len : b_star.length = m.length - (d - x₀) := by rw [hb_drop, List.length_drop]
  have hm' : IsValidSeq (m.drop w_tot) := isValidSeq_drop hm w_tot (by omega)
  have hshift := targetLFam_dkFam_shift hn hm' d 0 X.card
  rw [hshift] at hcs
  -- Note: `layerW F_AB h = 0` for any `h > ellFam F_AB 2`!
  have hW_zero_gt : ∀ h, ellFam F_AB 2 < h → layerW F_AB h = 0 := fun h hh => by
    unfold layerW
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hle
    have hanti : ellFam F_AB r ≤ ellFam F_AB 2 := ellFam_antitone (isValidFam_dkFam hn hm' d 0) le_rfl (Finset.mem_Icc.mp hr).1
    omega
  have hsum_le : ∑ h ∈ Finset.Icc 1 (D + 1), (layerW F_AB h - X.card) ≤
      ∑ h ∈ Finset.Icc 1 (ellFam F_AB 2), (layerW F_AB h - X.card) := by
    by_cases hle : D + 1 ≤ ellFam F_AB 2
    · exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hle)
    · have hsub : Finset.Icc 1 (ellFam F_AB 2) ⊆ Finset.Icc 1 (D + 1) :=
        Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_sdiff hsub]
      have h0 : ∑ h ∈ Finset.Icc 1 (D + 1) \ Finset.Icc 1 (ellFam F_AB 2), (layerW F_AB h - X.card) = 0 := by
        refine Finset.sum_eq_zero (fun h hh => ?_)
        have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1
        have h2 := (Finset.mem_sdiff.mp hh).2
        simp only [Finset.mem_Icc, h1.1, true_and, not_le] at h2
        rw [hW_zero_gt h h2]; simp
      rw [h0, zero_add]
  have hDmul : D * (w_tot + X.card) = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
  dsimp only [w_tot, e_const, F_AB] at hDmul hsum_le hcs ⊢
  omega

/-- **Simultaneous `tau_k` on `H` combining All-Red and All-Blue** for `k = 0`, `w_tot < min s t`:
`e_const + max (w_tot + r) (s + t - 1) + max (w_tot + r) (max (p + t - 1) (s + B_2 - 1)) +
  ∑ h ∈ Icc 3 (D - 1), max (w_tot + r) (s + B_h - 1) + (w_tot + r) ≤ e(G)`! -/
lemma sim_tau_H_box0_bound {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    (hG : ArrowsFam G (dkFam n m d 0))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d 0)
    (ha_star2 : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).1) = 2)
    (hb_starD : b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).2) = D)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hw_lt_s : (Ks.map (fun K => (K.card - 1) / 2)).sum < a_star.length)
    (hw_lt_t : (Ks.map (fun K => (K.card - 1) / 2)).sum < b_star.length) :
    let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let Δ := w_tot + X.card
    e_const + Δ +
      max Δ (a_star.length + b_star.length - 1) +
      max Δ (max (countGe a_star 2 + b_star.length - 1) (a_star.length + countGe b_star 2 - 1)) +
      ∑ h ∈ Finset.Icc 3 (D - 1), max Δ (a_star.length + countGe b_star h - 1) ≤
      G.edgeSet.ncard := by
  intro w_tot e_const Δ
  set G_rem := delIntEdgesList G Ks
  set H := deleteVertsEdges G_rem X
  have hF := isValidFam_dkFam hn hm d 0
  have ha_v := (hF (a_star, b_star) hmem_star).1
  have hb_v := (hF (a_star, b_star) hmem_star).2
  have ha_pos : 1 ≤ a_star.length := isValidSeq_length_pos ha_v
  have hb_pos : 1 ≤ b_star.length := isValidSeq_length_pos hb_v
  -- Get `G_rem → (a_star.drop w_tot, b_star)` (All-Red) and `G_rem → (a_star, b_star.drop w_tot)` (All-Blue)!
  have hAR_rem : Arrows G_rem (starForestL (a_star.drop w_tot)) (starForestL b_star) := by
    have h1 := arrows_of_comp_bipartition ha_v hb_v (hG _ hmem_star) Ks hdisj ∅
      Ks.toFinset Subset.rfl ∅ Subset.rfl
      (by simp [List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp]; exact hw_lt_s)
      (by simp; exact hb_pos)
    have hdel0 : deleteVertsEdges G_rem ∅ = G_rem := by ext u v; simp [deleteVertsEdges]
    have h1eq : a_star.drop ((∑ K ∈ Ks.toFinset, K.card / 2) + (∅ : Finset (Fin N)).card) = a_star.drop w_tot := by
      simp [List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp, w_tot]
    have h2eq : b_star.drop ((∑ K ∈ Ks.toFinset \ Ks.toFinset, K.card / 2) + ((∅ : Finset (Fin N)) \ ∅).card) = b_star := by
      simp
    rw [hdel0, h1eq, h2eq] at h1; exact h1
  have hAB_rem : Arrows G_rem (starForestL a_star) (starForestL (b_star.drop w_tot)) := by
    have h1 := arrows_of_comp_bipartition ha_v hb_v (hG _ hmem_star) Ks hdisj ∅
      ∅ (Finset.empty_subset _) ∅ Subset.rfl
      (by simp; exact ha_pos)
      (by simp [List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp]; exact hw_lt_t)
    have hdel0 : deleteVertsEdges G_rem ∅ = G_rem := by ext u v; simp [deleteVertsEdges]
    have h1eq : a_star.drop ((∑ K ∈ (∅ : Finset (Finset (Fin N))), K.card / 2) + (∅ : Finset (Fin N)).card) = a_star := by
      simp
    have h2eq : b_star.drop ((∑ K ∈ Ks.toFinset \ ∅, K.card / 2) + ((∅ : Finset (Fin N)) \ ∅).card) = b_star.drop w_tot := by
      simp [List.sum_toFinset _ hnd, lovasz_sum_half_eq Ks hcomp, w_tot]
    rw [hdel0, h1eq, h2eq] at h1; exact h1
  have ha_ar_v : IsValidSeq (a_star.drop w_tot) := isValidSeq_drop ha_v w_tot hw_lt_s
  have hb_ab_v : IsValidSeq (b_star.drop w_tot) := isValidSeq_drop hb_v w_tot hw_lt_t
  -- `H` arrows `F_H := dkFam (a_star.drop w_tot) b_star X.card 0`!
  set F_H := dkFam (a_star.drop w_tot) b_star X.card 0
  have hArrH : ArrowsFam H F_H := arrowsFam_deleteVertsEdges_pair ha_ar_v hb_v hAR_rem X
  have hst := sim_tau_H_edge_bound (by omega) Ks he_del X hHdeg he_X F_H
    (isValidFam_dkFam ha_ar_v hb_v X.card 0) hArrH
  dsimp only at hst
  -- Lower bound `lenFam F_H ≥ (a_star.length + b_star.length - 1) - Δ`!
  have hlenH : (a_star.length + b_star.length - 1) - Δ ≤ lenFam F_H := by
    by_cases hgt : Δ < a_star.length + b_star.length - 1
    · set x₁ := min X.card (a_star.length - w_tot - 1)
      have hx₁X : x₁ ≤ X.card := min_le_left _ _
      have ha1_ne : (a_star.drop w_tot).drop x₁ ≠ [] :=
        List.length_pos_iff.mp (by rw [List.length_drop, List.length_drop]; dsimp only [x₁]; omega)
      have hb1_ne : b_star.drop (X.card - x₁) ≠ [] :=
        List.length_pos_iff.mp (by rw [List.length_drop]; dsimp only [x₁, Δ]; omega)
      have hmem : ((a_star.drop w_tot).drop x₁, b_star.drop (X.card - x₁)) ∈ F_H :=
        mem_dkFam_iff.mpr ⟨⟨ha1_ne, hb1_ne⟩, x₁, 0, hx₁X, le_rfl,
          (dropSeqIter_zero (fun y hy => ha_ar_v.2.1 y (List.mem_of_mem_drop hy))).symm,
          (dropSeqIter_zero (fun y hy => hb_v.2.1 y (List.mem_of_mem_drop hy))).symm⟩
      have hsup := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
      change ((a_star.drop w_tot).drop x₁).length + (b_star.drop (X.card - x₁)).length - 1 ≤ lenFam F_H at hsup
      rw [List.length_drop, List.length_drop, List.length_drop] at hsup
      dsimp only [x₁, Δ] at hsup ⊢; omega
    · omega
  -- Lower bound `tauK H 1 ≥ max (p + t - 1) (s + B_2 - 1) - Δ`!
  have htau1 : max (countGe a_star 2 + b_star.length - 1) (a_star.length + countGe b_star 2 - 1) - Δ ≤ tauK H 1 := by
    have hA2 : 1 ≤ countGe a_star 2 := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, ha_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha_star2]⟩⟩
    have hB2 : 1 ≤ countGe b_star 2 := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, hb_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb_starD]; omega⟩⟩
    have ht1_a := tauK_ge_of_arrows_left hb_ab_v hAB_rem (k := 1) hA2
    have ht1_b := tauK_ge_of_arrows_right ha_ar_v hAR_rem (k := 1) hB2
    have hdrop1 : tauK G_rem 1 ≤ X.card + tauK H 1 := tauK_le_card_add_deleteVertsEdges G_rem X 1
    rw [List.length_drop] at ht1_a ht1_b
    change countGe a_star 2 + (b_star.length - w_tot) - 1 ≤ tauK G_rem 1 at ht1_a
    change (a_star.length - w_tot) + countGe b_star 2 - 1 ≤ tauK G_rem 1 at ht1_b
    dsimp only [Δ]; omega
  -- Lower bound `tauK H j ≥ (s + B_{j + 1} - 1) - Δ` for `j ∈ Icc 2 (D - 2)`!
  have htau_mid : ∀ j ∈ Finset.Icc 2 (D - 2),
      (a_star.length + countGe b_star (j + 1) - 1) - Δ ≤ tauK H j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjD⟩
    have hBj : 1 ≤ countGe b_star (j + 1) := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, hb_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb_starD]; omega⟩⟩
    have htj := tauK_ge_of_arrows_right ha_ar_v hAR_rem (k := j) hBj
    have hdropj : tauK G_rem j ≤ X.card + tauK H j := tauK_le_card_add_deleteVertsEdges G_rem X j
    rw [List.length_drop] at htj
    dsimp only [Δ]; omega
  -- Split `∑ k ∈ Icc 1 (D - 2), tauK H k = tauK H 1 + ∑ k ∈ Icc 2 (D - 2), tauK H k` and shift index `h = k + 1`!
  have hsplit : Finset.Icc 1 (D - 2) = insert 1 (Finset.Icc 2 (D - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (D - 2) := by simp
  rw [hsplit, Finset.sum_insert hnot1] at hst
  have hshift_sum : ∑ h ∈ Finset.Icc 3 (D - 1), ((a_star.length + countGe b_star h - 1) - Δ) ≤
      ∑ k ∈ Finset.Icc 2 (D - 2), tauK H k := by
    have hbij : ∑ h ∈ Finset.Icc 3 (D - 1), ((a_star.length + countGe b_star h - 1) - Δ) =
        ∑ k ∈ Finset.Icc 2 (D - 2), ((a_star.length + countGe b_star (k + 1) - 1) - Δ) := by
      refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
      · intro h₁ hh₁ h₂ hh₂ heq; simp only [Finset.mem_Icc] at hh₁ hh₂; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro h hh; simp only [Finset.mem_Icc] at hh; rw [show h - 1 + 1 = h by omega]
    rw [hbij]
    exact Finset.sum_le_sum htau_mid
  have hmax_mid : ∑ h ∈ Finset.Icc 3 (D - 1), max Δ (a_star.length + countGe b_star h - 1) =
      (D - 3) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1), ((a_star.length + countGe b_star h - 1) - Δ) := by
    have h1 : (D - 3) * Δ = ∑ _h ∈ Finset.Icc 3 (D - 1), Δ := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by omega)
  have hDsplit : D * w_tot + D * X.card = (D - 3) * Δ + 3 * Δ := by
    have : D = (D - 3) + 3 := by omega
    calc D * w_tot + D * X.card = D * Δ := (Nat.mul_add D w_tot X.card).symm
      _ = ((D - 3) + 3) * Δ := by rw [← this]
      _ = (D - 3) * Δ + 3 * Δ := Nat.add_mul _ _ _
  have hmax1 : lenFam F_H ≤ max (lenFam F_H) (tauK H 1) := le_max_left _ _
  change D * w_tot + e_const + D * X.card + max (lenFam F_H) (tauK H 1) +
    (tauK H 1 + ∑ k ∈ Finset.Icc 2 (D - 2), tauK H k) ≤ G.edgeSet.ncard at hst
  omega

/-- Helper: splitting `∑ h ∈ Icc 1 (D + 1), f h` into `h = 1`, `h ∈ Icc 2 (D - 1)`, `h = D`, `h = D + 1`. -/
lemma sum_Icc_1_D_succ (D : ℕ) (hD : 3 ≤ D) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 (D + 1), f h =
      f 1 + (∑ h ∈ Finset.Icc 2 (D - 1), f h) + f D + f (D + 1) := by
  have h1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc 1 (D - 1) = insert 1 (Finset.Icc 2 (D - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp; omega),
      h3, Finset.sum_insert (by simp)]
  omega

/-- Helper: splitting `∑ h ∈ Icc 1 D, f h` into `h = 1`, `h ∈ Icc 2 (D - 1)`, `h = D`. -/
lemma sum_Icc_1_D (D : ℕ) (hD : 3 ≤ D) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      f 1 + (∑ h ∈ Finset.Icc 2 (D - 1), f h) + f D := by
  have h2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc 1 (D - 1) = insert 1 (Finset.Icc 2 (D - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h2, Finset.sum_insert (by simp; omega), h3, Finset.sum_insert (by simp)]
  omega

/-- Helper: `countGe b 1 = b.length` for any valid sequence `b`. -/
lemma ns_countGe_one_eq_length {b : List ℕ} (hb : IsValidSeq b) : countGe b 1 = b.length := by
  rw [countGe_eq_card_fin]
  have : Finset.univ.filter (fun j : Fin b.length => 1 ≤ b[j]) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb j
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- Helper: `countGe b h` is antitone in `h`. -/
lemma ns_countGe_antitone (b : List ℕ) {u v : ℕ} (huv : u ≤ v) : countGe b v ≤ countGe b u := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin]
  exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans huv (Finset.mem_filter.mp hj).2⟩)

/-- **Box 1 Core Closure (`4 ≤ D`, `k = 0`, `t ≤ w_tot < s`)** whenever `p + t - 1 ≤ w_tot + r`
and `(W_D ≤ r + γ_tot ∨ D = 4)`: closed in 15 lines by `allRed_X_closed_bound`! -/
lemma box1_allRed_close {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    (hG : ArrowsFam G (dkFam n m d 0))
    (hell : ellFam (dkFam n m d 0) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnu : matchingNum G ≤ lenFam (dkFam n m d 0) - 1)
    (hno_b1 : ∀ p ∈ dkFam n m d 0, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2))
    (hIH : IH_dk (targetLFam (dkFam n m d 0)))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d 0)
    (ha_star2 : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).1) = 2)
    (hb_starD : b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d 0 _ hmem_star).2) = D)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hKne : Ks ≠ []) (hcomp : ∀ K ∈ Ks, LovaszComp G D 1 (D - 1) K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (husd : tauAB G 1 (D - 1) + 1 ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ((Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum))
    (hD4_usd : D = 4 → tauAB G 1 3 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum ∧
      5 * (Ks.map (domNumOn G)).sum ≤ 2 * (2 * (Ks.map (fun K => (K.card - 1) / 2)).sum + Ks.length) +
        (Ks.map (bdryDef G 4)).sum)
    (hcol_rem : HasABColoring (delIntEdgesList G Ks) 1 (D - 1))
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (ht_le_w : b_star.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum)
    (hw_lt_s : (Ks.map (fun K => (K.card - 1) / 2)).sum < a_star.length)
    (hcond : countGe a_star 2 + b_star.length - 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card ∧
      (layerW (dkFam n m d 0) D + layerW (dkFam n m d 0) (D + 1) ≤
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    targetLFam (dkFam n m d 0) ≤ G.edgeSet.ncard := by
  set F := dkFam n m d 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hF := isValidFam_dkFam hn hm d 0
  have ha_v := (hF (a_star, b_star) hmem_star).1
  have hb_v := (hF (a_star, b_star) hmem_star).2
  have hb_pos : 1 ≤ b_star.length := isValidSeq_length_pos hb_v
  have har := allRed_X_closed_bound (by omega) hn hm hG hIH a_star b_star hmem_star hb_starD
    Ks hnd hdisj hKne hcomp he_del X he_X hw_lt_s
  dsimp only at har
  have hstr := dkFam_zero_layerW_structure hn hm (by omega) hell a_star b_star hmem_star ha_star2
  dsimp only at hstr
  rw [targetLFam_eq_sum_layerW_D hF hell, sum_Icc_1_D_succ D (by omega)]
  rw [sum_Icc_1_D D (by omega)] at har
  have hB1 : countGe b_star 1 = b_star.length := ns_countGe_one_eq_length hb_v
  have hmid : ∑ h ∈ Finset.Icc 2 (D - 1), layerW F h ≤
      ∑ h ∈ Finset.Icc 2 (D - 1), max (w_tot + X.card) (a_star.length + countGe b_star h - 1) := by
    refine Finset.sum_le_sum (fun h hh => ?_)
    rcases Finset.mem_Icc.mp hh with ⟨hh2, hhD⟩
    rcases hstr.2.2.1 h hh2 (by omega) with hle | ⟨hle_t, _⟩
    · have hBm : countGe b_star (h - 1) ≤ b_star.length := List.length_filter_le _ _
      have := hcond.1; dsimp only [F, w_tot] at hle this ⊢; omega
    · dsimp only [F, w_tot] at hle_t ⊢; omega
  have hW1 : layerW F 1 ≤ max (w_tot + X.card) (a_star.length + countGe b_star 1 - 1) := by
    rw [hstr.2.1, hB1]; exact le_max_right _ _
  have hmaxD : w_tot + X.card ≤ max (w_tot + X.card) (a_star.length + countGe b_star D - 1) := le_max_left _ _
  have := hcond.2
  dsimp only [F, w_tot, e_const] at har hmid hW1 hmaxD this ⊢
  omega

end Erdos561
