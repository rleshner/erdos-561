module

public import Erdos561.Gap3.Core.Gap3CaseIK0LowDeg
public import Erdos561.Gap3.Core.Gap3CaseII

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Symmetry of `achievableSet Ks X`: for `y ≤ Δ := w_tot + X.card`,
`y ∈ achievableSet Ks X ↔ Δ - y ∈ achievableSet Ks X`. -/
lemma achievableSet_symm {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} {y : ℕ}
    (hy_le : y ≤ (Ks.map (fun K => K.card / 2)).sum + X.card) :
    y ∈ achievableSet Ks X ↔
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y ∈ achievableSet Ks X := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set Δ := w_tot + X.card
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hfwd : ∀ z ≤ Δ, z ∈ achievableSet Ks X → Δ - z ∈ achievableSet Ks X := by
    intro z hz hzm
    rcases mem_achievableSet_iff.mp hzm with ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
    refine mem_achievableSet_iff.mpr ⟨Ks.toFinset \ Ks_R, Finset.sdiff_subset, X.card - r₁, Nat.sub_le .., ?_⟩
    have hsp : ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 + ∑ K ∈ Ks_R, K.card / 2 = w_tot := by
      rw [Finset.sum_sdiff hsub, hsum_all]
    omega
  constructor
  · exact hfwd y hy_le
  · intro h
    have h2 := hfwd (Δ - y) (Nat.sub_le ..) h
    rwa [Nat.sub_sub_self hy_le] at h2

/-- For ANY `|Ks| ≥ 2`, `D ≥ 3`, and `D * W_top ≤ 2 * e_const(Ks)`, erasing **ANY** `K ∈ Ks`
preserves `W_top ≤ e_const(Ks.erase K)` and `1 ≤ w_tot(Ks.erase K)`! -/
theorem erase_any_K_wtop_le {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hlen : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {W_top : ℕ} (hWtop : D * W_top ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K : Finset (Fin N)} (hK : K ∈ Ks) :
    W_top ≤ ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ∧
    1 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum := by
  have her_len : 1 ≤ (Ks.erase K).length := by have := List.length_erase_of_mem hK; omega
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 ∈ Ks.erase K := List.exists_mem_of_length_pos (by omega)
  have hK2_in : K2 ∈ Ks := List.mem_of_mem_erase hK2
  have hw_pos : 1 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum := by
    have hge2 := (hcomp K2 hK2_in).hge
    have hle2 : (K2.card - 1) / 2 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨K2, hK2, rfl⟩)
    omega
  refine ⟨?_, hw_pos⟩
  rcases Nat.lt_or_ge W_top 2 with hWlt2 | hWge2
  · rcases Nat.eq_zero_or_pos W_top with rfl | hWpos
    · exact Nat.zero_le _
    ·
      have hb2 := (hcomp K2 hK2_in).hb_le
      have hle2 : (D - bdryDef G D K2) / 2 ≤ ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨K2, hK2, rfl⟩)
      omega
  · exact selective_drop_Kstar hD hnd hcomp hWge2 hWtop hK

/-- **Universal Trapped-Layer Gap Upper Bound**:
Whenever `h ∈ Icc 1 D` is trapped under `Ks_sub` (`Δ_sub + layerW F_sub h < layerW F h`),
there exist `K* ∈ Ks_sub` and `Ks₁ ⊆ Ks_sub.toFinset.erase K*` with `X.card + 2 ≤ K*.card / 2` and
`layerW F h + X.card + 1 ≤ Δ_sub + K*.card / 2`! -/
theorem trapped_layer_gap_ub {N : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hodd_sub : ∀ K ∈ Ks_sub, Odd K.card) {X : Finset (Fin N)}
    {h : ℕ} (hh : 1 ≤ h)
    (htrap : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h <
      layerW (shiftFam n m d S 0) h) :
    ∃ K_star ∈ Ks_sub,
      X.card + 2 ≤ K_star.card / 2 ∧
      layerW (shiftFam n m d S 0) h + X.card + 1 ≤
        ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) + K_star.card / 2 := by
  set F := shiftFam n m d S 0
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ_sub := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by rcases hodd_sub K hK with ⟨w, hw⟩; omega)
  obtain ⟨p, hpF, hp_eq⟩ := Finset.exists_mem_eq_sup F hFne (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  rcases p with ⟨a, b⟩
  have hW_eq : layerW F h = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF_val h hh, hp_eq]
  have hW_pos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by omega
  obtain ⟨u, v, _, _, huv, hAu, hBv, hW_uv⟩ :=
    layerW_singleton_achieved (hF_val _ hpF).1 (hF_val _ hpF).2 hh hW_pos
  have hW_val : layerW F h = countGe a u + countGe b v - 1 := by rw [hW_eq, hW_uv]
  have hno_y : ∀ y ∈ achievableSet Ks_sub X, y < countGe a u → Δ_sub - y < countGe b v → False := by
    intro y hy hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hpF hnd_sub hodd_sub hy hh (le_of_eq huv.symm) hya hyb
    change countGe a u + countGe b v - 1 ≤ Δ_sub + layerW F_sub h at hdrop
    omega
  have hΔ_mem : Δ_sub ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
    ⟨Ks_sub.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_sub, hw_eq]⟩
  have hca_le : countGe a u ≤ Δ_sub := by
    by_contra hgt; push Not at hgt
    exact hno_y Δ_sub hΔ_mem hgt (by dsimp only at hBv; omega)
  have hnot_ach : countGe a u - 1 ∉ achievableSet Ks_sub X := fun hach =>
    hno_y (countGe a u - 1) hach (by dsimp only at hAu; omega) (by omega)
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hw_ge, hW1_lt, hW1K_gt⟩ :=
    exists_gap_partition_of_not_achievable Ks_sub hnd_sub X (t_val := countGe a u - 1) (by omega) hnot_ach
  set Ks₂ := (Ks_sub.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  have hsum_all : ∑ K ∈ Ks_sub.toFinset, K.card / 2 = w_sub := by rw [List.sum_toFinset _ hnd_sub, hw_eq]
  have herase : w_star + ∑ K ∈ Ks_sub.toFinset.erase K_star, K.card / 2 = w_sub := by
    rw [← hsum_all]; exact Finset.add_sum_erase Ks_sub.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
  have hpart : W₂ + W₁ = ∑ K ∈ Ks_sub.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
  have hW1r_mem : W₁ + X.card ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
  have hcb_le : countGe b v ≤ W₂ + w_star := by
    by_contra hgt; push Not at hgt
    exact hno_y (W₁ + X.card) hW1r_mem (by omega) (by omega)
  exact ⟨K_star, hK_mem, hw_ge, by omega⟩

/-- **Tight-Upper Gap Partition Lemma**:
Whenever `(c_a, c_b)` is trapped in `achievableSet Ks X` (`Δ < c_a + c_b - 1`, no `y ∈ A` hits
`y < c_a ∧ Δ - y < c_b`) AND `(s, c_b)` is NOT trapped (`∃ y₀ ∈ A, y₀ < s ∧ Δ - y₀ < c_b`),
choosing `y_R := min {y ∈ A | c_a ≤ y}` produces `(K*, Ks₁, Ks₂)` with
`r + 2 ≤ w*`, `W₁ + r < c_a ≤ W₁ + w* < s`, and `W₂ + r < c_b ≤ W₂ + w*`! -/
theorem exists_gap_partition_tight_upper {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} {c_a c_b s : ℕ}
    (hca_pos : 1 ≤ c_a) (_hcb_pos : 1 ≤ c_b)
    (hsum_gt : (Ks.map (fun K => K.card / 2)).sum + X.card < c_a + c_b - 1)
    (htrap : ∀ y ∈ achievableSet Ks X, y < c_a →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < c_b → False)
    (hnot_trap : ∃ y₀ ∈ achievableSet Ks X, y₀ < s ∧
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y₀ < c_b) :
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w_star := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      X.card + 2 ≤ w_star ∧
      W₁ + X.card < c_a ∧ c_a ≤ W₁ + w_star ∧ W₁ + w_star < s ∧
      W₂ + X.card < c_b ∧ c_b ≤ W₂ + w_star := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set Δ := w_tot + X.card
  obtain ⟨y₀, hy₀A, hy₀s, hy₀b⟩ := hnot_trap
  have hca_le_y₀ : c_a ≤ y₀ := by
    by_contra hlt; push Not at hlt; exact htrap y₀ hy₀A hlt hy₀b
  set cands := (achievableSet Ks X).filter (fun y => c_a ≤ y)
  have hcne : cands.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀A, hca_le_y₀⟩⟩
  obtain ⟨y_R, hyR_mem, hyR_min⟩ := Finset.exists_min_image cands id hcne
  have hyR_A : y_R ∈ achievableSet Ks X := (Finset.mem_filter.mp hyR_mem).1
  have hca_le_yR : c_a ≤ y_R := (Finset.mem_filter.mp hyR_mem).2
  have hyR_le_y₀ : y_R ≤ y₀ := hyR_min y₀ (Finset.mem_filter.mpr ⟨hy₀A, hca_le_y₀⟩)
  have hyR_lt_s : y_R < s := lt_of_le_of_lt hyR_le_y₀ hy₀s
  rcases mem_achievableSet_iff.mp hyR_A with ⟨Ks_R, hKsR_sub, r_R, hrR_le, hyR_eq⟩
  have hca1_not : c_a - 1 ∉ achievableSet Ks X := fun h => htrap (c_a - 1) h (by omega) (by omega)
  have hrR_zero : r_R = 0 := by
    by_contra hne
    have hm1 : y_R - 1 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks_R, hKsR_sub, r_R - 1, by omega, by omega⟩
    have hlt : y_R - 1 < c_a := by
      by_contra hge; push Not at hge
      have := hyR_min (y_R - 1) (Finset.mem_filter.mpr ⟨hm1, hge⟩); dsimp only [id] at this; omega
    have heq : y_R - 1 = c_a - 1 := by omega
    exact hca1_not (heq ▸ hm1)
  subst hrR_zero
  rw [add_zero] at hyR_eq
  have hKsR_pos : (Ks_R.filter (fun K => 1 ≤ K.card / 2)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : ∑ K ∈ Ks_R, K.card / 2 = 0 := Finset.sum_eq_zero (fun K hK => by
      by_contra hne
      have hm : K ∈ Ks_R.filter (fun K => 1 ≤ K.card / 2) := Finset.mem_filter.mpr ⟨hK, by omega⟩
      rw [hemp] at hm; simp at hm)
    omega
  obtain ⟨K_star, hK_flt⟩ := hKsR_pos
  have hK_R : K_star ∈ Ks_R := (Finset.mem_filter.mp hK_flt).1
  have hK_pos : 1 ≤ K_star.card / 2 := (Finset.mem_filter.mp hK_flt).2
  have hK_all : K_star ∈ Ks.toFinset := hKsR_sub hK_R
  set Ks₁ := Ks_R.erase K_star
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star := Finset.erase_subset_erase K_star hKsR_sub
  have hyR_split : W₁ + w_star = y_R := by
    have := Finset.add_sum_erase Ks_R (fun K => K.card / 2) hK_R
    change w_star + W₁ = ∑ K ∈ Ks_R, K.card / 2 at this; omega
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
    rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) hK_all
  have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
  have hW1r_lt : W₁ + X.card < c_a := by
    by_contra hge; push Not at hge
    by_cases hlt_yR : W₁ + X.card < y_R
    · have hm : W₁ + X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
        ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
      have := hyR_min (W₁ + X.card) (Finset.mem_filter.mpr ⟨hm, hge⟩); dsimp only [id] at this; omega
    · push Not at hlt_yR
      -- `W₁ < y_R` and `y_R ≤ W₁ + X.card`, so `y_R - 1 ∈ A`!
      have hm1 : y_R - 1 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
        ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), (y_R - 1) - W₁, by omega, by omega⟩
      have hlt : y_R - 1 < c_a := by
        by_contra hge'; push Not at hge'
        have := hyR_min (y_R - 1) (Finset.mem_filter.mpr ⟨hm1, hge'⟩); dsimp only [id] at this; omega
      have heq : y_R - 1 = c_a - 1 := by omega
      exact hca1_not (heq ▸ hm1)
  have hW1r_mem : W₁ + X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
  have hcb_le : c_b ≤ W₂ + w_star := by
    by_contra hgt; push Not at hgt
    exact htrap (W₁ + X.card) hW1r_mem hW1r_lt (by omega)
  have hw_ge2 : X.card + 2 ≤ w_star := by
    by_contra hlt; push Not at hlt
    have hEq : W₁ + X.card + 1 = y_R := by omega
    omega
  exact ⟨K_star, List.mem_toFinset.mp hK_all, Ks₁, hKs₁_sub, hw_ge2, hW1r_lt, by omega, by omega,
    by change W₂ + X.card < c_b; omega, hcb_le⟩

/-- **Universal Multi-`K` Layer Separation (`|Ks| ≥ 2`, ALL `D ≥ 3`)**:
Applying `hEr` to a maximum-`w` component `K_max ∈ Ks` produces `h_rem ∈ Icc 1 D` with
`layerW F h_rem + X.card + 1 ≤ Δ`, so EVERY trapped layer `h ∈ T(Ks)` satisfies `h < h_rem ≤ D`
(hence `D ∉ T(Ks)` and `layerW F D + X.card + 1 ≤ Δ`)! -/
theorem multi_K_layer_separation {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    ∃ h_rem ∈ Finset.Icc 1 D,
      layerW F h_rem + X.card + 1 ≤ Δ ∧
      (∀ h ∈ Finset.Icc 1 D,
        Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) h < layerW F h →
        h < h_rem) := by
  intro F Δ
  have hKne : Ks.toFinset.Nonempty := by
    cases Ks with
    | nil => simp at hK2
    | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  obtain ⟨K_max, hKmax_f, hKmax_ge⟩ := Finset.exists_max_image Ks.toFinset (fun K => K.card / 2) hKne
  have hKmax : K_max ∈ Ks := List.mem_toFinset.mp hKmax_f
  have her_wt := (erase_any_K_wtop_le hD hnd hK2 hcomp hWtop_2e hKmax).1
  obtain ⟨h_rem, hhrem_I, hhrem_trap⟩ := hEr K_max hKmax her_wt
  have hnd_er : (Ks.erase K_max).Nodup := hnd.erase K_max
  have hodd_er : ∀ K ∈ Ks.erase K_max, Odd K.card := fun K hK => (hcomp K (List.mem_of_mem_erase hK)).hodd
  obtain ⟨K₂, hK₂_er, _, hWrem_le⟩ :=
    trapped_layer_gap_ub hn hm hS hFne hnd_er hodd_er (Finset.mem_Icc.mp hhrem_I).1 hhrem_trap
  have hK₂_in : K₂ ∈ Ks := List.mem_of_mem_erase hK₂_er
  have hK₂_le : K₂.card / 2 ≤ K_max.card / 2 := hKmax_ge K₂ (List.mem_toFinset.mpr hK₂_in)
  have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
      (K_max.card - 1) / 2 + ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum := by
    have hperm : Ks.Perm (K_max :: Ks.erase K_max) := List.perm_cons_erase hKmax
    simpa [List.map_cons, List.sum_cons] using (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
  have hodd_max := oddDegDComp_card_eq (hcomp K_max hKmax)
  have hWrem_bd : layerW F h_rem + X.card + 1 ≤ Δ := by
    change layerW F h_rem + X.card + 1 ≤ _ at hWrem_le
    dsimp only [Δ]; omega
  refine ⟨h_rem, hhrem_I, hWrem_bd, fun h _ htrap => ?_⟩
  by_contra hge; push Not at hge
  have hanti := layerW_antitone_h F hge
  omega

/-- **Global Sum-Drop IH Closure**: For ANY sublist `Ks_sub ⊆ Ks` with `1 ≤ Δ_sub` and
`targetLFam F ≤ D * Δ_sub + e_const(Ks_sub) + targetLFam F_sub` (even when `T(Ks_sub) ≠ ∅`!),
`hIH` closes `targetLFam F ≤ G.edgeSet.ncard`! -/
theorem multi_K_sum_drop_IH_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup) (hdisj_sub : Ks_sub.Pairwise Disjoint)
    (hsub_mem : ∀ K ∈ Ks_sub, K ∈ Ks) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hΔ_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hsum_drop : targetLFam (shiftFam n m d S 0) ≤
      D * ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  exact selective_drop_IH_close_of_target hn hm hS hG hIH hnd_sub hdisj_sub hsub_mem
    hcomp he_X hsum_drop (targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd_sub
      (fun K hk => hcomp K (hsub_mem K hk)) hΔ_pos)

/-- Helper: For any `Nodup` list `Ks` and `p ≤ Ks.length`, iteratively erasing a maximum-`card/2`
element `p` times produces a sublist `Ks_sub` of length `Ks.length - p` whose erased elements
all have `card / 2` at least as large as every remaining element. -/
private lemma exists_top_p_erase_sublist {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (p : ℕ) (hp : p ≤ Ks.length) :
    ∃ Ks_sub : List (Finset (Fin N)),
      Ks_sub.Sublist Ks ∧ Ks_sub.length = Ks.length - p ∧
      ∀ K ∈ Ks, K ∉ Ks_sub → ∀ K' ∈ Ks_sub, K'.card / 2 ≤ K.card / 2 := by
  induction p with
  | zero =>
    exact ⟨Ks, List.Sublist.refl _, by simp, fun _ _ hnot => absurd ‹_› hnot⟩
  | succ p' ih =>
    obtain ⟨Ks_prev, hsub_p, hlen_p, hge_p⟩ := ih (by omega)
    have hne : Ks_prev.toFinset.Nonempty := by
      cases h : Ks_prev with
      | nil => rw [h] at hlen_p; simp at hlen_p; omega
      | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    obtain ⟨K_max, hKm_f, hKm_ge⟩ := Finset.exists_max_image Ks_prev.toFinset (fun K => K.card / 2) hne
    have hKm : K_max ∈ Ks_prev := List.mem_toFinset.mp hKm_f
    refine ⟨Ks_prev.erase K_max, List.erase_sublist.trans hsub_p, ?_, ?_⟩
    · rw [List.length_erase_of_mem hKm, hlen_p]; omega
    · intro K hK hnot K' hK'
      have hK'_prev : K' ∈ Ks_prev := List.mem_of_mem_erase hK'
      by_cases hKp : K ∈ Ks_prev
      · have hnd_p : Ks_prev.Nodup := hnd.sublist hsub_p
        have hEq : K = K_max := by
          by_contra hne'
          exact hnot ((hnd_p.mem_erase_iff).mpr ⟨hne', hKp⟩)
        rw [hEq]
        exact hKm_ge K' (List.mem_toFinset.mpr hK'_prev)
      · exact hge_p K hK hKp K' hK'_prev

/-- **`D = 3` Iterated Top-`p` Erasure Bound**:
For `D = 3`, `|Ks| ≥ 2`, `3 * W_4 ≤ 2 * e_const`, `1 ∉ T(Ks)`, `T(Ks) ≠ ∅`, and `hEr`:
Either `targetLFam F ≤ G.edgeSet.ncard` directly via `selective_drop_IH_close`, OR
`2 ∈ T(Ks)` AND `layerW F 3 + layerW F 4 + X.card ≤ Δ + 1`! -/
theorem d3_multi_K_W3_add_W4_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 4)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    (hWtop_2e : 3 * layerW (shiftFam n m d S 0) 4 ≤
      2 * (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : 3 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_not_trapped : layerW (shiftFam n m d S 0) 1 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1)
    (hTne : ∃ h ∈ Finset.Icc 1 3,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) 4 ≤
        ((Ks.erase K).map (fun K' => (3 - bdryDef G 3 K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 3,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    targetLFam F ≤ G.edgeSet.ncard ∨
      (Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW F 2 ∧
       layerW F 3 + layerW F 4 + X.card ≤ Δ + 1) := by
  intro F Δ
  have hFne : F.Nonempty := ⟨(a_top, b_top), hmem⟩
  obtain ⟨h_rem, hhrem_I, hWrem_bd, hlt_rem⟩ :=
    multi_K_layer_separation (D := 3) le_rfl hn hm hS hFne hnd hK2 hcomp hWtop_2e hEr
  obtain ⟨h_t, hht_I, hht_trap⟩ := hTne
  have hht_lt : h_t < h_rem := hlt_rem h_t hht_I hht_trap
  have hht_ne1 : h_t ≠ 1 := by intro h1; subst h1; omega
  have hht_eq2 : h_t = 2 := by
    rcases Finset.mem_Icc.mp hht_I with ⟨h1, _⟩
    rcases Finset.mem_Icc.mp hhrem_I with ⟨_, h3⟩; omega
  have hhrem_eq3 : h_rem = 3 := by
    rcases Finset.mem_Icc.mp hhrem_I with ⟨_, h3⟩; omega
  subst hht_eq2; subst hhrem_eq3
  have hW3_bd : layerW F 3 + X.card + 1 ≤ Δ := hWrem_bd
  by_cases hW4_le2 : layerW F 4 ≤ 2
  · exact Or.inr ⟨hht_trap, by omega⟩
  · push Not at hW4_le2
    have hec_each : ∀ K ∈ Ks, (3 - bdryDef G 3 K) / 2 = 1 := fun K hK => by
      have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega
    have hec_len : (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = Ks.length := by
      rw [show Ks.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks.map (fun _ => 1) from
            List.map_congr_left hec_each]
      simp
    have hK_w2 : ∀ K ∈ Ks, 2 ≤ K.card / 2 := fun K hK => by
      have := (hcomp K hK).hge_odd ⟨1, rfl⟩; have := oddDegDComp_card_eq (hcomp K hK); omega
    set W4 := layerW F 4
    set p := Ks.length - W4
    have h2p : W4 ≤ 2 * p := by omega
    have hp_le : p ≤ Ks.length := Nat.sub_le ..
    obtain ⟨Ks_sub, hsub_L, hlen_sub, htop_ge⟩ := exists_top_p_erase_sublist Ks hnd p hp_le
    have hnd_sub : Ks_sub.Nodup := hnd.sublist hsub_L
    have hdisj_sub : Ks_sub.Pairwise Disjoint := hdisj.sublist hsub_L
    have hmem_sub : ∀ K ∈ Ks_sub, K ∈ Ks := fun K hK => hsub_L.subset hK
    have hec_sub : (Ks_sub.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = W4 := by
      rw [show Ks_sub.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks_sub.map (fun _ => 1) from
            List.map_congr_left (fun K hK => hec_each K (hmem_sub K hK))]
      simp [hlen_sub]; omega
    have hΔsub_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card := by
      obtain ⟨K0, hK0⟩ : ∃ K0, K0 ∈ Ks_sub := List.exists_mem_of_length_pos (by omega)
      have h1 := (hcomp K0 (hmem_sub K0 hK0)).hge
      have hle : (K0.card - 1) / 2 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨K0, hK0, rfl⟩)
      omega
    by_cases hT0 : ∀ h ∈ Finset.Icc 1 3,
        layerW F h ≤ ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks_sub X)) 0) h
    · left
      exact selective_drop_IH_close le_rfl hn hm hS hG hell hIH hnd_sub hdisj_sub hmem_sub hcomp he_X
        (by dsimp only [F, W4] at hec_sub ⊢; rw [hec_sub]) hT0 (targetLFam_shiftFam_extract_lt le_rfl hn hm hS hell hnd_sub
          (fun K hK => hcomp K (hmem_sub K hK)) hΔsub_pos)
    · right; refine ⟨hht_trap, ?_⟩
      push Not at hT0
      obtain ⟨h_f, hhf_I, hhf_trap⟩ := hT0
      obtain ⟨K_f, hKf_sub, _, hWf_le⟩ :=
        trapped_layer_gap_ub hn hm hS hFne hnd_sub
          (fun K hK => (hcomp K (hmem_sub K hK)).hodd) (Finset.mem_Icc.mp hhf_I).1 hhf_trap
      have hsub_tf : Ks_sub.toFinset ⊆ Ks.toFinset := fun K hK =>
        List.mem_toFinset.mpr (hmem_sub K (List.mem_toFinset.mp hK))
      set E_er := Ks.toFinset \ Ks_sub.toFinset
      have hEer_card : E_er.card = p := by
        have h1 : E_er.card + Ks_sub.toFinset.card = Ks.toFinset.card := Finset.card_sdiff_add_card_eq_card hsub_tf
        rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd_sub, hlen_sub] at h1
        omega
      have hEer_ne : E_er.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨K_1, hK1_er⟩ := hEer_ne
      have hK1_in : K_1 ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hK1_er).1
      have hK1_not : K_1 ∉ Ks_sub := fun h => (Finset.mem_sdiff.mp hK1_er).2 (List.mem_toFinset.mpr h)
      have hK1_ge : K_f.card / 2 ≤ K_1.card / 2 := htop_ge K_1 hK1_in hK1_not K_f hKf_sub
      have hEer_sum_ge : K_f.card / 2 + 2 * (p - 1) ≤ ∑ K ∈ E_er, K.card / 2 := by
        have hsp := Finset.add_sum_erase E_er (fun K => K.card / 2) hK1_er
        have hrest : 2 * (p - 1) ≤ ∑ K ∈ E_er.erase K_1, K.card / 2 := by
          calc 2 * (p - 1) = ∑ _K ∈ E_er.erase K_1, 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hK1_er, hEer_card, smul_eq_mul, mul_comm]
            _ ≤ ∑ K ∈ E_er.erase K_1, K.card / 2 := Finset.sum_le_sum (fun K hK =>
                hK_w2 K (List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1))
        omega
      have hw_all_eq : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ hnd]
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
      have hw_sub_eq : ∑ K ∈ Ks_sub.toFinset, K.card / 2 = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ hnd_sub]
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_sub K hK)); omega)
      have hw_split : ∑ K ∈ E_er, K.card / 2 + ∑ K ∈ Ks_sub.toFinset, K.card / 2 =
          ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hsub_tf
      have hWf_bd : layerW F h_f + W4 + X.card ≤ Δ + 1 := by
        change layerW F h_f + X.card + 1 ≤ _ at hWf_le
        dsimp only [Δ, W4] at hWf_le ⊢; omega
      have hhf_eq3 : h_f = 3 := by
        have hlt2 : layerW F h_f < layerW F 2 := by
          change Δ + _ < layerW F 2 at hht_trap
          dsimp only [Δ, W4] at hWf_bd hht_trap hW4_le2 ⊢; omega
        by_contra hne
        have hle2 : h_f ≤ 2 := by rcases Finset.mem_Icc.mp hhf_I with ⟨_, h3⟩; omega
        have hanti := layerW_antitone_h F hle2
        omega
      subst hhf_eq3; exact hWf_bd

/-- **Unified One-Sided `D = 3` Multi-`K` Core Bound (Handles BOTH Branch 3A and Branch 3B!)**:
Given `Arrows G (starForestL a) (starForestL b)`, `matchingNum G ≤ a.length + b.length - 2`,
`Ks = {K*} ⊔ Ks₁ ⊔ Ks₂` (`OddDegDComp G 3 K`, `ν(G[K]) = w(K)`), `H = (G - Ks) - X`,
`s' := a.length - W₁ > w*`, and `1 ≤ t' := b.length - (W₂ + r) ≤ w*`, proves:
`s' + countGe (a.drop W₁) 2 + 2 * t' ≤ r + 2 * w* + e_const + e(H) + 1`! -/
private lemma d3_multi_K_side_close {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs'_gt : K_star.card / 2 < a.length - ∑ K ∈ Ks₁, K.card / 2)
    (ht'_pos : 1 ≤ b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (ht'_le : b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let s' := a.length - W₁
    let t' := b.length - (W₂ + X.card)
    let w_star := K_star.card / 2
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    s' + countGe (a.drop W₁) 2 + 2 * t' ≤
      X.card + 2 * w_star + (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum + H.edgeSet.ncard + 1 := by
  intro W₁ W₂ s' t' w_star H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set a' := a.drop W₁
  set e_const := (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have ha'_len : a'.length = s' := List.length_drop
  have hca'2_le_ex : countGe a' 2 ≤ excessSum a' := by
    rw [countGe_eq_card_fin]; unfold excessSum
    rw [Finset.card_filter]
    refine Finset.sum_le_sum (fun i _ => ?_); split_ifs <;> omega
  have hec_len : e_const = Ks.length := by
    dsimp only [e_const]
    rw [show Ks.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks.map (fun _ => 1) from
          List.map_congr_left (fun K hK => by have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega)]
    simp
  have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
          (deleteVertsEdges H U).Adj x y) ∧
        Nonempty ((starForestL a).Copy R) := by
    intro U hUc
    let H_R := deleteVertsEdges H U
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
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
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U) (H₂ := ⊥) hb hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
      dsimp only [Ks₂, W₂, t'] at hle hUc ht'_pos; omega
  have hK_pos_len : 1 ≤ Ks.length := List.length_pos_of_mem hK_mem
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
  rcases hUB_end with hUB_eq | hUB_deg1
  · -- Subcase 1: `d_B^* ≥ 2` (`U_B.card = t' - 1`, `2 * (t' - 1) + e(H_R) ≤ e(H)`)!
    obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of U_B (by omega)
    have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_B) (Ks₁ := Ks₁)
      (K_star := K_star) hRsub ha cA).1
    change excessSum a' + a'.length ≤ 2 * w_star + (deleteVertsEdges H U_B).edgeSet.ncard at h1
    omega
  · -- Subcase 2: `Δ(H - U_B) ≤ 1`!
    set H₂ := deleteVertsEdges H U_B
    set k₂ := U_B.card
    set k₁ := (t' - 1) - k₂
    have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
    by_cases htau_lt : k₂ + H₂.edgeSet.ncard < t'
    · -- Subcase 2a: `τ_H < t'` (`vertex_isolation_bound_with_U`)!
      have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
        (X := X) (U₂ := U_B) ha hb hArr hK_mem hKs₁_sub
        (by dsimp only [H₂, H, k₂, Ks₂, W₂, t'] at htau_lt ⊢; omega)
        (by dsimp only [H₂, H, k₂, Ks₂, W₂, t'] at htau_lt ht'_le ⊢; omega)
      change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
      omega
    · -- Subcase 2b: `t' ≤ τ_H` (`smart_u1_matching_bound_allKs` + `red_Kstar_HR_edge_bounds.2`)!
      have hH₂_le_Grem : H₂ ≤ delIntEdgesList G Ks := le_trans (deleteVertsEdges_le _ _) (deleteVertsEdges_le _ _)
      have hH₂_le_G : H₂ ≤ G := by
        refine le_trans hH₂_le_Grem (fun x y hxy => ?_)
        have haux : ∀ L : List (Finset (Fin N)), ∀ G₀ : SimpleGraph (Fin N),
            (delIntEdgesList G₀ L).Adj x y → G₀.Adj x y := by
          intro L; induction L with
          | nil => intro _ h; exact h
          | cons K L' ih => intro G₀ h; exact ((delIntEdges_adj G₀ K x y).mp (ih (delIntEdges G₀ K) h)).1
        exact haux Ks G hxy
      have hnuK' : ∀ K ∈ Ks, matchingNum (inducedOn G K) = K.card / 2 := fun K hK => by
        rw [hnuK K hK]; have := oddDegDComp_card_eq (hcomp K hK); omega
      obtain ⟨U₁, hU₁_card, hHR_add, hmatch_all⟩ :=
        smart_u1_matching_bound_allKs hH₂_le_G hH₂_deg hnd hdisj hnuK' (k₁ := k₁) (by omega)
      set H_R := deleteVertsEdges H₂ U₁
      have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v => le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
      have hHR_le_Grem : H_R ≤ delIntEdgesList G Ks := le_trans (deleteVertsEdges_le _ _) hH₂_le_Grem
      have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = H_R := by
        ext x y; simp only [H_R, H₂, deleteVertsEdges, Finset.mem_union, not_or]; tauto
      have hUc : (U_B ∪ U₁).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
      obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
      rw [hdel_un] at hRsub
      have hRed2_raw := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
        hRsub ha cA).2 hHR_deg
      have hbdryK_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
        unfold bdryEdgeCount; rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
        exact Finset.card_le_card (Finset.filter_subset ..)
      have hRed2 : excessSum a' + 2 * a'.length + bdryEdgeCount H_R K_star ≤
          K_star.card + 2 * H_R.edgeSet.ncard := by
        change excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard - bdryEdgeCount H_R K_star at hRed2_raw
        omega
      have hbdry_split : bdryEdgeCount H_R (Ks.toFinset.biUnion id) ≤
          bdryEdgeCount H_R K_star + bdryEdgeCount H_R ((Ks.toFinset.erase K_star).biUnion id) := by
        unfold bdryEdgeCount
        have hsub : H_R.edgeFinset.filter (fun e => ∃ v ∈ Ks.toFinset.biUnion id, v ∈ e) ⊆
            H_R.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) ∪
            H_R.edgeFinset.filter (fun e => ∃ v ∈ (Ks.toFinset.erase K_star).biUnion id, v ∈ e) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heH, v, hvA, hve⟩
          rcases Finset.mem_biUnion.mp hvA with ⟨K, hK, hvK⟩
          by_cases hEq : K = K_star
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, v, hEq ▸ hvK, hve⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨heH, v, Finset.mem_biUnion.mpr ⟨K, Finset.mem_erase.mpr ⟨hEq, hK⟩, hvK⟩, hve⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hbdry_rest : bdryEdgeCount H_R ((Ks.toFinset.erase K_star).biUnion id) ≤ e_const - 1 := by
        have h1 := bdryEdgeCount_le_sum_bdryDef hHR_le_Grem hcomp (Finset.erase_subset K_star Ks.toFinset)
        have h2 : ∑ K ∈ Ks.toFinset.erase K_star, bdryDef G 3 K ≤ (Ks.toFinset.erase K_star).card := by
          calc ∑ K ∈ Ks.toFinset.erase K_star, bdryDef G 3 K
              ≤ ∑ _K ∈ Ks.toFinset.erase K_star, 1 := Finset.sum_le_sum (fun K hK =>
                  (hcomp K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))).hb_le)
            _ = (Ks.toFinset.erase K_star).card := by simp
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_mem), List.toFinset_card_of_nodup hnd] at h2
        omega
      have hwtot_eq : (Ks.map (fun K => K.card / 2)).sum = W₁ + W₂ + w_star := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => K.card / 2)).sum := List.sum_toFinset _ hnd
        have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = ∑ K ∈ Ks.toFinset, K.card / 2 :=
          Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
        omega
      have hW1_lt : W₁ < a.length := by omega
      have hW2r_lt : W₂ + X.card < b.length := by
        change 1 ≤ b.length - (W₂ + X.card) at ht'_pos; omega
      have heH_HR : 2 * k₂ + k₁ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
        change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e
        change H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard at hHR_add
        omega
      have ht'_eq : k₂ + k₁ + 1 = t' := by
        change k₂ ≤ t' - 1 at hUB_le; omega
      have hec_pos : 1 ≤ e_const := by omega
      have hRed2' : countGe a' 2 + 2 * s' + bdryEdgeCount H_R K_star ≤
          2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
        rw [ha'_len, hK_card] at hRed2; omega
      have hs'_gt' : w_star + 1 ≤ s' := hs'_gt
      have ht'_le' : t' ≤ w_star := ht'_le
      have hec_sub : (e_const - 1) + 1 = e_const := Nat.sub_add_cancel hec_pos
      rcases hmatch_all with hmatch | hall_bdry
      · change (Ks.map (fun K => K.card / 2)).sum + k₁ + H_R.edgeSet.ncard -
          bdryEdgeCount H_R (Ks.toFinset.biUnion id) ≤ matchingNum G at hmatch
        have hmatch' : w_star + k₁ + H_R.edgeSet.ncard + 2 ≤
            s' + X.card + t' + bdryEdgeCount H_R K_star + (e_const - 1) := by
          have h1 : W₁ + s' = a.length := Nat.add_sub_of_le (le_of_lt hW1_lt)
          have h2 : W₂ + X.card + t' = b.length := Nat.add_sub_of_le (le_of_lt hW2r_lt)
          omega
        change s' + countGe a' 2 + 2 * t' ≤ X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1
        linarith only [hRed2', hmatch', heH_HR, ht'_eq, ht'_le', hec_sub]
      · change bdryEdgeCount H_R (Ks.toFinset.biUnion id) = H_R.edgeSet.ncard at hall_bdry
        have hall' : H_R.edgeSet.ncard ≤ bdryEdgeCount H_R K_star + (e_const - 1) := by omega
        change s' + countGe a' 2 + 2 * t' ≤ X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1
        linarith only [hRed2', hall', heH_HR, ht'_eq, hs'_gt', ht'_le', hec_sub]

theorem gap3_leaf3_d3_multi_K_caseII {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 4)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = 3)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = 3 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : 3 * layerW (shiftFam n m d S 0) 4 ≤
      2 * (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : 3 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hTne : ∃ h ∈ Finset.Icc 1 3,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) 4 ≤
        ((Ks.erase K).map (fun K' => (3 - bdryDef G 3 K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 3,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, _⟩ := shiftFam_layerW_upper_k0 (D := 3) le_rfl hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  have h1_not_trapped : layerW F 1 ≤ Δ + layerW F' 1 := by
    obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 1) (u := 1) (v := 1) le_rfl (by omega)
      (by rw [ns_countGe_one_eq_length ha_v]; exact hya)
      (by rw [ns_countGe_one_eq_length hb_v]; exact hyb)
    rw [ns_countGe_one_eq_length ha_v, ns_countGe_one_eq_length hb_v] at hdrop
    change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hdrop
    omega
  rcases d3_multi_K_W3_add_W4_le hn hm hS hG hell hIH a_top b_top hmem Ks hnd hdisj hK2 hcomp
      hWtop_2e X he_X h1_not_trapped hTne hEr with hdone | ⟨h2_trap, hW34⟩
  · exact hdone
  · have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + layerW F 3 + layerW F 4 := by
      rw [targetLFam_eq_sum_layerW_D hF_val hell,
          show Finset.Icc 1 (3 + 1) = insert 1 (insert 2 (insert 3 {4})) by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    have hlen_F : lenFam F = a_top.length + b_top.length - 1 := by
      apply le_antisymm
      · refine Finset.sup_le (fun p hp => ?_)
        obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
        have hcz : c = 0 := by omega
        subst hcz
        rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hxa
        rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hxb
        obtain ⟨_, x0, hx0S, c0, hc0, hx0a, hx0b⟩ := mem_shiftFam_iff.mp hmem
        have hc0z : c0 = 0 := by omega
        subst hc0z; dsimp only at hx0a hx0b
        rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hx0a
        rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hx0b
        have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
        have hxle := hS x hxS; have hx0le := hS x0 hx0S
        have hpa : p.1.length = n.length - x := by rw [hxa, List.length_drop]
        have hpb : p.2.length = m.length - (d - x) := by rw [hxb, List.length_drop]
        have ha0l : a_top.length = n.length - x0 := by rw [hx0a, List.length_drop]
        have hb0l : b_top.length = m.length - (d - x0) := by rw [hx0b, List.length_drop]
        omega
      · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
    have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
      have := isValidSeq_length_pos ha_v; have := isValidSeq_length_pos hb_v; omega
    have hca2_pos : 1 ≤ countGe a_top 2 :=
      Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) 2).mp (by omega))
    have hcb2_pos : 1 ≤ countGe b_top 2 :=
      Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
    have h2_trap' : Δ + layerW F' 2 < layerW F 2 := h2_trap
    have hW34' : layerW F 3 + layerW F 4 + X.card ≤ Δ + 1 := hW34
    by_cases hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1
    · -- **Branch 3A**: `W_2 = countGe a_top 2 + b_top.length - 1`!
      have hW2_val : layerW F 2 = countGe a_top 2 + b_top.length - 1 := by rw [hW2_eq]; exact max_eq_left hbrA
      have htrapA : ∀ y ∈ achievableSet Ks X, y < countGe a_top 2 →
          ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
        intro y hy hya hyb
        have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
          hy (h := 2) (u := 2) (v := 1) (by omega) (by omega) hya
          (by rw [ns_countGe_one_eq_length hb_v]; omega)
        rw [ns_countGe_one_eq_length hb_v] at hdrop
        change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega
      obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, _, hW1r_lt, _, hs_gt, hW2r_lt, ht_le⟩ :=
        exists_gap_partition_tight_upper hnd hca2_pos (isValidSeq_length_pos hb_v)
          (by omega) htrapA (by
            obtain ⟨y, hy, hya, hyb⟩ := h1_hit; exact ⟨y, hy, hya, by omega⟩)
      set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set W₂ := ∑ K ∈ Ks₂, K.card / 2
      set w_star := K_star.card / 2
      have hΔ_split : Δ = W₁ + W₂ + X.card + w_star := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
        omega
      have hside := d3_multi_K_side_close ha_v hb_v (hG _ hmem) hnu_ab hnd hdisj hcomp hnuK
        hK_mem hKs₁_sub (X := X) (by change w_star < a_top.length - W₁; omega)
        (by change 1 ≤ b_top.length - (W₂ + X.card); omega)
        (by change b_top.length - (W₂ + X.card) ≤ w_star; omega)
      have hca2_dr := countGe_le_add_drop ha_v.2.2 W₁ 2
      change (a_top.length - W₁) + countGe (a_top.drop W₁) 2 + 2 * (b_top.length - (W₂ + X.card)) ≤
        X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1 at hside
      omega
    · -- **Branch 3B**: `W_2 = a_top.length + countGe b_top 2 - 1` (symmetric via `Arrows.symm`!)
      push Not at hbrA
      have hW2_val : layerW F 2 = a_top.length + countGe b_top 2 - 1 := by rw [hW2_eq]; exact max_eq_right (le_of_lt hbrA)
      have htrapB : ∀ z ∈ achievableSet Ks X, z < countGe b_top 2 →
          ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length → False := by
        intro z hz hzb hza
        have hz_le : z ≤ (Ks.map (fun K => K.card / 2)).sum + X.card := achievableSet_le_delta hnd hz
        have hyA : ((Ks.map (fun K => K.card / 2)).sum + X.card) - z ∈ achievableSet Ks X :=
          (achievableSet_symm hnd hz_le).mp hz
        have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
          hyA (h := 2) (u := 1) (v := 2) (by omega) (by omega)
          (by rw [ns_countGe_one_eq_length ha_v]; exact hza) (by omega)
        rw [ns_countGe_one_eq_length ha_v] at hdrop
        change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
      have h1_hit_sym : ∃ z ∈ achievableSet Ks X, z < b_top.length ∧
          ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length := by
        obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
        have hy_le := achievableSet_le_delta hnd hyA
        exact ⟨((Ks.map (fun K => K.card / 2)).sum + X.card) - y,
          (achievableSet_symm hnd hy_le).mp hyA, by omega, by omega⟩
      obtain ⟨K_star, hK_mem, Ks₂, hKs₂_sub, _, hW2r_lt, _, ht_gt, hW1r_lt, hs_le⟩ :=
        exists_gap_partition_tight_upper hnd hcb2_pos (isValidSeq_length_pos ha_v)
          (by omega) htrapB h1_hit_sym
      set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
      set W₂ := ∑ K ∈ Ks₂, K.card / 2
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set w_star := K_star.card / 2
      have hΔ_split : Δ = W₁ + W₂ + X.card + w_star := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
        have hpart : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₂_sub
        omega
      have hArr_sym : Arrows G (starForestL b_top) (starForestL a_top) := by
        intro R hRG
        have hcompl : G \ R ≤ G := fun _ _ h => h.1
        rcases hG _ hmem (G \ R) hcompl with h1 | h2
        · right; exact h1
        · left
          have heq : G \ (G \ R) = R := by
            ext x y; simp only [SimpleGraph.sdiff_adj]
            exact ⟨fun ⟨_, hnot⟩ => by by_contra hR; exact hnot ⟨‹_›, hR⟩,
              fun hR => ⟨hRG hR, fun h => h.2 hR⟩⟩
          rwa [heq] at h2
      have hside := d3_multi_K_side_close hb_v ha_v hArr_sym (by omega) hnd hdisj hcomp hnuK
        hK_mem hKs₂_sub (X := X) (by change w_star < b_top.length - W₂; omega)
        (by change 1 ≤ a_top.length - (W₁ + X.card); omega)
        (by change a_top.length - (W₁ + X.card) ≤ w_star; omega)
      have hcb2_dr := countGe_le_add_drop hb_v.2.2 W₂ 2
      change (b_top.length - W₂) + countGe (b_top.drop W₂) 2 + 2 * (a_top.length - (W₁ + X.card)) ≤
        X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1 at hside
      omega

set_option maxHeartbeats 400000 in
/-- For `D ≥ 4` and `C_hit = ∅`, the trapped second row in Branch A is
`W_2 = countGe a_top 2 + b_top.length - 1`. This equality is automatic when `countGe b_top 2 = 1`. -/
theorem gap3_leaf3_d4_multi_K_2inT_noChit_brA {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hW2_val : layerW F 2 = countGe a_top 2 + b_top.length - 1 := by rw [hW2_eq]; exact max_eq_left hbrA
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hca2_pos : 1 ≤ countGe a_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) 2).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have h2W_ec : 2 * layerW F (D + 1) ≤ e_const := by
    have : 4 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD; omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have htrapA : ∀ y ∈ achievableSet Ks X, y < countGe a_top 2 →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
    intro y hy hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hy (h := 2) (u := 2) (v := 1) (by omega) (by omega) hya
      (by rw [ns_countGe_one_eq_length hb_v]; omega)
    rw [ns_countGe_one_eq_length hb_v] at hdrop
    change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, _, hW1r_lt, hca2_le, hs_gt, hW2r_lt, ht_le⟩ :=
    exists_gap_partition_tight_upper hnd hca2_pos (isValidSeq_length_pos hb_v)
      (by dsimp only [Δ, w_tot] at h2_trap; omega) htrapA (by
        obtain ⟨y, hy, hya, hyb⟩ := h1_hit; exact ⟨y, hy, hya, by omega⟩)
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set Δ' := W₁ + W₂ + X.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have hΔ_split : Δ = Δ' + w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hG_lb : D * Δ' + D * w_star + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have h1 : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    have h2 : D * Δ = D * Δ' + D * w_star := by rw [hΔ_split, Nat.mul_add]
    dsimp only [Δ, w_tot, e_const, H] at he_del he_X h1 h2 ⊢; omega
  have hW1_lt_s : W₁ < s := by dsimp only [W₁, w_star, s] at hs_gt ⊢; omega
  have hW2r_lt_t : W₂ + X.card < t := hW2r_lt
  have hs'_gt : w_star < s' := by dsimp only [W₁, w_star, s, s'] at hs_gt ⊢; omega
  have ht'_pos : 1 ≤ t' := by dsimp only [W₂, t, t'] at hW2r_lt_t ⊢; omega
  have ht'_le : t' ≤ w_star := by dsimp only [W₂, w_star, t, t'] at ht_le ⊢; omega
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have hca'2_le : countGe a' 2 ≤ w_star := by
    rw [ns_countGe_drop_antitone ha_v.2.2 W₁ 2]
    dsimp only [W₁, w_star] at hca2_le ⊢; omega
  have hca'2_le_s' : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
  have hcb'2_eq : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) := ns_countGe_drop_antitone hb_v.2.2 (W₂ + X.card) 2
  have hcb'2_le_t' : countGe b' 2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb'2_le_Wtop : countGe b' 2 ≤ layerW F (D + 1) := by omega
  set B := (Finset.Icc 3 D).filter (fun h => countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  have hB_sub2 : B ⊆ Finset.Icc 2 D := fun h hB =>
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).2⟩
  have h2_notB : 2 ∉ B := fun h2 => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hB_card_le : B.card ≤ D - 2 := by
    have hle : B.card ≤ (Finset.Icc 3 D).card := Finset.card_le_card (Finset.filter_subset ..)
    rw [Nat.card_Icc] at hle; omega
  have hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ ∅), layerW F h ≤ countGe a_top h + t - 1 := by
    intro h hh; rw [Finset.union_empty] at hh
    rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotB⟩
    by_cases h2 : h = 2
    · subst h2; exact le_of_eq hW2_val
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega,
        (Finset.mem_Icc.mp hI).2⟩
      have hnot : ¬ countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 :=
        fun hlt => hnotB (Finset.mem_filter.mpr ⟨hI3, hlt⟩)
      have hnc := hno_Chit h hI3
      exact le_trans hnc (max_le le_rfl (not_lt.mp hnot))
  have hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := fun h hB => by
    have hI3 := (Finset.mem_filter.mp hB).1
    have hlt := (Finset.mem_filter.mp hB).2
    exact le_trans (hno_Chit h hI3) (max_le (le_of_lt hlt) le_rfl)
  by_cases hB0 : B = ∅
  · -- **Subcase 4A-1 (`B = ∅`)**: `t > Δ'` closes via `Ks.erase K*` IH; `t ≤ Δ'` via `pull_top_out_of_drop` + `uncond_forest_bound`!
    have hWh_allA : ∀ h ∈ Finset.Icc 2 D, layerW F h ≤ countGe a_top h + t - 1 := fun h hh =>
      hWh_A h (by rw [hB0, Finset.union_empty, Finset.sdiff_empty]; exact hh)
    by_cases hΔ'_lt : Δ' < t
    · let Ks' := Ks.erase K_star
      have hnd' : Ks'.Nodup := hnd.erase K_star
      have hdisj' : Ks'.Pairwise Disjoint := hdisj.sublist List.erase_sublist
      have hsub' : ∀ K ∈ Ks', K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
      obtain ⟨hec', hΔ'_pos⟩ := erase_any_K_wtop_le (by omega) hnd hK2 hcomp hWtop_2e hK_mem
      have hw'_eq : (Ks'.map (fun K => (K.card - 1) / 2)).sum = W₁ + W₂ := by
        have h1 : (Ks'.map (fun K => (K.card - 1) / 2)).sum = (Ks'.map (fun K => K.card / 2)).sum := by
          congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
        have htf : Ks'.toFinset = Ks.toFinset.erase K_star := by ext K; simp [Ks', hnd.mem_erase_iff]
        rw [h1, ← List.sum_toFinset _ hnd', htf]
        have hsd := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
        change W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 at hsd; omega
      refine selective_drop_IH_close (by omega) hn hm hS hG hell hIH hnd' hdisj' hsub' hcomp he_X hec' ?_
        (targetLFam_shiftFam_extract_lt (by omega) hn hm hS hell hnd'
          (fun K hK => hcomp K (hsub' K hK)) (by dsimp only [Ks']; omega))
      intro h hh
      have hy0 : 0 ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
      have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
        hy0 (h := h) (u := h) (v := 1) (Finset.mem_Icc.mp hh).1 (by omega)
        (by have := (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) h).mp (by have := (Finset.mem_Icc.mp hh).2; omega); omega)
        (by rw [ns_countGe_one_eq_length hb_v]; change Δ' < t at hΔ'_lt; omega)
      rw [ns_countGe_one_eq_length hb_v] at hdrop
      by_cases h1 : h = 1
      · subst h1; rw [ns_countGe_one_eq_length ha_v] at hdrop; dsimp only [F, s, t] at hW1_eq ⊢; omega
      · have hA_h := hWh_allA h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        dsimp only [F, s, t] at hA_h ⊢; omega
    · have hW1_ge_t' : t' ≤ W₁ := by omega
      have hglob := (sum_layerW_k0_global (by omega) ha_v hb_v ha_le_D hW1_eq
        (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
        (by intro h hh; rw [Finset.union_empty, Finset.sdiff_empty] at hh; exact hWh_allA h hh)
        (by simp) (by simp)).1 rfl
      simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero] at hglob
      change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ (excessSum a_top + s) + D * (t - 1) at hglob
      have hpull := pull_top_out_of_drop ha_v (by omega) ha_le_D W₁
      have huf := uncond_forest_bound ha_v hb_v hArr_ab hK_mem (hcomp K_star hK_mem).hodd hKs₁_sub (X := X)
        (by omega) ht'_pos ht'_le
      change excessSum a' + a'.length + t' ≤ 2 * w_star + 1 + H.edgeSet.ncard at huf
      have hmul_D : D * Δ' = D * W₁ + D * (W₂ + X.card) := by
        have : Δ' = W₁ + (W₂ + X.card) := by omega
        rw [this, Nat.mul_add]
      have hmul_W1 : D * W₁ = W₁ + (D - 1) * W₁ := by
        have : D = 1 + (D - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hmul_t : D * (t - 1) = D * (W₂ + X.card) + D * (t' - 1) := by
        have : t - 1 = (W₂ + X.card) + (t' - 1) := by omega
        rw [this, Nat.mul_add]
      have hmul_t' : D * (t' - 1) + D = D * t' := by
        calc D * (t' - 1) + D = D * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
          _ = D * t' := by rw [Nat.sub_add_cancel ht'_pos]
      have hmul_t'2 : D * t' = t' + t' + (D - 2) * t' := by
        have : D = 1 + 1 + (D - 2) := by omega
        conv_lhs => rw [this, Nat.add_mul, Nat.add_mul, one_mul]
      have hcaD_le : countGe a_top D ≤ layerW F (D + 1) := by omega
      have hrest : (D - 2) * t' ≤ (D - 2) * w_star := Nat.mul_le_mul_left _ ht'_le
      have hwD : 2 * w_star + (D - 2) * w_star = D * w_star := by
        have : 2 + (D - 2) = D := by omega
        calc 2 * w_star + (D - 2) * w_star = (2 + (D - 2)) * w_star := by ring
          _ = D * w_star := by rw [this]
      linarith only [hLF_sum, hglob, hpull, huf, hmul_D, hmul_W1, hmul_t, hmul_t', hmul_t'2,
        hW1_ge_t', hcaD_le, h2W_ec, hrest, hwD, hG_lb, hD]
  · -- **Subcase 4A-2 (`B.Nonempty`, `1 ≤ B.card ≤ D - 2`, `2 ∉ B`)**:
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
    have hdrop_B1 := (sum_layerW_k0_drop (by omega) ha_v hb_v ha_le_D hW1_lt_s hW2r_lt_t hW1_eq
      hB_sub2 (Finset.empty_subset _) (Finset.disjoint_empty_right _) hWh_A hWh_B (by simp)).2 hBne
    simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero, h2_notB, ↓reduceIte] at hdrop_B1
    change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a' D ≤
      D * Δ' + (excessSum a' + a'.length) + countGe a' 2 +
      (D - B.card) * (b'.length - 1) + B.card * (countGe b' 2 - 1) at hdrop_B1
    rw [ha'_len, hb'_len] at hdrop_B1
    have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t' - 1 →
        ∃ (R : SimpleGraph (Fin N)),
          (∀ x y, R.Adj x y → (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
            (deleteVertsEdges H U).Adj x y) ∧
          Nonempty ((starForestL a_top).Copy R) := by
      intro U hUc
      let H_R := deleteVertsEdges H U
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
      · exact ⟨R, fun _ _ h => h.2, hred⟩
      · obtain ⟨cB⟩ := hblue; exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y →
            (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
            by_cases hEq : K = K_star
            · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
            · by_cases h1 : K ∈ Ks₁
              · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
              · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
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
        have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U) (H₂ := ⊥) hb_v hB_cov cB
        simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
        dsimp only [Ks₂, W₂, t, t'] at hle hUc ht'_pos; omega
    obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
    rcases hUB_end with hUB_eq | hUB_deg1
    · -- `d_B^* ≥ 2`!
      obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of U_B (by omega)
      have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_B) (Ks₁ := Ks₁)
        (K_star := K_star) hRsub ha_v cA).1
      change excessSum a' + a'.length ≤ 2 * w_star + (deleteVertsEdges H U_B).edgeSet.ncard at h1
      rw [ha'_len] at h1
      have heH_use : 2 * (t' - 1) + (deleteVertsEdges H U_B).edgeSet.ncard ≤ H.edgeSet.ncard := by
        rw [← hUB_eq]; exact hUB_e
      have hsplit_t : (D - B.card) * (t' - 1) = 2 * (t' - 1) + (D - B.card - 2) * (t' - 1) := by
        have : D - B.card = 2 + (D - B.card - 2) := by omega
        conv_lhs => rw [this, Nat.add_mul]
      have hsplit_b : B.card * (countGe b' 2 - 1) = (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
        have : B.card = 1 + (B.card - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hrem_t : (D - B.card - 2) * (t' - 1) ≤ (D - B.card - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hrem_b : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hwD : 2 * w_star + w_star + (D - B.card - 2) * w_star + (B.card - 1) * w_star = D * w_star := by
        have : 2 + 1 + (D - B.card - 2) + (B.card - 1) = D := by omega
        calc 2 * w_star + w_star + (D - B.card - 2) * w_star + (B.card - 1) * w_star
            = (2 + 1 + (D - B.card - 2) + (B.card - 1)) * w_star := by ring
          _ = D * w_star := by rw [this]
      have hcb_m1_W : countGe b' 2 - 1 ≤ layerW F (D + 1) := by omega
      linarith only [hLF_sum, hdrop_B1, h1, heH_use, hsplit_t, hsplit_b, hrem_t, hrem_b, hwD,
        hca'2_le, hcb_m1_W, h2W_ec, hG_lb]
    · -- `Δ(H - U_B) ≤ 1`!
      set H₂ := deleteVertsEdges H U_B
      set k₂ := U_B.card
      set k₁ := (t' - 1) - k₂
      have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
      have hD_B_ge1 : 1 ≤ D - B.card - 1 := by omega
      have hsplit_t1 : (D - B.card) * (t' - 1) = (t' - 1) + (D - B.card - 1) * (t' - 1) := by
        have : D - B.card = 1 + (D - B.card - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hsplit_b1 : B.card * (countGe b' 2 - 1) = (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
        have : B.card = 1 + (B.card - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hrem_t1 : (D - B.card - 1) * (t' - 1) + (D - B.card - 1) ≤ (D - B.card - 1) * w_star := by
        calc (D - B.card - 1) * (t' - 1) + (D - B.card - 1) = (D - B.card - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
          _ = (D - B.card - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
          _ ≤ (D - B.card - 1) * w_star := Nat.mul_le_mul_left _ ht'_le
      have hrem_b1 : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hwD2 : 2 * w_star + (D - B.card - 1) * w_star + (B.card - 1) * w_star = D * w_star := by
        have : 2 + (D - B.card - 1) + (B.card - 1) = D := by omega
        calc 2 * w_star + (D - B.card - 1) * w_star + (B.card - 1) * w_star
            = (2 + (D - B.card - 1) + (B.card - 1)) * w_star := by ring
          _ = D * w_star := by rw [this]
      by_cases htau_lt : k₂ + H₂.edgeSet.ncard < t'
      · -- `τ_H < t'` (`vertex_isolation_bound_with_U`)!
        have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
          (X := X) (U₂ := U_B) ha_v hb_v hArr_ab hK_mem hKs₁_sub
          (by dsimp only [H₂, H, k₂, Ks₂, W₂, t, t'] at htau_lt ⊢; omega)
          (by dsimp only [H₂, H, k₂, Ks₂, W₂, t, t'] at htau_lt ht'_le ⊢; omega)
        change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
        rw [ha'_len, hK_card] at hiso
        have htau_eH : k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by
          change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e; omega
        have ht'_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
        have hcb_m1_W : countGe b' 2 - 1 ≤ layerW F (D + 1) := by omega
        linarith only [hLF_sum, hdrop_B1, hiso, hca'2_le_s', htau_eH, ht'_sub,
          hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hcb_m1_W, h2W_ec, hG_lb, hD_B_ge1]
      · -- `t' ≤ τ_H`: split `k₂ < countGe b' 2` (`vertex_isolation_bound_with_U_deg2`) vs `countGe b' 2 ≤ k₂` (`red_Kstar_HR_extra_bounds.2`)!
        by_cases hk2_lt : k₂ < countGe b' 2
        · have hiso := vertex_isolation_bound_with_U_deg2 (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
            (X := X) (U₂ := U_B) ha_v hb_v hArr_ab hK_mem hKs₁_sub hH₂_deg
            (by dsimp only [k₂, Ks₂, W₂, b'] at hk2_lt ⊢; exact hk2_lt)
            (by dsimp only [k₂, Ks₂, W₂, b'] at hk2_lt hcb'2_le_t' ht'_le ⊢; omega)
          change excessSum a' + 2 * a'.length + countGe b' 2 ≤ K_star.card + 1 + k₂ at hiso
          rw [ha'_len, hK_card] at hiso
          have hk2_eH : (t' - 1) + k₂ ≤ H.edgeSet.ncard := by
            change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e; omega
          have hcb_sub : (countGe b' 2 - 1) + 1 = countGe b' 2 := Nat.sub_add_cancel (by omega)
          have hW_ec : layerW F (D + 1) ≤ e_const := by omega
          linarith only [hLF_sum, hdrop_B1, hiso, hca'2_le_s', hk2_eH, hcb_sub,
            hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hW_ec, hG_lb, hD_B_ge1]
        · push Not at hk2_lt
          obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
            smart_u1_matching_bound_allKs (G := H₂) (Ks := []) le_rfl hH₂_deg
              (by simp) (by simp) (by simp) (k₁ := k₁) (by omega)
          set H_R := deleteVertsEdges H₂ U₁
          have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v => le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
          have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = H_R := by
            ext x y; simp only [H_R, H₂, deleteVertsEdges, Finset.mem_union, not_or]; tauto
          have hUc : (U_B ∪ U₁).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
          obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
          rw [hdel_un] at hRsub
          have hRed_cg2 := (red_Kstar_HR_extra_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
            hRsub ha_v cA).2 hHR_deg
          change countGe a' 2 + excessSum a' + a'.length ≤ K_star.card + H_R.edgeSet.ncard at hRed_cg2
          rw [ha'_len, hK_card] at hRed_cg2
          have heH_HR : (t' - 1) + k₂ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
            change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e
            change H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard at hU₁_e
            omega
          have hW_ec : layerW F (D + 1) ≤ e_const := by omega
          have hcb_le_k2 : countGe b' 2 - 1 ≤ k₂ := by omega
          linarith only [hLF_sum, hdrop_B1, hRed_cg2, heH_HR, hcb_le_k2,
            hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hW_ec, hG_lb, hD_B_ge1]

/-- The multi-component dispatcher handles the sum-drop induction bound, `D = 3`, and the
empty-`C_hit` case of Branch A at `D ≥ 4`. In the remaining branches with `D ≥ 4`,
a trapped row forces `W_D(F) + r + 1 ≤ Δ`. -/
theorem gap3_leaf3_multi_K_dispatch
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hTne : ∃ h ∈ Finset.Icc 1 D,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (hres_caseI : (∀ y ∈ achievableSet Ks X, y < a_top.length →
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    (hres_d4 : 4 ≤ D →
      (∃ y ∈ achievableSet Ks X, y < a_top.length ∧
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length) →
      layerW (shiftFam n m d S 0) D + X.card + 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card →
      ((∃ h ∈ Finset.Icc 3 D,
          max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
          layerW (shiftFam n m d S 0) h) ∨
        layerW (shiftFam n m d S 0) 2 ≤ ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 ∨
        (2 ≤ countGe b_top 2 ∧ countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1)) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases hno_hit : ∀ y ∈ achievableSet Ks X, y < a_top.length →
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False
  · exact hres_caseI hno_hit
  · push Not at hno_hit
    obtain ⟨y0, hy0A, hy0a, hy0b, _⟩ := hno_hit
    have h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length :=
      ⟨y0, hy0A, hy0a, hy0b⟩
    by_cases hD3 : D = 3
    · subst hD3
      exact gap3_leaf3_d3_multi_K_caseII hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X he_X h1_hit hTne hEr
    · have hD4 : 4 ≤ D := by omega
      have hFne : (shiftFam n m d S 0).Nonempty := ⟨(a_top, b_top), hmem⟩
      obtain ⟨h_rem, hhrem_I, hWrem_bd, _⟩ :=
        multi_K_layer_separation hD hn hm hS hFne hnd hK2 hcomp hWtop_2e hEr
      have hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card := by
        have hanti := layerW_antitone_h (shiftFam n m d S 0) (Finset.mem_Icc.mp hhrem_I).2
        omega
      by_cases hChit : ∃ h ∈ Finset.Icc 3 D,
          max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
          layerW (shiftFam n m d S 0) h
      · exact hres_d4 hD4 h1_hit hWD_bd (Or.inl hChit)
      · push Not at hChit
        by_cases h2T : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet Ks X)) 0) 2 <
            layerW (shiftFam n m d S 0) 2
        · by_cases hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1
          · exact gap3_leaf3_d4_multi_K_2inT_noChit_brA hD4 hn hm hS hG hell hIH a_top b_top hmem haD hb2
              Ks hnd hdisj hK2 hcomp he_del hWtop_2e X he_X h1_hit h2T hbrA hChit
          · push Not at hbrA
            have hcb2_ge2 : 2 ≤ countGe b_top 2 := by
              by_contra hlt; push Not at hlt
              have hb_v : IsValidSeq b_top := (isValidFam_shiftFam hn hm d S 0 _ hmem).2
              have hcb2_pos : 1 ≤ countGe b_top 2 :=
                Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
              have hcb2_1 : countGe b_top 2 = 1 := by omega
              have hF_val := isValidFam_shiftFam hn hm d S 0
              have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
              obtain ⟨_, hW2_eq, _, _⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
              have hW2_s : layerW (shiftFam n m d S 0) 2 = a_top.length := by
                change layerW (shiftFam n m d S 0) 2 = max _ _ at hW2_eq
                rw [hW2_eq, max_eq_right (le_of_lt hbrA), hcb2_1]; omega
              have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
                congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
              set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
              have hΔ_mem : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
                ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
              have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
                hΔ_mem (h := 2) (u := 1) (v := 2) (by omega) (by omega)
                (by rw [ns_countGe_one_eq_length ha_v]; dsimp only [Δ] at h2T ⊢; omega)
                (by dsimp only [Δ]; omega)
              rw [ns_countGe_one_eq_length ha_v, hcb2_1] at hdrop
              change a_top.length + 1 - 1 ≤ Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 2 at hdrop
              omega
            exact hres_d4 hD4 h1_hit hWD_bd (Or.inr (Or.inr ⟨hcb2_ge2, hbrA⟩))
        · push Not at h2T
          exact hres_d4 hD4 h1_hit hWD_bd (Or.inr (Or.inl h2T))

end Erdos561
