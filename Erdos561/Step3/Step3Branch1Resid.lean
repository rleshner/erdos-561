module

public import Erdos561.Step3.Step3Branch1

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### Part 1: Lovász Sub-Threshold Colorability & 10-Line Max-Cut `tauAB` Bound -/

/-- **Sub-Threshold `(α, β)`-Colorability (`hasABColoring_of_deg_le_pred`)**:
If `1 ≤ α + β` and `∀ v, H.degree v ≤ α + β - 1`, then `HasABColoring H α β` unconditionally!
Proof (10 lines): `α = 0` or `β = 0` follows from `hasABColoring_zero_iff`; `Even α ∧ Even β`
follows from `hasABColoring_even_even`; otherwise orient `(α, β)` and apply
`iterated_lovasz_extraction H (α + β) α' β'` — no vertex has degree `α + β`, so no
`LovaszComp` can exist! -/
theorem hasABColoring_of_deg_le_pred {N α β : ℕ} {H : SimpleGraph (Fin N)}
    (hpos : 1 ≤ α + β) (hdeg : ∀ v : Fin N, H.degree v ≤ α + β - 1) :
    HasABColoring H α β := by
  by_cases hα0 : α = 0
  · subst hα0
    apply hasABColoring_symm
    rw [hasABColoring_zero_iff]
    intro v; have := hdeg v; omega
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [hasABColoring_zero_iff]
    intro v; have := hdeg v; omega
  set d := α + β
  have hd2 : 2 ≤ d := by omega
  by_cases hee : Even α ∧ Even β
  · rcases hee.1 with ⟨p, hp⟩; rcases hee.2 with ⟨q, hq⟩
    have hdeg' : ∀ v : Fin N, H.degree v ≤ 2 * p + 2 * q := fun v => by have := hdeg v; omega
    have h := hasABColoring_even_even H p q hdeg'
    have hα_eq : α = 2 * p := by omega
    have hβ_eq : β = 2 * q := by omega
    rw [hα_eq, hβ_eq]; exact h
  -- Not both even; if `d = 2`, then `α = 1, β = 1` and `Δ(H) ≤ 1` -> `(1, 0)`-colorable!
  by_cases hd2_eq : d = 2
  · have hα1 : α = 1 := by omega
    have hβ1 : β = 1 := by omega
    rw [hα1, hβ1]
    have h10 : HasABColoring H 1 0 := (hasABColoring_zero_iff H 1).mpr (fun v => by have := hdeg v; omega)
    rcases h10 with ⟨R, hRle, hRdeg, hBdeg⟩
    exact ⟨R, hRle, hRdeg, fun v => by have := hBdeg v; omega⟩
  have hd3 : 3 ≤ d := by omega
  -- Helper: given oriented `(a, b)` with `a + b = d`, `1 ≤ a`, `1 ≤ b`, `hpar`, prove `HasABColoring H a b`!
  have horient : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → a + b = d →
      ((Odd d → Odd a ∧ Even b) ∧ (Even d → Odd a ∧ Odd b ∧ a ≤ b)) →
      HasABColoring H a b := by
    intro a b ha1 hb1 hab hpar
    by_contra hnot
    obtain ⟨Ks, _, _, hKne, hcomp, _, _⟩ :=
      iterated_lovasz_extraction H d a b hd3 ha1 hb1 hab (fun v => by have := hdeg v; omega) hnot hpar
    cases Ks with
    | nil => exact hKne rfl
    | cons K _ =>
      have hK := hcomp K (List.mem_cons_self ..)
      have hKne' : K.Nonempty := by
        rcases hK.hodd with ⟨w, hw⟩
        exact Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hKne'
      have hdv := hK.hdeg_G v hv
      have hdv' := hdeg v
      omega
  by_cases hd_odd : Odd d
  · by_cases hα_odd : Odd α
    · have hβ_ev : Even β := by
        rcases hd_odd with ⟨r, hr⟩; rcases hα_odd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      exact horient α β (by omega) (by omega) rfl
        ⟨fun _ => ⟨hα_odd, hβ_ev⟩, fun hE => absurd hd_odd (Nat.not_odd_iff_even.mpr hE)⟩
    · have hα_ev : Even α := Nat.not_odd_iff_even.mp hα_odd
      have hβ_odd : Odd β := by
        rcases hd_odd with ⟨r, hr⟩; rcases hα_ev with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      exact hasABColoring_symm (horient β α (by omega) (by omega) (by omega)
        ⟨fun _ => ⟨hβ_odd, hα_ev⟩, fun hE => absurd hd_odd (Nat.not_odd_iff_even.mpr hE)⟩)
  · have hd_ev : Even d := Nat.not_odd_iff_even.mp hd_odd
    have hα_odd : Odd α := by
      by_contra hnot; have hα_ev := Nat.not_odd_iff_even.mp hnot
      have hβ_ev : Even β := by rcases hd_ev with ⟨r, hr⟩; rcases hα_ev with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      exact hee ⟨hα_ev, hβ_ev⟩
    have hβ_odd : Odd β := by
      rcases hd_ev with ⟨r, hr⟩; rcases hα_odd with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
    by_cases hle : α ≤ β
    · exact horient α β (by omega) (by omega) rfl
        ⟨fun hO => absurd hO hd_odd, fun _ => ⟨hα_odd, hβ_odd, hle⟩⟩
    · exact hasABColoring_symm (horient β α (by omega) (by omega) (by omega)
        ⟨fun hO => absurd hO hd_odd, fun _ => ⟨hβ_odd, hα_odd, by omega⟩⟩)

/-- **10-Line Max-Cut Half-Degree Lemma (`exists_max_cut_half`)**:
For any graph `G`, any odd-order `K : Finset (Fin N)`, and any `D` with `∀ v ∈ K, degIn G K v ≤ D`:
there exists `A ⊆ K` with `A.card ≤ (K.card - 1) / 2` such that every `v ∈ K \ A` has
`degIn G (K \ A) v ≤ D / 2`! -/
theorem exists_max_cut_half {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hodd : Odd K.card) (hdegK : ∀ v ∈ K, degIn G K v ≤ D) :
    ∃ A ⊆ K, A.card ≤ (K.card - 1) / 2 ∧ ∀ v ∈ K \ A, degIn G (K \ A) v ≤ D / 2 := by
  let cutVal : Finset (Fin N) → ℕ := fun S =>
    ∑ v ∈ S, ((K \ S).filter (fun w => G.Adj v w)).card
  have hpow_ne : K.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨S, hS_pow, hS_max⟩ := Finset.exists_max_image K.powerset cutVal hpow_ne
  have hS_sub : S ⊆ K := Finset.mem_powerset.mp hS_pow
  -- Helper: `cutVal S = cutVal (K \ S)` (symmetry of cross edges between `S` and `K \ S`).
  have hcut_symm : ∀ (U : Finset (Fin N)), U ⊆ K → cutVal U = cutVal (K \ U) := by
    intro U hU
    dsimp only [cutVal]
    have h1 : ∀ (X Y : Finset (Fin N)),
        ∑ v ∈ X, (Y.filter (fun w => G.Adj v w)).card =
          ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card := by
      intro X Y
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h1 U (K \ U), h1 (K \ U) (K \ (K \ U)), Finset.sdiff_sdiff_eq_self hU]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hmem, hadj⟩
        rcases Finset.mem_product.mp hmem with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2', h1'⟩, hadj.symm⟩)
      (fun p₁ _ p₂ _ h => by rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hmem, hadj⟩
        rcases Finset.mem_product.mp hmem with ⟨h1', h2'⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2', h1'⟩, hadj.symm⟩, rfl⟩)
  -- Helper: moving any `v ∈ K \ U` into `U` changes `cutVal` by `degIn G (K \ U) v - degIn G U v`!
  have hmove_in : ∀ (U : Finset (Fin N)), U ⊆ K → ∀ v ∈ K \ U,
      cutVal (insert v U) + ((U).filter (fun w => G.Adj v w)).card =
        cutVal U + ((K \ U).filter (fun w => G.Adj v w)).card := by
    intro U hU v hv
    have hvK : v ∈ K := (Finset.mem_sdiff.mp hv).1
    have hv_notU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    have hKU_eq : K \ insert v U = (K \ U).erase v := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    dsimp only [cutVal]
    rw [Finset.sum_insert hv_notU, hKU_eq]
    have hfilt_v : ((K \ U).erase v).filter (fun w => G.Adj v w) = (K \ U).filter (fun w => G.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hw⟩, hadj⟩; exact ⟨hw, hadj⟩
      · rintro ⟨hw, hadj⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, hw⟩, hadj⟩
    rw [hfilt_v]
    -- For each `u ∈ U`, removing `v` from `K \ U` drops the filter card by `1` iff `G.Adj u v`!
    have hsum_U : ∑ u ∈ U, (((K \ U).erase v).filter (fun w => G.Adj u w)).card +
        (U.filter (fun w => G.Adj v w)).card =
        ∑ u ∈ U, ((K \ U).filter (fun w => G.Adj u w)).card := by
      have hcard_U : (U.filter (fun w => G.Adj v w)).card = ∑ u ∈ U, (if G.Adj v u then 1 else 0) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hcard_U, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hadj : G.Adj v u
      · simp only [hadj, ↓reduceIte]
        have hmem : v ∈ (K \ U).filter (fun w => G.Adj u w) :=
          Finset.mem_filter.mpr ⟨hv, hadj.symm⟩
        have hfeq : ((K \ U).erase v).filter (fun w => G.Adj u w) =
            ((K \ U).filter (fun w => G.Adj u w)).erase v := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one hmem]
      · simp only [hadj, ↓reduceIte, add_zero]
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hw⟩, h⟩; exact ⟨hw, h⟩
        · rintro ⟨hw, h⟩; refine ⟨⟨?_, hw⟩, h⟩; intro rfl; exact hadj h.symm
    omega
  -- Helper: `degIn G U v + degIn G (K \ U) v = degIn G K v` for `U ⊆ K`!
  have hdeg_split : ∀ (U : Finset (Fin N)), U ⊆ K → ∀ v : Fin N,
      (U.filter (fun w => G.Adj v w)).card + ((K \ U).filter (fun w => G.Adj v w)).card = degIn G K v := by
    intro U hU v
    have hdisj : Disjoint (U.filter (fun w => G.Adj v w)) ((K \ U).filter (fun w => G.Adj v w)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
    have hunion : U.filter (fun w => G.Adj v w) ∪ (K \ U).filter (fun w => G.Adj v w) =
        K.filter (fun w => G.Adj v w) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hx, ha⟩ | ⟨⟨hx, _⟩, ha⟩)
        · exact ⟨hU hx, ha⟩
        · exact ⟨hx, ha⟩
      · rintro ⟨hx, ha⟩
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hxU, ha⟩
        · exact Or.inr ⟨⟨hx, hxU⟩, ha⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rfl
  -- Deduce `degIn G (K \ S) v ≤ D / 2` for `v ∈ K \ S`, and `degIn G S v ≤ D / 2` for `v ∈ S`!
  have hdeg_KS : ∀ v ∈ K \ S, degIn G (K \ S) v ≤ D / 2 := by
    intro v hv
    have hins_sub : insert v S ⊆ K := Finset.insert_subset (Finset.mem_sdiff.mp hv).1 hS_sub
    have hmax := hS_max (insert v S) (Finset.mem_powerset.mpr hins_sub)
    have hmv := hmove_in S hS_sub v hv
    have hsp := hdeg_split S hS_sub v
    have hdv := hdegK v (Finset.mem_sdiff.mp hv).1
    have hEq : degIn G (K \ S) v = ((K \ S).filter (fun w => G.Adj v w)).card := rfl
    omega
  have hdeg_S : ∀ v ∈ S, degIn G S v ≤ D / 2 := by
    intro v hv
    have hKS_sub : K \ S ⊆ K := Finset.sdiff_subset
    have hv' : v ∈ K \ (K \ S) := by rw [Finset.sdiff_sdiff_eq_self hS_sub]; exact hv
    have hins_sub : insert v (K \ S) ⊆ K := Finset.insert_subset (hS_sub hv) hKS_sub
    have hmax := hS_max (insert v (K \ S)) (Finset.mem_powerset.mpr hins_sub)
    rw [hcut_symm S hS_sub] at hmax
    have hmv := hmove_in (K \ S) hKS_sub v hv'
    have hsp := hdeg_split (K \ S) hKS_sub v
    rw [Finset.sdiff_sdiff_eq_self hS_sub] at hmv hsp
    have hdv := hdegK v (hS_sub hv)
    have hEq : degIn G S v = (S.filter (fun w => G.Adj v w)).card := rfl
    omega
  have hcard_sum : S.card + (K \ S).card = K.card := by
    have := Finset.card_sdiff_add_card_eq_card hS_sub; omega
  rcases hodd with ⟨w, hw⟩
  by_cases hSc : S.card ≤ w
  · exact ⟨S, hS_sub, by omega, hdeg_KS⟩
  · refine ⟨K \ S, Finset.sdiff_subset, by omega, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self hS_sub]; exact hdeg_S

/-- **Max-Cut `tauAB` Transfer Bound (`tauAB_le_Ks_max_cut`)**:
For any pairwise-disjoint `Ks` of `LovaszComp G D α β`, any `X_hi : Finset (Fin N)`, and any
`α', β'` with `D / 2 + 1 ≤ α' + β'`:
`tauAB G α' β' ≤ (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum + X_hi.card + tauAB (deleteVertsEdges (delIntEdgesList G Ks) X_hi) α' β'`! -/
theorem tauAB_le_Ks_max_cut {N D α β α' β' : ℕ} {G : SimpleGraph (Fin N)}
    (hD_half : D / 2 + 1 ≤ α' + β')
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (X_hi : Finset (Fin N)) :
    tauAB G α' β' ≤
      (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum + X_hi.card +
        tauAB (deleteVertsEdges (delIntEdgesList G Ks) X_hi) α' β' := by
  set G_rem := delIntEdgesList G Ks
  set H_t := deleteVertsEdges G_rem X_hi
  obtain ⟨U_H, hUH_col, hUH_card⟩ := exists_min_tauAB H_t α' β'
  -- For each `K ∈ Ks`, pick `A_K ⊆ K` (`|A_K| ≤ (K.card - 1) / 2`, `degIn G (K \ A_K) ≤ D / 2`),
  -- and let `B_K := K.filter (fun v => degIn G K v < D)` (`|B_K| ≤ bdryDef G D K`)!
  have hex_AK : ∀ K : {K // K ∈ Ks.toFinset},
      ∃ A ⊆ K.val, A.card ≤ (K.val.card - 1) / 2 ∧
        ∀ v ∈ K.val \ A, degIn G (K.val \ A) v ≤ D / 2 := fun ⟨K, hK⟩ => by
    have hc := hcomp K (List.mem_toFinset.mp hK)
    refine exists_max_cut_half G K hc.hodd (fun v hv => ?_)
    have hsub : K.filter (fun w => G.Adj v w) ⊆ G.neighborFinset v := fun w hw =>
      (mem_neighborFinset G v w).mpr (Finset.mem_filter.mp hw).2
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hc.hdeg_G v hv] at hle
    exact hle
  choose fA hfA_sub hfA_card hfA_deg using hex_AK
  let fB : {K // K ∈ Ks.toFinset} → Finset (Fin N) := fun ⟨K, _⟩ =>
    K.filter (fun v => degIn G K v < D)
  have hfB_card : ∀ K : {K // K ∈ Ks.toFinset}, (fB K).card ≤ bdryDef G D K.val := by
    intro ⟨K, hK⟩
    dsimp only [fB, bdryDef]
    calc (K.filter (fun v => degIn G K v < D)).card
        = ∑ _v ∈ K.filter (fun v => degIn G K v < D), 1 := by simp
      _ ≤ ∑ v ∈ K.filter (fun v => degIn G K v < D), (D - degIn G K v) :=
          Finset.sum_le_sum (fun v hv => by have := (Finset.mem_filter.mp hv).2; omega)
      _ ≤ ∑ v ∈ K, (D - degIn G K v) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  let U_Ks : Finset (Fin N) := Finset.univ.biUnion (fun K : {K // K ∈ Ks.toFinset} => fA K ∪ fB K)
  let U : Finset (Fin N) := U_Ks ∪ X_hi ∪ U_H
  -- Every vertex `v ∈ K \ (fA K ∪ fB K)` has NO edges in `G` outside `K`!
  have hno_ext : ∀ (K : {K // K ∈ Ks.toFinset}) (v : Fin N),
      v ∈ K.val → v ∉ fB K → ∀ w : Fin N, G.Adj v w → w ∈ K.val := by
    intro ⟨K, hK⟩ v hv hvB w hvw
    have hc := hcomp K (List.mem_toFinset.mp hK)
    have hgeD : D ≤ degIn G K v := by
      by_contra hlt; push Not at hlt
      exact hvB (Finset.mem_filter.mpr ⟨hv, hlt⟩)
    have hsub : K.filter (fun x => G.Adj v x) ⊆ G.neighborFinset v := fun x hx =>
      (mem_neighborFinset G v x).mpr (Finset.mem_filter.mp hx).2
    have hdeg_eq : (K.filter (fun x => G.Adj v x)).card = (G.neighborFinset v).card := by
      have h2 : G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      have h3 := hc.hdeg_G v hv
      have h4 := Finset.card_le_card hsub
      change (K.filter (fun x => G.Adj v x)).card ≥ D at hgeD
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hdeg_eq.symm)
    have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    rw [← heq] at hw
    exact (Finset.mem_filter.mp hw).1
  have hnot_adj_in : ∀ (L : List (Finset (Fin N))) (G₀ : SimpleGraph (Fin N)) (K : Finset (Fin N)),
      K ∈ L → ∀ u v, u ∈ K → v ∈ K → ¬ (delIntEdgesList G₀ L).Adj u v := by
    intro L; induction L with
    | nil => intro _ _ h; simp at h
    | cons C rest ih =>
      intro G₀ K hK u v hu hv hadj
      rcases List.mem_cons.mp hK with rfl | hrest
      · have h1 := delIntEdgesList_le (delIntEdges G₀ K) rest hadj
        exact h1.2 ⟨hu, hv, h1.1⟩
      · exact ih (delIntEdges G₀ C) K hrest u v hu hv hadj
  -- Show `HasABColoring (deleteVertsEdges G U) α' β'`!
  have hcol_GU : HasABColoring (deleteVertsEdges G U) α' β' := by
    rcases hUH_col with ⟨R_H, hRH_le, hRH_deg, hBH_deg⟩
    have hex_RK : ∀ K : {K // K ∈ Ks.toFinset},
        HasABColoring (inducedOn (deleteVertsEdges G U) K.val) α' β' := by
      intro K
      apply hasABColoring_of_deg_le_pred (by omega)
      intro v
      by_cases hv : v ∈ K.val \ fA K
      · have hsub : (inducedOn (deleteVertsEdges G U) K.val).neighborFinset v ⊆
            (K.val \ fA K).filter (fun w => G.Adj v w) := by
          intro w hw
          rw [mem_neighborFinset] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.2.1, fun hwA => hw.2.2.2.2 ?_⟩, hw.2.2.1⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_left _ hwA⟩))
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have h1 := hfA_deg K v hv
        change ((K.val \ fA K).filter (fun w => G.Adj v w)).card ≤ D / 2 at h1
        omega
      · have h0 : (inducedOn (deleteVertsEdges G U) K.val).degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw
          have hvA : v ∈ fA K := by
            by_contra hnotA; exact hv (Finset.mem_sdiff.mpr ⟨hw.1, hnotA⟩)
          exact hw.2.2.2.1 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_left _ hvA⟩)))
        omega
    choose fR hfR_le hfR_deg hfB_deg using hex_RK
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => (R_H.Adj u v ∧ u ∉ U ∧ v ∉ U) ∨ ∃ K : {K // K ∈ Ks.toFinset}, (fR K).Adj u v
        symm := ⟨fun u v h => by
          rcases h with ⟨h1, hu, hv⟩ | ⟨K, h2⟩
          · exact Or.inl ⟨h1.symm, hv, hu⟩
          · exact Or.inr ⟨K, h2.symm⟩⟩
        loopless := ⟨fun u h => by
          rcases h with ⟨h1, _, _⟩ | ⟨K, h2⟩
          · exact R_H.loopless.irrefl u h1
          · exact (fR K).loopless.irrefl u h2⟩ }
    have hdisj_sides : ∀ (K : {K // K ∈ Ks.toFinset}) (v : Fin N),
        v ∈ K.val → v ∉ U → ∀ w : Fin N, ¬ (deleteVertsEdges H_t U_H).Adj v w := by
      intro K v hvK hvU w hvw
      have hvB : v ∉ fB K := fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_right _ h⟩)))
      have hGadj : G.Adj v w := delIntEdgesList_le G Ks hvw.1.1
      have hwK : w ∈ K.val := hno_ext K v hvK hvB w hGadj
      exact hnot_adj_in Ks G K.val (List.mem_toFinset.mp K.2) v w hvK hwK hvw.1.1
    have hRle : R ≤ deleteVertsEdges G U := by
      intro u v h
      rcases h with ⟨h1, hu, hv⟩ | ⟨K, h2⟩
      · exact ⟨delIntEdgesList_le G Ks (hRH_le h1).1.1, hu, hv⟩
      · exact (hfR_le K h2).2.2
    have hK_uniq : ∀ (K₁ K₂ : {K // K ∈ Ks.toFinset}) (v : Fin N),
        v ∈ K₁.val → v ∈ K₂.val → K₁ = K₂ := by
      intro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ v hv1 hv2
      apply Subtype.ext
      by_contra hne
      have hd : Disjoint K₁ K₂ := by
        have h1 := List.mem_toFinset.mp hK₁
        have h2 := List.mem_toFinset.mp hK₂
        have hall : ∀ (L : List (Finset (Fin N))), L.Pairwise Disjoint →
            ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
          intro L; induction L with
          | nil => intro _ _ h; simp at h
          | cons C rest ih =>
            intro hp A hA B hB hne'
            rcases List.pairwise_cons.mp hp with ⟨hC, hrest⟩
            rcases List.mem_cons.mp hA with rfl | hAr <;> rcases List.mem_cons.mp hB with rfl | hBr
            · exact absurd rfl hne'
            · exact hC B hBr
            · exact (hC A hAr).symm
            · exact ih hrest A hAr B hBr hne'
        exact hall Ks hdisj K₁ h1 K₂ h2 hne
      exact Finset.disjoint_left.mp hd hv1 hv2
    refine ⟨R, hRle, ?_, ?_⟩
    · intro _ v
      by_cases hvK : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.val ∧ v ∉ U
      · rcases hvK with ⟨K, hvK, hvU⟩
        have hsub : R.neighborFinset v ⊆ (fR K).neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, _, _⟩ | ⟨K', h2⟩
          · exact absurd (hRH_le h1) (hdisj_sides K v hvK hvU w)
          · have hEq : K' = K := hK_uniq K' K v (hfR_le K' h2).1 hvK
            subst hEq; exact h2
        calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
          _ ≤ ((fR K).neighborFinset v).card := Finset.card_le_card hsub
          _ = (fR K).degree v := (fR K).card_neighborFinset_eq_degree v
          _ ≤ α' := hfR_deg K v
      · push Not at hvK
        have hsub : R.neighborFinset v ⊆ R_H.neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, _, _⟩ | ⟨K', h2⟩
          · exact h1
          · exact absurd (hvK K' (hfR_le K' h2).1) (hfR_le K' h2).2.2.2.1
        calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
          _ ≤ (R_H.neighborFinset v).card := Finset.card_le_card hsub
          _ = R_H.degree v := R_H.card_neighborFinset_eq_degree v
          _ ≤ α' := hRH_deg v
    · intro _ v
      by_cases hvK : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.val ∧ v ∉ U
      · rcases hvK with ⟨K, hvK, hvU⟩
        have hvB : v ∉ fB K := fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, Finset.mem_union_right _ h⟩)))
        have hsub : (deleteVertsEdges G U \ R).neighborFinset v ⊆
            (inducedOn (deleteVertsEdges G U) K.val \ fR K).neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          have hwK : w ∈ K.val := hno_ext K v hvK hvB w hw.1.1
          refine ⟨⟨hvK, hwK, hw.1⟩, fun h => hw.2 (Or.inr ⟨K, h⟩)⟩
        calc (deleteVertsEdges G U \ R).degree v
            = ((deleteVertsEdges G U \ R).neighborFinset v).card :=
                ((deleteVertsEdges G U \ R).card_neighborFinset_eq_degree v).symm
          _ ≤ ((inducedOn (deleteVertsEdges G U) K.val \ fR K).neighborFinset v).card :=
                Finset.card_le_card hsub
          _ = (inducedOn (deleteVertsEdges G U) K.val \ fR K).degree v :=
                (inducedOn (deleteVertsEdges G U) K.val \ fR K).card_neighborFinset_eq_degree v
          _ ≤ β' := hfB_deg K v
      · push Not at hvK
        have hsub : (deleteVertsEdges G U \ R).neighborFinset v ⊆
            (deleteVertsEdges H_t U_H \ R_H).neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          have hvU : v ∉ U := hw.1.2.1
          have hwU : w ∉ U := hw.1.2.2
          have hv_notK : ∀ K ∈ Ks, v ∉ K := fun K hK hvIn =>
            hvU (hvK ⟨K, List.mem_toFinset.mpr hK⟩ hvIn)
          have hrem_adj : G_rem.Adj v w := by
            by_contra hnot
            obtain ⟨_, K, hK, hvIn, _⟩ := adj_sdiff_delIntEdgesList ⟨hw.1.1, hnot⟩
            exact hv_notK K hK hvIn
          have hHt_adj : (deleteVertsEdges H_t U_H).Adj v w :=
            ⟨⟨hrem_adj,
              fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
              fun h => hwU (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩,
             fun h => hvU (Finset.mem_union_right _ h),
             fun h => hwU (Finset.mem_union_right _ h)⟩
          exact ⟨hHt_adj, fun h => hw.2 (Or.inl ⟨h, hvU, hwU⟩)⟩
        calc (deleteVertsEdges G U \ R).degree v
            = ((deleteVertsEdges G U \ R).neighborFinset v).card :=
                ((deleteVertsEdges G U \ R).card_neighborFinset_eq_degree v).symm
          _ ≤ ((deleteVertsEdges H_t U_H \ R_H).neighborFinset v).card :=
                Finset.card_le_card hsub
          _ = (deleteVertsEdges H_t U_H \ R_H).degree v :=
                (deleteVertsEdges H_t U_H \ R_H).card_neighborFinset_eq_degree v
          _ ≤ β' := hBH_deg v
  -- Bound `U.card`!
  have hUKs_card : U_Ks.card ≤ (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum := by
    calc U_Ks.card
        ≤ ∑ K : {K // K ∈ Ks.toFinset}, (fA K ∪ fB K).card := Finset.card_biUnion_le
      _ ≤ ∑ K : {K // K ∈ Ks.toFinset}, ((fA K).card + (fB K).card) :=
          Finset.sum_le_sum (fun K _ => Finset.card_union_le _ _)
      _ ≤ ∑ K : {K // K ∈ Ks.toFinset}, ((K.val.card - 1) / 2 + bdryDef G D K.val) :=
          Finset.sum_le_sum (fun K _ => Nat.add_le_add (hfA_card K) (hfB_card K))
      _ = ∑ K ∈ Ks.toFinset, ((K.card - 1) / 2 + bdryDef G D K) :=
          Finset.sum_coe_sort Ks.toFinset (fun K => (K.card - 1) / 2 + bdryDef G D K)
      _ = (Ks.map (fun K => (K.card - 1) / 2 + bdryDef G D K)).sum :=
          List.sum_toFinset _ hnd
  have hU_le : U.card ≤ U_Ks.card + X_hi.card + U_H.card := by
    calc U.card ≤ (U_Ks ∪ X_hi).card + U_H.card := Finset.card_union_le _ _
      _ ≤ U_Ks.card + X_hi.card + U_H.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have htau := tauAB_le_of_coloring hcol_GU
  rw [hUH_card] at hU_le
  omega

/-! ### Part 2: 2-Level Lovász + `t_deg`-Shift Closure (`Ks ++ Ls`, `X_hi ∪ X_lo`) -/

/-- **Universal Layer Achiever (`exists_layer_achiever`)**:
For ANY valid family `F`, ANY `G` with `ArrowsFam G F`, and ANY `h ≥ 2`:
there exist `α', β'` with `α' + β' = h - 1` and `layerW F h ≤ tauAB G α' β'`! -/
lemma exists_layer_achiever {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (h : ℕ) (hh2 : 2 ≤ h) :
    ∃ α' β' : ℕ, α' + β' = h - 1 ∧ layerW F h ≤ tauAB G α' β' := by
  by_cases hne : F.Nonempty
  · rw [layerW_eq_sup_singleton hF h (by omega)]
    obtain ⟨p, hpF, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q => layerW {q} h)
    rw [hpmax]
    by_cases h0 : layerW {p} h = 0
    · exact ⟨h - 1, 0, by omega, by omega⟩
    · have hp1 := (hF p hpF).1
      have hp2 := (hF p hpF).2
      obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
        layerW_singleton_achieved hp1 hp2 (h := h) (by omega) (Nat.pos_of_ne_zero h0)
      have htau := tauAB_ge_of_arrows (hG p hpF) hu1 hv1 hAu hBv
      exact ⟨u - 1, v - 1, by omega, by rw [hWeq]; exact htau⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨h - 1, 0, by omega, ?_⟩
    simp [layerW, lenFam]

/-- Helper: `deleteVertsEdges` commutes with `delIntEdgesList`. -/
lemma delIntEdgesList_deleteVertsEdges {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (Ls : List (Finset (Fin N))) :
    delIntEdgesList (deleteVertsEdges G X) Ls = deleteVertsEdges (delIntEdgesList G Ls) X := by
  induction Ls generalizing G with
  | nil => rfl
  | cons L rest ih =>
    simp only [delIntEdgesList]
    have h1 : delIntEdges (deleteVertsEdges G X) L = deleteVertsEdges (delIntEdges G L) X := by
      ext u v
      simp only [delIntEdges, deleteVertsEdges, sdiff_adj, inducedOn]
      tauto
    rw [h1, ih (delIntEdges G L)]

/-- Helper: `deleteVertsEdges (deleteVertsEdges G X₁) X₂ = deleteVertsEdges G (X₁ ∪ X₂)`. -/
lemma deleteVertsEdges_union {N : ℕ} (G : SimpleGraph (Fin N)) (X₁ X₂ : Finset (Fin N)) :
    deleteVertsEdges (deleteVertsEdges G X₁) X₂ = deleteVertsEdges G (X₁ ∪ X₂) := by
  ext u v
  simp only [deleteVertsEdges, Finset.mem_union, not_or]
  tauto

/-- **2-Level Lovász + `t_deg`-Shift IH Bound (`shift_two_level_ih_bound`)**:
Given:
- Level-1 Lovász components `Ks` at degree `D` (`hcomp`),
- High-degree vertices `X_hi` extracted from `G_rem := delIntEdgesList G Ks` at degree `t + 1`,
- Level-2 Lovász components `Ls` at degree `t` in `H_t := deleteVertsEdges G_rem X_hi`
  with `(D - 1) / 3 < t` (making every `L ∈ Ls` automatically disjoint from every `K ∈ Ks`!),
- Low-degree vertices `X_lo` extracted from `H_t' := delIntEdgesList H_t Ls` at degree `t`
  (automatically disjoint from `X_hi`!),
and any `δ : ℕ` with `hshift_d(Ks ++ Ls, X_hi ∪ X_lo, δ)`:
`D * w_K + e_K + (t + 1) * X_hi.card + t * w_L + e_L + t * X_lo.card + (targetLFam F - ∑_{h=1}^{D+1} min(W_h, Δ_2)) ≤ e(G)`! -/
theorem shift_two_level_ih_bound {N D α β t α' β' : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (ht_lo : (D - 1) / 3 < t) (_ht_le : t ≤ D)
    (Ks : List (Finset (Fin N))) (hndK : Ks.Nodup) (hdisjK : Ks.Pairwise Disjoint)
    (hcompK : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_delK : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (X_hi : Finset (Fin N))
    (he_Xhi : (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ls : List (Finset (Fin N))) (hndL : Ls.Nodup) (hdisjL : Ls.Pairwise Disjoint)
    (hcompL : ∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L)
    (he_delL : (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
      t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
      (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (X_lo : Finset (Fin N))
    (hXlo_deg : ∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v)
    (he_Xlo : t * X_lo.card +
      (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (δ : ℕ)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ)
    (hshift_d : (∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
      (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
          ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
        ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1)) :
    let F := dkFam n m d k
    let H_t := deleteVertsEdges (delIntEdgesList G Ks) X_hi
    let w_K := (Ks.map (fun K => (K.card - 1) / 2)).sum
    let e_K := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let w_L := (Ls.map (fun L => (L.card - 1) / 2)).sum
    let e_L := (Ls.map (fun L => (t - bdryDef H_t t L) / 2)).sum
    let Δ₂ := w_K + w_L + X_hi.card + X_lo.card + δ
    D * w_K + e_K + (t + 1) * X_hi.card + t * w_L + e_L + t * X_lo.card +
      (targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂) ≤ G.edgeSet.ncard := by
  intro F H_t w_K e_K w_L e_L Δ₂
  -- 1. Every `K ∈ Ks` is disjoint from every `L ∈ Ls` (by degree gap `b_K ≤ (D - 1) / 3 < t`)!
  have hKL_disj : ∀ K ∈ Ks, ∀ L ∈ Ls, Disjoint K L := by
    intro K hK L hL
    rw [Finset.disjoint_left]; intro v hvK hvL
    have hb_lt := (branch1_lovaszComp_bounds hD hα (hcompK K hK)).1
    have hd1 : H_t.degree v ≤ (delIntEdgesList G Ks).degree v := by
      have hsub : H_t.neighborFinset v ⊆ (delIntEdgesList G Ks).neighborFinset v := fun w hw =>
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw).1
      calc H_t.degree v = (H_t.neighborFinset v).card := (H_t.card_neighborFinset_eq_degree v).symm
        _ ≤ ((delIntEdgesList G Ks).neighborFinset v).card := Finset.card_le_card hsub
        _ = (delIntEdgesList G Ks).degree v := (delIntEdgesList G Ks).card_neighborFinset_eq_degree v
    have hd2 := hGrem_deg K hK v hvK
    have hd3 := (hcompL L hL).hdeg_G v hvL
    dsimp only [H_t] at hd1
    have hb_div : bdryDef G D K ≤ (D - 1) / 3 := by omega
    omega
  have hdisjKL : (Ks ++ Ls).Pairwise Disjoint := by
    rw [List.pairwise_append]
    exact ⟨hdisjK, hdisjL, hKL_disj⟩
  have hndKL : (Ks ++ Ls).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndK, hndL, fun K hK L hL hEq => ?_⟩
    subst hEq
    have hd := hKL_disj K hK K hL
    have hne : K.Nonempty := by
      rcases (hcompK K hK).hodd with ⟨w, hw⟩; exact Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hd hv hv
  -- 2. `Disjoint X_hi X_lo` (since `v ∈ X_lo` has degree `≥ t ≥ 1` in `delIntEdgesList H_t Ls`, hence `v ∉ X_hi`)!
  have hX_disj : Disjoint X_hi X_lo := by
    rw [Finset.disjoint_left]; intro v hvhi hvlo
    have ht1 : 1 ≤ t := by omega
    have hdeg_pos : 1 ≤ (delIntEdgesList H_t Ls).degree v := le_trans ht1 (hXlo_deg v hvlo)
    have h0 : (delIntEdgesList H_t Ls).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw
      exact (delIntEdgesList_le H_t Ls hw).2.1 hvhi
    omega
  have hX_card : (X_hi ∪ X_lo).card = X_hi.card + X_lo.card := Finset.card_union_of_disjoint hX_disj
  -- 3. Graph identity: `deleteVertsEdges (delIntEdgesList H_t Ls) X_lo = deleteVertsEdges (delIntEdgesList G (Ks ++ Ls)) (X_hi ∪ X_lo)`!
  have hgraph_eq : deleteVertsEdges (delIntEdgesList H_t Ls) X_lo =
      deleteVertsEdges (delIntEdgesList G (Ks ++ Ls)) (X_hi ∪ X_lo) := by
    dsimp only [H_t]
    rw [delIntEdgesList_deleteVertsEdges, deleteVertsEdges_union, delIntEdgesList_append]
  -- 4. Sum of half-cardinalities equals `w_K + w_L`!
  have hoddKL : ∀ C ∈ Ks ++ Ls, Odd C.card := fun C hC => by
    rcases List.mem_append.mp hC with hK | hL
    · exact (hcompK C hK).hodd
    · exact (hcompL C hL).hodd
  have hw_eq : ((Ks ++ Ls).map (fun C => C.card / 2)).sum = w_K + w_L := by
    rw [List.map_append, List.sum_append]
    have h1 := lovasz_sum_half_eq Ks hcompK
    have h2 := lovasz_sum_half_eq Ls hcompL
    dsimp only [w_K, w_L]; omega
  -- 5. Apply `shift_dkFam_plus_delta` to `(Ks ++ Ls, X_hi ∪ X_lo, δ)`!
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList H_t Ls) X_lo) (dkFam n m (d + Δ₂) k) := by
    rw [hgraph_eq]
    have h := shift_dkFam_plus_delta hn hm hG (Ks ++ Ls) hndKL hdisjKL hoddKL (X_hi ∪ X_lo) δ hshift_d
    have hΔ_eq : ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ = Δ₂ := by
      rw [hw_eq, hX_card]; dsimp only [Δ₂]; omega
    rw [hΔ_eq] at h; exact h
  -- 6. Apply `IH_dk` to `dkFam n m (d + Δ₂) k`!
  have hL_shift := targetLFam_dkFam_shift hn hm d k Δ₂
  rw [hell] at hL_shift
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    dsimp only [F] at this; omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_dkFam hn hm d k
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hlen : 1 ≤ lenFam F := by
      have : p.1.length + p.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by dsimp only [F]; omega⟩⟩
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂ := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ₂) (fun _ _ => Nat.zero_le _) hmem
    dsimp only [Δ₂, w_K, w_L] at hle ⊢; omega
  have hL_pos : 1 ≤ targetLFam F := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans hW1_pos (Finset.single_le_sum (f := fun h => layerW F h) (fun _ _ => Nat.zero_le _) hmem)
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ₂)) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂) = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_dkFam hn hm d k) hell]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [F]; omega)
  have hL_sub : targetLFam (dkFam n m (d + Δ₂) k) = targetLFam F - ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂ := by
    dsimp only [F, Δ₂] at hL_shift hsum_add ⊢; omega
  have hlt : targetLFam (dkFam n m (d + Δ₂) k) < targetLFam F := by
    dsimp only [F, Δ₂] at hL_sub hmin1_pos hL_pos ⊢; omega
  have hH_lb : targetLFam (dkFam n m (d + Δ₂) k) ≤
      (deleteVertsEdges (delIntEdgesList H_t Ls) X_lo).edgeSet.ncard :=
    hIH hn hm hArrH hlt
  have he_chain : D * w_K + e_K + (t + 1) * X_hi.card + t * w_L + e_L + t * X_lo.card +
      (deleteVertsEdges (delIntEdgesList H_t Ls) X_lo).edgeSet.ncard ≤ G.edgeSet.ncard := by
    dsimp only [H_t, w_K, e_K, w_L, e_L] at he_delK he_Xhi he_delL he_Xlo ⊢
    omega
  dsimp only [F, H_t, w_K, e_K, w_L, e_L, Δ₂] at hL_sub hH_lb he_chain ⊢
  omega

/-- **Closed-Form 2-Level Shift Corollary (`dkFam_step3_branch1_two_level_close`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` whenever `hshift_d(Ks ++ Ls, X_hi ∪ X_lo, δ)` holds AND
for some `s_t ≥ 0` (e.g. `s_t = 0` for direct margin, or `s_t = w_L - γ_L` for USD margin):
- `min (layerW F t) Δ₂ + s_t ≤ Δ₂` (automatic for `s_t = 0`, and for `s_t = w_L - γ_L` when `W_t ≤ Δ₂ - (w_L - γ_L)`), and
- `t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW F h ≤ (D - t) * w_K + e_K + X_hi.card + e_L + s_t`! -/
theorem dkFam_step3_branch1_two_level_close {N D α β t α' β' : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (ht_lo : (D - 1) / 3 < t) (ht_le : t ≤ D)
    (Ks : List (Finset (Fin N))) (hndK : Ks.Nodup) (hdisjK : Ks.Pairwise Disjoint)
    (hcompK : ∀ K ∈ Ks, LovaszComp G D α β K)
    (he_delK : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    (X_hi : Finset (Fin N))
    (he_Xhi : (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (Ls : List (Finset (Fin N))) (hndL : Ls.Nodup) (hdisjL : Ls.Pairwise Disjoint)
    (hcompL : ∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L)
    (he_delL : (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
      t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
      (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (X_lo : Finset (Fin N))
    (hXlo_deg : ∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v)
    (he_Xlo : t * X_lo.card +
      (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
      (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard)
    (δ s_t : ℕ)
    (hpos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ)
    (hshift_d : (∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
      (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
          ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
        ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1))
    (hslack_t : min (layerW (dkFam n m d k) t)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ) + s_t ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ)
    (hmargin : t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW (dkFam n m d k) h ≤
      (D - t) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + X_hi.card +
        (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum + s_t) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  have hsh := shift_two_level_ih_bound hD hα hn hm hG hell hIH ht_lo ht_le
    Ks hndK hdisjK hcompK he_delK hGrem_deg X_hi he_Xhi Ls hndL hdisjL hcompL he_delL X_lo hXlo_deg he_Xlo
    δ hpos hshift_d
  dsimp only at hsh
  set F := dkFam n m d k
  set w_K := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set w_L := (Ls.map (fun L => (L.card - 1) / 2)).sum
  set Δ₂ := w_K + w_L + X_hi.card + X_lo.card + δ
  have ht1 : 1 ≤ t := by omega
  have hsplit1 : Finset.Icc 1 (D + 1) = Finset.Icc 1 t ∪ Finset.Icc (t + 1) (D + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) (D + 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplit2 : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_t : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
  have hsum_lo : ∑ h ∈ Finset.Icc 1 t, min (layerW F h) Δ₂ + s_t ≤ t * Δ₂ := by
    rw [hsplit2, Finset.sum_insert hnot_t]
    have hpre : ∑ h ∈ Finset.Icc 1 (t - 1), min (layerW F h) Δ₂ ≤ (t - 1) * Δ₂ := by
      calc ∑ h ∈ Finset.Icc 1 (t - 1), min (layerW F h) Δ₂
          ≤ ∑ _h ∈ Finset.Icc 1 (t - 1), Δ₂ := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = (t - 1) * Δ₂ := by simp [Nat.card_Icc]
    have htmul : (t - 1) * Δ₂ + Δ₂ = t * Δ₂ := by
      have : (t - 1) + 1 = t := by omega
      conv_rhs => rw [← this, Nat.add_mul, one_mul]
    dsimp only [F, Δ₂, w_K, w_L] at hslack_t hpre htmul ⊢
    omega
  have hsum_hi : ∑ h ∈ Finset.Icc (t + 1) (D + 1), min (layerW F h) Δ₂ ≤
      ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW F h :=
    Finset.sum_le_sum (fun _ _ => min_le_left _ _)
  have hsum_tot : ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ₂ + s_t ≤
      t * Δ₂ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW F h := by
    rw [hsplit1, Finset.sum_union hdisj1]; omega
  have hmul_Δ : t * Δ₂ = t * w_K + t * w_L + t * X_hi.card + t * X_lo.card + t * δ := by
    dsimp only [Δ₂]; ring
  have hmul_D : (D - t) * w_K + t * w_K = D * w_K := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht_le]
  have hmul_X : (t + 1) * X_hi.card = t * X_hi.card + X_hi.card := by ring
  dsimp only [F, w_K, w_L, Δ₂] at hsh hsum_tot hmul_Δ hmul_D hmul_X hmargin ⊢
  omega

/-! ### Part 3: The 10-Line Universal `τ`-Layer Theorem (`D ≤ 7`, ALL `G`) -/

/-- Maximum `(α, β)`-hitting number across all partitions `α + β = k`. -/
noncomputable def layerT {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  (Finset.Icc 0 k).sup (fun α => tauAB G α (k - α))

/-- **Universal Hitting Lower Bound**: `layerW F (k + 1) ≤ layerT G k` for ALL `k ≥ 1`! -/
lemma layerW_succ_le_layerT {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (k : ℕ) (hk : 1 ≤ k) :
    layerW F (k + 1) ≤ layerT G k := by
  obtain ⟨α', β', hsum, hle⟩ := exists_layer_achiever hF hG (k + 1) (by omega)
  have hβ' : β' = k - α' := by omega
  subst hβ'
  have hmem : α' ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  exact le_trans hle (Finset.le_sup (f := fun α => tauAB G α (k - α)) hmem)

lemma layerT_eq_zero_of_deg_le {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v : Fin N, G.degree v ≤ k - 1) :
    layerT G k = 0 := by
  unfold layerT
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le (fun α hα => ?_)
  have hαk : α ≤ k := (Finset.mem_Icc.mp hα).2
  have hcol : HasABColoring (deleteVertsEdges G ∅) α (k - α) := by
    apply hasABColoring_of_deg_le_pred (by omega)
    intro v
    have h1 := deleteVertsEdges_degree_le G ∅ v
    have h2 := hdeg v
    omega
  have hle := tauAB_le_of_coloring hcol
  simp at hle; omega

lemma tauAB_deleteVertex_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (α β : ℕ) :
    tauAB G α β ≤ tauAB (deleteVertexEdges G v) α β + 1 := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB (deleteVertexEdges G v) α β
  have hEq : deleteVertsEdges G (insert v U) = deleteVertsEdges (deleteVertexEdges G v) U := by
    ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto
  have hle : tauAB G α β ≤ (insert v U).card := by
    apply tauAB_le_of_coloring; rw [hEq]; exact hUcol
  have hcard : (insert v U).card ≤ U.card + 1 := Finset.card_insert_le v U
  rw [hUcard] at hcard; exact le_trans hle hcard

lemma layerT_deleteVertex_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (k : ℕ) :
    layerT G k ≤ layerT (deleteVertexEdges G v) k + 1 := by
  unfold layerT
  refine Finset.sup_le (fun α hα => ?_)
  have h1 := tauAB_deleteVertex_le G v α (k - α)
  have h2 : tauAB (deleteVertexEdges G v) α (k - α) ≤
      (Finset.Icc 0 k).sup (fun a => tauAB (deleteVertexEdges G v) a (k - a)) :=
    Finset.le_sup (f := fun a => tauAB (deleteVertexEdges G v) a (k - a)) hα
  omega

/-- **2-Line Unmatched Degree-`d` Theorem (`exists_unmatched_maxDeg_of_not_hasABColoring`)**:
If `Δ(G) ≤ d = α + β` (`2 ≤ d`), `¬ HasABColoring G α β`, and `Odd d ∨ α = 1 ∨ β = 1 ∨ α = β`:
then there exists `v₀ : Fin N` with `G.degree v₀ = d` and
`matchingNum (deleteVertexEdges G v₀) = matchingNum G`! -/
theorem exists_unmatched_maxDeg_of_not_hasABColoring {N d α β : ℕ} {G : SimpleGraph (Fin N)}
    (hd2 : 2 ≤ d) (hsum : α + β = d)
    (hdeg : ∀ v : Fin N, G.degree v ≤ d)
    (hnot : ¬ HasABColoring G α β)
    (hcond : Odd d ∨ α = 1 ∨ β = 1 ∨ α = β) :
    ∃ v₀ : Fin N, G.degree v₀ = d ∧ matchingNum (deleteVertexEdges G v₀) = matchingNum G := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  -- If `M` misses some vertex `v₀` of degree `d`, then `M ≤ deleteVertexEdges G v₀`!
  by_cases hex : ∃ v₀ : Fin N, G.degree v₀ = d ∧ M.degree v₀ = 0
  · obtain ⟨v₀, hv₀_deg, hv₀_M⟩ := hex
    refine ⟨v₀, hv₀_deg, ?_⟩
    have hM_sub : M ≤ deleteVertexEdges G v₀ := by
      intro u w huw
      refine ⟨hMle huw, ?_, ?_⟩
      · intro rfl
        have hpos : 0 < M.degree u := by
          rw [← M.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset M u w).mpr huw⟩
        omega
      · intro rfl
        have hpos : 0 < M.degree w := by
          rw [← M.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset M w u).mpr huw.symm⟩
        omega
    have hge : matchingNum G ≤ matchingNum (deleteVertexEdges G v₀) := by
      rw [← hMcard]
      exact le_matchingNum_of_hasMatchingOfSize ⟨M, hM_sub, fun v => by convert hMdeg v, rfl⟩
    have hle : matchingNum (deleteVertexEdges G v₀) ≤ matchingNum G :=
      matchingNum_mono (fun _ _ h => h.1)
    omega
  -- Otherwise `M` saturates EVERY vertex of degree `d`, so `∀ v, (G \ M).degree v ≤ d - 1`!
  exfalso
  push Not at hex
  have hGM_deg : ∀ v : Fin N, (G \ M).degree v ≤ d - 1 := by
    intro v
    have hdv := hdeg v
    by_cases hEq : G.degree v = d
    · have hMpos : 1 ≤ M.degree v := by have := hex v hEq; omega
      have hsub : M.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
        (mem_neighborFinset G v w).mpr (hMle ((mem_neighborFinset M v w).mp hw))
      have hsdiff : (G \ M).neighborFinset v = G.neighborFinset v \ M.neighborFinset v := by
        ext w; simp only [mem_neighborFinset, sdiff_adj, Finset.mem_sdiff]
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      rw [← hsdiff, (G \ M).card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
          M.card_neighborFinset_eq_degree] at hcard
      omega
    · have hsub : (G \ M).neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
        (mem_neighborFinset G v w).mpr ((mem_neighborFinset (G \ M) v w).mp hw).1
      have hle := Finset.card_le_card hsub
      rw [(G \ M).card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
      omega
  -- Helper: if `HasABColoring (G \ M) a b`, then `HasABColoring G (a + 1) b` (add `M` to Red)!
  have hadd_M : ∀ a b : ℕ, HasABColoring (G \ M) a b → HasABColoring G (a + 1) b := by
    intro a b ⟨R', hR'le, hR'deg, hB'deg⟩
    let R : SimpleGraph (Fin N) := R' ⊔ M
    have hRle : R ≤ G := sup_le (le_trans hR'le sdiff_le) hMle
    refine ⟨R, hRle, fun v => ?_, fun v => ?_⟩
    · have hsub : R.neighborFinset v ⊆ R'.neighborFinset v ∪ M.neighborFinset v := by
        intro w hw; rw [mem_neighborFinset] at hw
        rcases hw with h1 | h2
        · exact Finset.mem_union_left _ ((mem_neighborFinset R' v w).mpr h1)
        · exact Finset.mem_union_right _ ((mem_neighborFinset M v w).mpr h2)
      calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
        _ ≤ (R'.neighborFinset v ∪ M.neighborFinset v).card := Finset.card_le_card hsub
        _ ≤ (R'.neighborFinset v).card + (M.neighborFinset v).card := Finset.card_union_le _ _
        _ = R'.degree v + M.degree v := by
            rw [R'.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree]
        _ ≤ a + 1 := Nat.add_le_add (hR'deg v) (hMdeg v)
    · have hsub : (G \ R).neighborFinset v ⊆ ((G \ M) \ R').neighborFinset v := by
        intro w hw; rw [mem_neighborFinset] at hw ⊢
        exact ⟨⟨hw.1, fun hM => hw.2 (Or.inr hM)⟩, fun hR' => hw.2 (Or.inl hR')⟩
      calc (G \ R).degree v = ((G \ R).neighborFinset v).card := ((G \ R).card_neighborFinset_eq_degree v).symm
        _ ≤ (((G \ M) \ R').neighborFinset v).card := Finset.card_le_card hsub
        _ = ((G \ M) \ R').degree v := ((G \ M) \ R').card_neighborFinset_eq_degree v
        _ ≤ b := hB'deg v
  -- Eliminate each case of `hcond`!
  rcases hcond with hd_odd | rfl | rfl | hEq
  · -- `Odd d`: one of `α, β` is odd (hence ≥ 1) and the other is even!
    by_cases hα_odd : Odd α
    · have hα1 : 1 ≤ α := by rcases hα_odd with ⟨s, hs⟩; omega
      have hβ_ev : Even β := by
        rcases hd_odd with ⟨r, hr⟩; rcases hα_odd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      rcases hα_odd with ⟨p, hp⟩; rcases hβ_ev with ⟨q, hq⟩
      have hcol := hasABColoring_even_even (G \ M) p q (fun v => by have := hGM_deg v; omega)
      have hcol' := hadd_M (2 * p) (2 * q) hcol
      have h1 : 2 * p + 1 = α := by omega
      have h2 : 2 * q = β := by omega
      rw [h1, h2] at hcol'; exact hnot hcol'
    · have hα_ev : Even α := Nat.not_odd_iff_even.mp hα_odd
      have hβ_odd : Odd β := by
        rcases hd_odd with ⟨r, hr⟩; rcases hα_ev with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      rcases hα_ev with ⟨p, hp⟩; rcases hβ_odd with ⟨q, hq⟩
      have hcol := hasABColoring_even_even (G \ M) q p (fun v => by have := hGM_deg v; omega)
      have hcol' := hasABColoring_symm (hadd_M (2 * q) (2 * p) hcol)
      have h1 : 2 * p = α := by omega
      have h2 : 2 * q + 1 = β := by omega
      rw [h1, h2] at hcol'; exact hnot hcol'
  · -- `α = 1`, `β = d - 1`: `(M, G \ M)` is a `(1, d - 1)`-coloring of `G`!
    refine hnot ⟨M, hMle, fun v => by convert hMdeg v, fun v => ?_⟩
    have h : (G \ M).degree v ≤ d - 1 := by convert hGM_deg v
    omega
  · -- `β = 1`, `α = d - 1`: `(G \ M, M)` is a `(d - 1, 1)`-coloring of `G`!
    apply hnot; apply hasABColoring_symm
    refine ⟨M, hMle, fun v => by convert hMdeg v, fun v => ?_⟩
    have h : (G \ M).degree v ≤ d - 1 := by convert hGM_deg v
    omega
  · -- `α = β` (`d = 2 * α` even, `Odd α`):
    subst hEq
    by_cases hα_ev : Even α
    · rcases hα_ev with ⟨p, hp⟩
      have hcol := hasABColoring_even_even G p p (fun v => by have := hdeg v; omega)
      have h1 : 2 * p = α := by omega
      rw [h1] at hcol; exact hnot hcol
    · have hα_odd : Odd α := Nat.not_even_iff_odd.mp hα_ev
      by_cases hα1 : α = 1
      · subst hα1
        refine hnot ⟨M, hMle, fun v => by convert hMdeg v, fun v => ?_⟩
        have h : (G \ M).degree v ≤ d - 1 := by convert hGM_deg v
        omega
      · have hα3 : 3 ≤ α := by rcases hα_odd with ⟨s, hs⟩; omega
        have hd_ev : Even d := ⟨α, by omega⟩
        obtain ⟨Ks, _, _, hKne, hcomp, _, hrest⟩ :=
          iterated_lovasz_extraction G d α α (by omega) (by omega) (by omega) hsum hdeg hnot
            ⟨fun hO => absurd hO (Nat.not_odd_iff_even.mpr hd_ev), fun _ => ⟨hα_odd, hα_odd, le_rfl⟩⟩
        dsimp only at hrest
        obtain ⟨_, _, _, _, _, _, hb1⟩ := hrest
        -- Since `α = β`, `b_tot` MUST be `0` (otherwise `Even d → α < α`, impossible!)!
        have hb0 : (Ks.map (bdryDef G d)).sum = 0 := by
          by_contra hne
          have h := (hb1 (by omega)).2.2 hd_ev
          omega
        cases Ks with
        | nil => exact hKne rfl
        | cons K rest =>
          have hK := hcomp K (List.mem_cons_self ..)
          have hbK : bdryDef G d K = 0 := by simp only [List.map_cons, List.sum_cons] at hb0; omega
          -- Every `v ∈ K` has `G.degree v = d` and `degIn G K v = d`, so NO edges of `G` leave `K`!
          have hno_out : ∀ v ∈ K, ∀ w : Fin N, G.Adj v w → w ∈ K := by
            intro v hv w hvw
            have hdeg_in : degIn G K v = d := by
              have hle : degIn G K v ≤ d := by
                have hsub : K.filter (fun x => G.Adj v x) ⊆ G.neighborFinset v := fun x hx =>
                  (mem_neighborFinset G v x).mpr (Finset.mem_filter.mp hx).2
                have := Finset.card_le_card hsub
                rw [G.card_neighborFinset_eq_degree, hK.hdeg_G v hv] at this; exact this
              have h0 : d - degIn G K v = 0 := by
                have hle_sum := Finset.single_le_sum (f := fun u => d - degIn G K u)
                  (fun _ _ => Nat.zero_le _) hv
                change d - degIn G K v ≤ bdryDef G d K at hle_sum
                omega
              omega
            have hsub : K.filter (fun x => G.Adj v x) ⊆ G.neighborFinset v := fun x hx =>
              (mem_neighborFinset G v x).mpr (Finset.mem_filter.mp hx).2
            have hcard_eq : (K.filter (fun x => G.Adj v x)).card = (G.neighborFinset v).card := by
              rw [G.card_neighborFinset_eq_degree, hK.hdeg_G v hv]; exact hdeg_in
            have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
            have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
            rw [← heq] at hw; exact (Finset.mem_filter.mp hw).1
          -- Every vertex of `K` has `M.degree v = 1` (since `G.degree v = d`), and all `M`-edges from `K` stay inside `K`!
          -- Hence `∑ v ∈ K, M.degree v = K.card` is BOTH even (`2 * #(edges of M in K)`) AND odd (`hK.hodd`)!
          have hMdeg_K : ∀ v ∈ K, M.degree v = 1 := fun v hv => by
            have h1 := hMdeg v
            have h2 := hex v (hK.hdeg_G v hv)
            omega
          have hMK_eq : ∀ v ∈ K, (inducedOn M K).degree v = 1 := fun v hv => by
            have heq : (inducedOn M K).neighborFinset v = M.neighborFinset v := by
              ext w
              rw [mem_neighborFinset, mem_neighborFinset]
              exact ⟨fun h => h.2.2, fun h => ⟨hv, hno_out v hv w (hMle h), h⟩⟩
            rw [← (inducedOn M K).card_neighborFinset_eq_degree, heq,
                M.card_neighborFinset_eq_degree, hMdeg_K v hv]
          have hMK_out : ∀ v ∉ K, (inducedOn M K).degree v = 0 := fun v hv => by
            rw [← (inducedOn M K).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hv hw.1
          have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (inducedOn M K)
          have hsum_K : ∑ v : Fin N, (inducedOn M K).degree v = K.card := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ K)]
            have h1 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ K), (inducedOn M K).degree v = K.card := by
              have hf : Finset.univ.filter (fun v => v ∈ K) = K := by ext v; simp
              rw [hf]
              calc ∑ v ∈ K, (inducedOn M K).degree v = ∑ _v ∈ K, 1 := Finset.sum_congr rfl hMK_eq
                _ = K.card := by simp
            have h2 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ K), (inducedOn M K).degree v = 0 :=
              Finset.sum_eq_zero (fun v hv => hMK_out v (Finset.mem_filter.mp hv).2)
            omega
          rw [hsum_K] at hhand
          rcases hK.hodd with ⟨w, hw⟩
          omega

/-- **10-Line Universal `τ`-Layer Theorem (`universal_tau_layer_le_edges`)**:
For EVERY graph `G` with `Δ(G) ≤ D` and `D ≤ 7`:
`matchingNum G + ∑ k ∈ Finset.Icc 1 D, layerT G k ≤ G.edgeSet.ncard`! -/
theorem universal_tau_layer_le_edges {N D : ℕ} (hD7 : D ≤ 7) (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) :
    matchingNum G + ∑ k ∈ Finset.Icc 1 D, layerT G k ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ D) →
      matchingNum H + ∑ k ∈ Finset.Icc 1 D, layerT H k ≤ H.edgeSet.ncard by
    exact hmain G.edgeSet.ncard G rfl hdeg
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH
    by_cases hle1 : ∀ v : Fin N, H.degree v ≤ 1
    · have hT0 : ∀ k ∈ Finset.Icc 1 D, layerT H k = 0 := by
        intro k hk
        by_cases hk1 : k = 1
        · subst hk1
          unfold layerT
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le (fun α hα => ?_)
          have hαle : α ≤ 1 := (Finset.mem_Icc.mp hα).2
          have hcol : HasABColoring (deleteVertsEdges H ∅) α (1 - α) := by
            have hdeg0 : ∀ v : Fin N, (deleteVertsEdges H ∅).degree v ≤ 1 := fun v =>
              le_trans (deleteVertsEdges_degree_le H ∅ v) (hle1 v)
            by_cases hα0 : α = 0
            · subst hα0; apply hasABColoring_symm; rw [hasABColoring_zero_iff]; exact hdeg0
            · have hα1 : α = 1 := by omega
              rw [hα1, hasABColoring_zero_iff]; exact hdeg0
          have hle := tauAB_le_of_coloring hcol
          simp at hle; omega
        · exact layerT_eq_zero_of_deg_le H k (Finset.mem_Icc.mp hk).1 (fun v => by
            have := hle1 v; have := (Finset.mem_Icc.mp hk).1; omega)
      rw [Finset.sum_eq_zero hT0, add_zero]
      obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
      rw [← hMcard]
      exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
    · push Not at hle1
      obtain ⟨v_ex, hv_ex⟩ := hle1
      obtain ⟨v_max, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
        (fun v => H.degree v) ⟨v_ex, Finset.mem_univ _⟩
      set d := H.degree v_max
      have hd2 : 2 ≤ d := by have := hv_max v_ex (Finset.mem_univ _); omega
      have hdD : d ≤ D := hdegH v_max
      have hdeg_d : ∀ v : Fin N, H.degree v ≤ d := fun v => hv_max v (Finset.mem_univ _)
      -- Helper: deleting any `v₀` of degree `d` drops `e(H)` by `d`!
      have hdel_edges : ∀ v₀ : Fin N, H.degree v₀ = d →
          (deleteVertexEdges H v₀).edgeSet.ncard + d = H.edgeSet.ncard := by
        intro v₀ hv₀
        have hinc : (H.edgeFinset \ (deleteVertexEdges H v₀).edgeFinset).card = d := by
          have hbij : H.edgeFinset \ (deleteVertexEdges H v₀).edgeFinset =
              (H.neighborFinset v₀).image (fun w => s(v₀, w)) := by
            ext e; induction e using Sym2.ind with | _ x y =>
            simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_image, mem_neighborFinset]
            have hadj : (deleteVertexEdges H v₀).Adj x y ↔ H.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀ := Iff.rfl
            rw [hadj]
            constructor
            · rintro ⟨hH, hnot⟩
              have hor : x = v₀ ∨ y = v₀ := by by_contra h; push Not at h; exact hnot ⟨hH, h.1, h.2⟩
              rcases hor with rfl | rfl
              · exact ⟨y, hH, rfl⟩
              · exact ⟨x, hH.symm, Sym2.eq_swap⟩
            · rintro ⟨w, hw, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hw, fun h => h.2.1 rfl⟩
              · exact ⟨hw.symm, fun h => h.2.2 rfl⟩
          rw [hbij, Finset.card_image_of_injOn, H.card_neighborFinset_eq_degree, hv₀]
          intro w₁ _ w₂ hw₂ h
          have hne2 : v₀ ≠ w₂ := H.ne_of_adj ((mem_neighborFinset H v₀ w₂).mp hw₂)
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 hne2
        have hsub : (deleteVertexEdges H v₀).edgeFinset ⊆ H.edgeFinset := fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he.1
        have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
        rw [hinc] at hsdiff
        rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset] at *
        omega
      have hdel_deg : ∀ v₀ v : Fin N, (deleteVertexEdges H v₀).degree v ≤ D := fun v₀ v => by
        have hsub : (deleteVertexEdges H v₀).neighborFinset v ⊆ H.neighborFinset v := fun w hw =>
          (mem_neighborFinset H v w).mpr ((mem_neighborFinset _ v w).mp hw).1
        calc (deleteVertexEdges H v₀).degree v
            = ((deleteVertexEdges H v₀).neighborFinset v).card :=
                ((deleteVertexEdges H v₀).card_neighborFinset_eq_degree v).symm
          _ ≤ (H.neighborFinset v).card := Finset.card_le_card hsub
          _ = H.degree v := H.card_neighborFinset_eq_degree v
          _ ≤ D := hdegH v
      by_cases hTd0 : layerT H d = 0
      · -- Case 1: `layerT H d = 0`! Delete `v_max` (deg `d`): `ν` drops by ≤ 1, `T_1..T_{d-1}` drop by ≤ 1, `T_k = 0` for `k ≥ d`!
        set H' := deleteVertexEdges H v_max
        have heq : H'.edgeSet.ncard + d = H.edgeSet.ncard := hdel_edges v_max rfl
        have hih := ih H'.edgeSet.ncard (by omega) H' rfl (hdel_deg v_max)
        have hnu_drop : matchingNum H ≤ matchingNum H' + 1 := by
          obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
          let M' := deleteVertexEdges M v_max
          have hM'le : M' ≤ H' := fun u w huw => ⟨hMle huw.1, huw.2.1, huw.2.2⟩
          have hM'deg : ∀ v, M'.degree v ≤ 1 := fun v => by
            have hsub : M'.neighborFinset v ⊆ M.neighborFinset v := fun w hw =>
              (mem_neighborFinset M v w).mpr ((mem_neighborFinset M' v w).mp hw).1
            calc M'.degree v = (M'.neighborFinset v).card := (M'.card_neighborFinset_eq_degree v).symm
              _ ≤ (M.neighborFinset v).card := Finset.card_le_card hsub
              _ = M.degree v := M.card_neighborFinset_eq_degree v
              _ ≤ 1 := hMdeg v
          have hM'le_nu : M'.edgeSet.ncard ≤ matchingNum H' :=
            le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun v => by convert hM'deg v, rfl⟩
          have hinc_le : (M.edgeFinset \ M'.edgeFinset).card ≤ 1 := by
            have hsub : M.edgeFinset \ M'.edgeFinset ⊆ (M.neighborFinset v_max).image (fun w => s(v_max, w)) := by
              intro e he; induction e using Sym2.ind with | _ x y =>
              simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_image, mem_neighborFinset] at he ⊢
              have hor : x = v_max ∨ y = v_max := by by_contra h; push Not at h; exact he.2 ⟨he.1, h.1, h.2⟩
              rcases hor with rfl | rfl
              · exact ⟨y, he.1, rfl⟩
              · exact ⟨x, he.1.symm, Sym2.eq_swap⟩
            calc (M.edgeFinset \ M'.edgeFinset).card
                ≤ ((M.neighborFinset v_max).image (fun w => s(v_max, w))).card := Finset.card_le_card hsub
              _ ≤ (M.neighborFinset v_max).card := Finset.card_image_le
              _ = M.degree v_max := M.card_neighborFinset_eq_degree v_max
              _ ≤ 1 := hMdeg v_max
          have hsub_M : M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
            induction e using Sym2.ind with | _ x y =>
            rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he.1
          have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_M
          have hcM : M.edgeFinset.card = M.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
          have hcM' : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
          omega
        have hT_drop : ∀ k ∈ Finset.Icc 1 D, layerT H k ≤ layerT H' k + (if k ≤ d - 1 then 1 else 0) := by
          intro k hk
          split_ifs with hkd
          · exact layerT_deleteVertex_le H v_max k
          · by_cases hkd_eq : k = d
            · subst hkd_eq; omega
            · have hkgt : d + 1 ≤ k := by omega
              rw [layerT_eq_zero_of_deg_le H k (Finset.mem_Icc.mp hk).1 (fun v => by have := hdeg_d v; omega)]
              omega
        have hsum_drop : ∑ k ∈ Finset.Icc 1 D, layerT H k ≤ (∑ k ∈ Finset.Icc 1 D, layerT H' k) + (d - 1) := by
          calc ∑ k ∈ Finset.Icc 1 D, layerT H k
              ≤ ∑ k ∈ Finset.Icc 1 D, (layerT H' k + (if k ≤ d - 1 then 1 else 0)) :=
                Finset.sum_le_sum hT_drop
            _ = (∑ k ∈ Finset.Icc 1 D, layerT H' k) +
                ∑ k ∈ Finset.Icc 1 D, (if k ≤ d - 1 then 1 else 0) := Finset.sum_add_distrib
            _ = (∑ k ∈ Finset.Icc 1 D, layerT H' k) + (Finset.Icc 1 (d - 1)).card := by
                congr 1; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            _ = (∑ k ∈ Finset.Icc 1 D, layerT H' k) + (d - 1) := by rw [Nat.card_Icc]; omega
        omega
      · -- Case 2: `1 ≤ layerT H d`! Since `2 ≤ d ≤ 7`, pick an UNMATCHED `v₀` of degree `d`!
        have hpos_Td : 1 ≤ layerT H d := by omega
        obtain ⟨α, hαI, hα_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 d)
          ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ (fun a => tauAB H a (d - a))
        have hα_le : α ≤ d := (Finset.mem_Icc.mp hαI).2
        have hnot_col : ¬ HasABColoring H α (d - α) := by
          intro hcol
          have h0 : tauAB H α (d - α) = 0 := by
            have hle : tauAB H α (d - α) ≤ (∅ : Finset (Fin N)).card := by
              apply tauAB_le_of_coloring
              have hEq : deleteVertsEdges H ∅ = H := by ext u w; simp [deleteVertsEdges]
              rw [hEq]; exact hcol
            simp at hle; exact hle
          change layerT H d = tauAB H α (d - α) at hα_eq
          omega
        have hcond : Odd d ∨ α = 1 ∨ (d - α) = 1 ∨ α = d - α := by
          -- Cannot have `α = 0` or `d - α = 0` (since `Δ(H) ≤ d` gives `(d, 0)`-coloring!),
          -- and cannot have `Even α ∧ Even (d - α)` (since `hasABColoring_even_even`!).
          have hα0 : α ≠ 0 := by
            intro h0; subst h0; apply hnot_col; apply hasABColoring_symm
            rw [hasABColoring_zero_iff]; simpa using hdeg_d
          have hβ0 : d - α ≠ 0 := by
            intro h0; apply hnot_col
            have hαd : α = d := by omega
            rw [h0, hαd, hasABColoring_zero_iff]; exact hdeg_d
          have hnot_ee : ¬ (Even α ∧ Even (d - α)) := by
            rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
            apply hnot_col
            have hcol := hasABColoring_even_even H p q (fun v => by have := hdeg_d v; omega)
            have h1 : 2 * p = α := by omega
            have h2 : 2 * q = d - α := by omega
            rw [h1, h2] at hcol; exact hcol
          by_cases hd_odd : Odd d
          · exact Or.inl hd_odd
          · -- `d` is even and `2 ≤ d ≤ 7`, so `d ∈ {2, 4, 6}`!
            have hd_ev : Even d := Nat.not_odd_iff_even.mp hd_odd
            rcases hd_ev with ⟨r, hr⟩
            -- `r ∈ {1, 2, 3}`: for `r = 1`, `α = 1`; for `r = 2`, `α ∈ {1, 3}`; for `r = 3`, `α ∈ {1, 3, 5}`!
            have hα_odd : α % 2 = 1 := by
              by_contra hne
              have h1 : Even α := ⟨α / 2, by omega⟩
              have h2 : Even (d - α) := ⟨(d - α) / 2, by omega⟩
              exact hnot_ee ⟨h1, h2⟩
            omega
        obtain ⟨v₀, hv₀_deg, hv₀_nu⟩ :=
          exists_unmatched_maxDeg_of_not_hasABColoring hd2 (by omega) hdeg_d hnot_col hcond
        set H' := deleteVertexEdges H v₀
        have heq : H'.edgeSet.ncard + d = H.edgeSet.ncard := hdel_edges v₀ hv₀_deg
        have hih := ih H'.edgeSet.ncard (by omega) H' rfl (hdel_deg v₀)
        have hT_drop : ∀ k ∈ Finset.Icc 1 D, layerT H k ≤ layerT H' k + (if k ≤ d then 1 else 0) := by
          intro k hk
          split_ifs with hkd
          · exact layerT_deleteVertex_le H v₀ k
          · have hkgt : d + 1 ≤ k := by omega
            rw [layerT_eq_zero_of_deg_le H k (Finset.mem_Icc.mp hk).1 (fun v => by have := hdeg_d v; omega)]
            omega
        have hsum_drop : ∑ k ∈ Finset.Icc 1 D, layerT H k ≤ (∑ k ∈ Finset.Icc 1 D, layerT H' k) + d := by
          calc ∑ k ∈ Finset.Icc 1 D, layerT H k
              ≤ ∑ k ∈ Finset.Icc 1 D, (layerT H' k + (if k ≤ d then 1 else 0)) :=
                Finset.sum_le_sum hT_drop
            _ = (∑ k ∈ Finset.Icc 1 D, layerT H' k) +
                ∑ k ∈ Finset.Icc 1 D, (if k ≤ d then 1 else 0) := Finset.sum_add_distrib
            _ = (∑ k ∈ Finset.Icc 1 D, layerT H' k) + (Finset.Icc 1 d).card := by
                congr 1; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            _ = (∑ k ∈ Finset.Icc 1 D, layerT H' k) + d := by rw [Nat.card_Icc]; omega
        omega

/-- **5-Line Universal `τ`-Layer Slack Closure (`dkFam_step3_universal_tau_layer_close`)**:
For ANY `D ≤ 7` (`1 ≤ D`) and ANY valid family `F` with `ellFam F 2 = D + 1` and `ArrowsFam G F`:
whenever `lenFam F - matchingNum G ≤ ∑ k ∈ Finset.Icc 1 D, (layerT G k - layerW F (k + 1))`,
`targetLFam F ≤ G.edgeSet.ncard`! -/
theorem dkFam_step3_universal_tau_layer_close {N D : ℕ} (hD1 : 1 ≤ D) (hD7 : D ≤ 7)
    {G : SimpleGraph (Fin N)} {F : Finset (List ℕ × List ℕ)}
    (hF : IsValidFam F) (hG : ArrowsFam G F) (hell : ellFam F 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hslack : lenFam F - matchingNum G ≤
      ∑ k ∈ Finset.Icc 1 D, (layerT G k - layerW F (k + 1))) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have hut := universal_tau_layer_le_edges hD7 G hdeg
  rw [targetLFam_eq_sum_layerW_D hF hell]
  have hsplit : Finset.Icc 1 (D + 1) = insert 1 (Finset.Icc 2 (D + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : 1 ∉ Finset.Icc 2 (D + 1) := by simp
  rw [hsplit, Finset.sum_insert hnot1]
  have hW1_le : layerW F 1 ≤ lenFam F := by
    unfold layerW
    calc ((Finset.Icc 2 (lenFam F + 1)).filter (fun r => 1 ≤ ellFam F r)).card
        ≤ (Finset.Icc 2 (lenFam F + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = lenFam F := by rw [Nat.card_Icc]; omega
  have hshift_sum : ∑ h ∈ Finset.Icc 2 (D + 1), layerW F h =
      ∑ k ∈ Finset.Icc 1 D, layerW F (k + 1) := by
    refine Finset.sum_bij (fun h _ => h - 1)
      (fun h hh => by simp only [Finset.mem_Icc] at hh ⊢; omega)
      (fun h₁ hh₁ h₂ hh₂ heq => by simp only [Finset.mem_Icc] at hh₁ hh₂; omega)
      (fun k hk => ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun h hh => by simp only [Finset.mem_Icc] at hh; congr 1; omega)
  have hT_eq : ∑ k ∈ Finset.Icc 1 D, layerT G k =
      (∑ k ∈ Finset.Icc 1 D, layerW F (k + 1)) +
        ∑ k ∈ Finset.Icc 1 D, (layerT G k - layerW F (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hle := layerW_succ_le_layerT hF hG k (Finset.mem_Icc.mp hk).1
    omega
  omega

/-! ### Part 4: Upgraded Pure Branch I Master Dispatcher (`dkFam_step3_branch1_v2`) -/

/-- **Upgraded Pure Branch I Master Dispatcher (`dkFam_step3_branch1_v2`)**:
Extends `dkFam_step3_branch1_dispatch` by also automatically closing:
- **Regime 5 (Universal `τ`-Layer Slack Closure, `D ≤ 7`)**: whenever `D ≤ 7` and
  `lenFam F - matchingNum G ≤ ∑ k ∈ Icc 1 D, (layerT G k - layerW F (k + 1))`;
- **Regime 6 (2-Level Lovász + `t_deg`-Shift + USD Closure, ALL `D ≥ 5`)**: whenever for ANY
  `(D - 1) / 3 < t ≤ D`, `X_hi` (deg `t + 1`), Level-2 Lovász components `Ls` (at `(α', β')` in `H_t`),
  `X_lo` (deg `t`), and `(δ, s_t)`, the 2-level shift + slack margin holds (which directly closes the
  `G_fake'` witness `D = 6, a = [4, 2^{110}], b = [4, 1^{200}], K_1` and all similar 2-level spikes!). -/
theorem dkFam_step3_branch1_v2 {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    (hG : ArrowsFam G (dkFam n m d k))
    (hell : ellFam (dkFam n m d k) 2 = D + 1)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnu : matchingNum G ≤ lenFam (dkFam n m d k) - 1)
    (hIH : IH_dk (targetLFam (dkFam n m d k)))
    (a_star b_star : List ℕ) (hmem_star : (a_star, b_star) ∈ dkFam n m d k)
    (ha_lo : 3 ≤ a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1))
    (hb_lo : 3 ≤ b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2))
    (hsum_star : a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) +
      b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) = D + 2)
    (hWtop_b1 : layerW (dkFam n m d k) (D + 1) ≤
      tauAB G (a_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).1) - 1)
              (b_star[0]'(isValidSeq_length_pos (isValidFam_dkFam hn hm d k _ hmem_star).2) - 1))
    (hresid_v2 : ∀ {n' m' : List ℕ}, IsValidSeq n' → IsValidSeq m' →
      ArrowsFam G (dkFam n' m' d k) →
      ellFam (dkFam n' m' d k) 2 = D + 1 →
      matchingNum G ≤ lenFam (dkFam n' m' d k) - 1 →
      IH_dk (targetLFam (dkFam n' m' d k)) →
      ∀ {α β : ℕ}, Odd α → 3 ≤ α → 2 ≤ β → α + β = D →
      layerW (dkFam n' m' d k) (D + 1) ≤ tauAB G α β →
      ∀ (Ks : List (Finset (Fin N))), Ks.Nodup → Ks.Pairwise Disjoint →
      (∀ K ∈ Ks, LovaszComp G D α β K) →
      HasABColoring (delIntEdgesList G Ks) α β →
      G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard →
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) →
      ∀ (X : Finset (Fin N)),
      (∀ v ∈ X, D ≤ (delIntEdgesList G Ks).degree v) →
      (∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) →
      D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
        (delIntEdgesList G Ks).edgeSet.ncard →
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < lenFam (dkFam n' m' d k) →
      layerW (dkFam n' m' d k) (D + 1) + Ks.length ≤
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum →
      ¬ ((∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
        (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
          ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) →
      (D ≤ 7 → ∑ j ∈ Finset.Icc 1 D, (layerT G j - layerW (dkFam n' m' d k) (j + 1)) <
        lenFam (dkFam n' m' d k) - matchingNum G) →
      targetLFam (dkFam n' m' d k) - (lenFam (dkFam n' m' d k) - matchingNum G) ≤ G.edgeSet.ncard →
      (¬ ∃ (t α' β' : ℕ), (D - 1) / 3 < t ∧ t ≤ D ∧
        ∃ (X_hi : Finset (Fin N)) (Ls : List (Finset (Fin N))) (X_lo : Finset (Fin N)) (δ s_t : ℕ),
          (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
            (delIntEdgesList G Ks).edgeSet.ncard ∧
          Ls.Nodup ∧ Ls.Pairwise Disjoint ∧
          (∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L) ∧
          (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
            t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
            (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
            (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
          (∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v) ∧
          t * X_lo.card +
            (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
            (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
          1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
          ((∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
            (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
                ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
              ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1)) ∧
          min (layerW (dkFam n' m' d k) t)
            ((Ks.map (fun K => (K.card - 1) / 2)).sum +
              (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ) + s_t ≤
            (Ks.map (fun K => (K.card - 1) / 2)).sum +
              (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
          t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW (dkFam n' m' d k) h ≤
            (D - t) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
              (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + X_hi.card +
              (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum + s_t) →
      targetLFam (dkFam n' m' d k) ≤ G.edgeSet.ncard) :
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  refine dkFam_step3_branch1_dispatch hD hn hm hG hell hdeg hnu hIH
    a_star b_star hmem_star ha_lo hb_lo hsum_star hWtop_b1 ?_
  intro n' m' hn' hm' hG' hell' hnu' hIH' α β hα_odd hα3 hβ2 hsum hWtop'
    Ks hnd hdisj hcomp hrem_col he_del hGrem_deg X hX_deg hH_deg he_X
    hlen_lt hWtop_len hsh _hsh_d _hsh_t hFLB
  -- Regime 5: Universal `τ`-Layer Slack Closure for `D ≤ 7`!
  by_cases hUT : D ≤ 7 ∧
      lenFam (dkFam n' m' d k) - matchingNum G ≤
        ∑ j ∈ Finset.Icc 1 D, (layerT G j - layerW (dkFam n' m' d k) (j + 1))
  · exact dkFam_step3_universal_tau_layer_close (by omega) hUT.1
      (isValidFam_dkFam hn' hm' d k) hG' hell' hdeg hUT.2
  -- Regime 6: 2-Level Lovász + `t_deg`-Shift + USD Closure!
  by_cases h2L : ∃ (t α' β' : ℕ), (D - 1) / 3 < t ∧ t ≤ D ∧
      ∃ (X_hi : Finset (Fin N)) (Ls : List (Finset (Fin N))) (X_lo : Finset (Fin N)) (δ s_t : ℕ),
        (t + 1) * X_hi.card + (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard ≤
          (delIntEdgesList G Ks).edgeSet.ncard ∧
        Ls.Nodup ∧ Ls.Pairwise Disjoint ∧
        (∀ L ∈ Ls, LovaszComp (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t α' β' L) ∧
        (deleteVertsEdges (delIntEdgesList G Ks) X_hi).edgeSet.ncard =
          t * (Ls.map (fun L => (L.card - 1) / 2)).sum +
          (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum +
          (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
        (∀ v ∈ X_lo, t ≤ (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).degree v) ∧
        t * X_lo.card +
          (deleteVertsEdges (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls) X_lo).edgeSet.ncard ≤
          (delIntEdgesList (deleteVertsEdges (delIntEdgesList G Ks) X_hi) Ls).edgeSet.ncard ∧
        1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
        ((∀ C ∈ Ks ++ Ls, C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1) ∨
          (∃ C₁ ∈ Ks ++ Ls, 2 * (C₁.card / 2) ≤
              ((Ks ++ Ls).map (fun C => C.card / 2)).sum + (X_hi ∪ X_lo).card + δ + 1 ∧
            ∀ C ∈ Ks ++ Ls, C ≠ C₁ → C.card / 2 ≤ (X_hi ∪ X_lo).card + 3 * δ + 1)) ∧
        min (layerW (dkFam n' m' d k) t)
          ((Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ) + s_t ≤
          (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ls.map (fun L => (L.card - 1) / 2)).sum + X_hi.card + X_lo.card + δ ∧
        t * δ + ∑ h ∈ Finset.Icc (t + 1) (D + 1), layerW (dkFam n' m' d k) h ≤
          (D - t) * (Ks.map (fun K => (K.card - 1) / 2)).sum +
            (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + X_hi.card +
            (Ls.map (fun L => (t - bdryDef (deleteVertsEdges (delIntEdgesList G Ks) X_hi) t L) / 2)).sum + s_t
  · rcases h2L with ⟨t, α', β', ht_lo, ht_le, X_hi, Ls, X_lo, δ, s_t,
      he_Xhi, hndL, hdisjL, hcompL, he_delL, hXlo_deg, he_Xlo, hpos, hsd, hslack, hmarg⟩
    exact dkFam_step3_branch1_two_level_close hD hα3 hn' hm' hG' hell' hIH' ht_lo ht_le
      Ks hnd hdisj hcomp he_del hGrem_deg X_hi he_Xhi Ls hndL hdisjL hcompL he_delL
      X_lo hXlo_deg he_Xlo δ s_t hpos hsd hslack hmarg
  · have hUT_lt : D ≤ 7 → ∑ j ∈ Finset.Icc 1 D, (layerT G j - layerW (dkFam n' m' d k) (j + 1)) <
        lenFam (dkFam n' m' d k) - matchingNum G := fun hD7 => by
      by_contra hge; push Not at hge; exact hUT ⟨hD7, hge⟩
    exact hresid_v2 hn' hm' hG' hell' hnu' hIH' hα_odd hα3 hβ2 hsum hWtop'
      Ks hnd hdisj hcomp hrem_col he_del hGrem_deg X hX_deg hH_deg he_X
      hlen_lt hWtop_len hsh hUT_lt hFLB h2L

end Erdos561
