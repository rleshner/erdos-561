module

public import Erdos561.Gap2.Core.Gap2Tools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Zero-Error Greedy Dominating Set Bound in `K*` -/

/-- Double-counting step: from `U ⊆ K` nonempty in a graph with min internal degree `≥ δ` on `K`,
some `v ∈ K` covers at least `((δ + 1) * U.card + K.card - 1) / K.card` vertices of `U`. -/
lemma exists_vertex_covering_many {N : ℕ} (G : SimpleGraph (Fin N)) (K U : Finset (Fin N))
    (hUK : U ⊆ K) (hUne : U.Nonempty) {δ : ℕ}
    (hmin : ∀ v ∈ K, δ ≤ (K.filter (fun w => G.Adj v w)).card) :
    ∃ v ∈ K, ((δ + 1) * U.card + K.card - 1) / K.card ≤
      (U.filter (fun u => u = v ∨ G.Adj v u)).card := by
  have hKne : K.Nonempty := hUne.mono hUK
  have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
  have hdouble : (δ + 1) * U.card ≤ ∑ v ∈ K, (U.filter (fun u => u = v ∨ G.Adj v u)).card := by
    have hswap : ∑ v ∈ K, (U.filter (fun u => u = v ∨ G.Adj v u)).card =
        ∑ u ∈ U, (K.filter (fun v => u = v ∨ G.Adj v u)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have hper : ∀ u ∈ U, δ + 1 ≤ (K.filter (fun v => u = v ∨ G.Adj v u)).card := by
      intro u hu
      have huK : u ∈ K := hUK hu
      have hsub : insert u (K.filter (fun w => G.Adj u w)) ⊆ K.filter (fun v => u = v ∨ G.Adj v u) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | h2
        · exact Finset.mem_filter.mpr ⟨huK, Or.inl rfl⟩
        · rcases Finset.mem_filter.mp h2 with ⟨hvK, hadj⟩
          exact Finset.mem_filter.mpr ⟨hvK, Or.inr hadj.symm⟩
      have hnot : u ∉ K.filter (fun w => G.Adj u w) := fun h =>
        G.loopless.irrefl u (Finset.mem_filter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      have hm := hmin u huK
      omega
    calc (δ + 1) * U.card = ∑ _u ∈ U, (δ + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, (K.filter (fun v => u = v ∨ G.Adj v u)).card := Finset.sum_le_sum hper
  obtain ⟨v, hvK, hvmax⟩ := Finset.exists_max_image K
    (fun v => (U.filter (fun u => u = v ∨ G.Adj v u)).card) hKne
  have hsum_le : ∑ w ∈ K, (U.filter (fun u => u = w ∨ G.Adj w u)).card ≤
      K.card * (U.filter (fun u => u = v ∨ G.Adj v u)).card := by
    calc ∑ w ∈ K, (U.filter (fun u => u = w ∨ G.Adj w u)).card
        ≤ ∑ _w ∈ K, (U.filter (fun u => u = v ∨ G.Adj v u)).card := Finset.sum_le_sum (fun w hw => hvmax w hw)
      _ = K.card * (U.filter (fun u => u = v ∨ G.Adj v u)).card := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨v, hvK, ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred hKpos]
  have hmul : K.card * (U.filter (fun u => u = v ∨ G.Adj v u)).card =
      (U.filter (fun u => u = v ∨ G.Adj v u)).card * K.card := Nat.mul_comm ..
  omega

/-! ### 2. Dominating Set Kills Top-Degree Stars (`dominating_kills_top_star`) -/

def subGraphK_d {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩

/-- **Dominating-Set Top-Star Elimination (`dominating_kills_top_star`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`,
`∀ v, G.degree v ≤ D`, `∀ v, H.degree v ≤ D - 1`:
if `U_R ⊆ K*` dominates `K*` in `G` and `U_R.card < (a.drop W₁).length`, then
`countGe (b.drop (W₂ + X.card)) D = 0`! -/
theorem dominating_kills_top_star {N D : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (_ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_R : Finset (Fin N)} (hUR_sub : U_R ⊆ K_star)
    (hUR_dom : ∀ x ∈ K_star, x ∈ U_R ∨ ∃ v ∈ U_R, G.Adj v x)
    (hUR_lt : U_R.card < (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) D = 0 := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  by_contra hne
  have hpos : 1 ≤ countGe (b.drop (W₂ + X.card)) D := Nat.pos_of_ne_zero hne
  -- Color `E(Ks₁) ∪ E_{K*}(U_R)` Red (all internal edges of `K*` incident to `U_R`), rest Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_R ∨ y ∈ U_R)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK', hx, hy⟩ => Or.inl ⟨K, hK', hy, hx⟩)
        (fun ⟨hx, hy, hu⟩ => Or.inr ⟨hy, hx, hu.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · -- Red cannot contain `a`: at most `W₁` stars use `Ks₁`, at most `U_R.card` stars touch `U_R`!
    let RK₁ := subGraphK_d R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_UR := by
      intro i _
      have ha_pos : 0 < a[i] := isValidSeq_pos _ha i
      let l0 : Fin a[i] := ⟨0, ha_pos⟩
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
      rcases hRadj.2 with hK1 | ⟨_, _, hx | hy⟩
      · exact Finset.mem_union_left _ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l0, hRadj, hK1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (a.drop W₁).length = a.length - W₁ := List.length_drop ..
    have hUR_lt' : U_R.card < (a.drop W₁).length := hUR_lt
    omega
  · -- Blue cannot contain `b`: every Blue star of size `≥ D` not touching `Ks₂ ∪ X` has center `v`,
    -- with `deg_{G \ R}(v) ≤ D - 1` (both inside `K*` via `U_R` domination, and outside `K*` via `Δ(H) ≤ D - 1`)!
    let BK₂ := subGraphK_d (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let BigB := Finset.univ.filter (fun i : Fin b.length => D ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X := by
      intro i hi
      by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ h)
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_right _ h)
      have hDi : D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · -- Center in `K*`: if in `U_R`, every `K*`-neighbor is Red; else has a `U_R`-neighbor in `K*` (Red)!
        rcases hUR_dom (c ⟨i, 0⟩) hctrK with hctrU | ⟨v, hvU, hadj⟩
        · -- Every leaf `c ⟨i, l.succ⟩` cannot lie in `K*`, so all `b[i]` edges lie in `H` (`Δ(H) ≤ D - 1`)!
          have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
              H.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            rw [mem_neighborFinset]
            have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
            have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
              intro K hKm ⟨h0K, hlK⟩
              by_cases hKeq : K = K_star
              · subst hKeq; exact hBadj.2 ⟨hBadj.1, Or.inr ⟨h0K, hlK, Or.inl hctrU⟩⟩
              · have hKer := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKm⟩
                by_cases hK1 : K ∈ Ks₁
                · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
                · exact hnotK₂ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
            simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
            exact ⟨⟨hBadj.1, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
              fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
              H.card_neighborFinset_eq_degree] at hc
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
          omega
        · -- `v ∈ U_R ⊆ K*` is adjacent to `c ⟨i, 0⟩` via a RED edge, so `v ∉` Blue leaves of `i`, hence `deg_G ≥ b[i] + 1 > D`!
          have hvG : v ∈ G.neighborFinset (c ⟨i, 0⟩) := (mem_neighborFinset ..).mpr hadj.symm
          have hv_not : v ∉ (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
            rw [heq] at hBadj
            exact hBadj.2 ⟨hBadj.1, Or.inr ⟨hctrK, hUR_sub hvU, Or.inr hvU⟩⟩
          have hsub : insert v ((Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
              G.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
            · exact hvG
            · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩
              rw [mem_neighborFinset]
              exact (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hleaf_inj,
              Finset.card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree] at hc
          have := hG_deg (c ⟨i, 0⟩); omega
      · -- Center NOT in `K*`: every Blue edge of `i` not in `Ks₁ ∪ Ks₂ ∪ X` lies in `H` (`Δ(H) ≤ D - 1`)!
        have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            H.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
          have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
            intro K hKm ⟨h0K, hlK⟩
            have hKne : K ≠ K_star := fun h => hctrK (h ▸ h0K)
            have hKer := Finset.mem_erase.mpr ⟨hKne, List.mem_toFinset.mpr hKm⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · exact hnotK₂ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hBadj.1, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
            fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
            H.card_neighborFinset_eq_degree] at hc
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
        omega
    have hc := le_trans (Finset.card_le_card hBigB_sub) (Finset.card_union_le ..)
    have hBigB_eq : BigB.card = countGe b D := (countGe_eq_card_fin b D).symm
    have hcg : countGe (b.drop (W₂ + X.card)) D = countGe b D - (W₂ + X.card) :=
      ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) D
    omega

/-- Symmetric version of `dominating_kills_top_star`: if `U_B ⊆ K*` dominates `K*` and
`U_B.card < (b.drop (W₂ + X.card)).length`, then `countGe (a.drop W₁) D = 0`. -/
theorem dominating_kills_top_star_symm {N D : ℕ} (_hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_B : Finset (Fin N)} (hUB_sub : U_B ⊆ K_star)
    (hUB_dom : ∀ x ∈ K_star, x ∈ U_B ∨ ∃ v ∈ U_B, G.Adj v x)
    (hUB_lt : U_B.card < (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) D = 0 := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  by_contra hne
  have hpos : 1 ≤ countGe (a.drop W₁) D := Nat.pos_of_ne_zero hne
  -- Color `B := E(Ks₂) ∪ E_G(X) ∪ E_{K*}(U_B)` Blue, and `R := G \ B` Red!
  let B : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨
         (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_B ∨ y ∈ U_B)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK', hx, hy⟩ | hX | ⟨hx, hy, hu⟩
        · exact Or.inl ⟨K, hK', hy, hx⟩
        · exact Or.inr (Or.inl hX.symm)
        · exact Or.inr (Or.inr ⟨hy, hx, hu.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hBle : B ≤ G := fun _ _ h => h.1
  rcases arrows_symm hArr B hBle with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · -- Blue cannot contain `b`: at most `W₂ + |X| + |U_B| < b.length` stars!
    let BK₂ := subGraphK_d B Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    have hall : (Finset.univ : Finset (Fin b.length)) ⊆ I_K₂ ∪ I_X ∪ I_UB := by
      intro i _
      let l0 : Fin b[i] := ⟨0, isValidSeq_pos hb i⟩
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)
      rcases hBadj.2 with hK2 | (hx | hy) | ⟨_, _, hx | hy⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l0, hBadj, hK2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩)
    have hc := le_trans (Finset.card_le_card hall)
      (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
    have hUB_lt' : U_B.card < (b.drop (W₂ + X.card)).length := hUB_lt
    omega
  · -- Red (`G \ B`) cannot contain `a`: every Red star of size `≥ D` must touch `Ks₁`!
    let RK₁ := subGraphK_d (G \ B) Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    let BigA := Finset.univ.filter (fun i : Fin a.length => D ≤ a[i])
    have hBigA_sub : BigA ⊆ I_K₁ := by
      intro i hi
      by_contra hnotK₁
      have hDi : D ≤ a[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hnotX : ∀ l : Fin a[i], c ⟨i, 0⟩ ∉ X ∧ c ⟨i, l.succ⟩ ∉ X := fun l => by
        have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        exact ⟨fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inl hx))⟩,
          fun hy => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inr hy))⟩⟩
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · rcases hUB_dom (c ⟨i, 0⟩) hctrK with hctrU | ⟨v, hvU, hadj⟩
        · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
              H.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            rw [mem_neighborFinset]
            have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
              intro K hKm ⟨h0K, hlK⟩
              by_cases hKeq : K = K_star
              · subst hKeq; exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr ⟨h0K, hlK, Or.inl hctrU⟩)⟩
              · have hKer := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKm⟩
                by_cases hK1 : K ∈ Ks₁
                · exact hnotK₁ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hRadj, K, hK1, h0K, hlK⟩)
                · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩⟩
            simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
            exact ⟨⟨hRadj.1, hnotK⟩, (hnotX l).1, (hnotX l).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
              H.card_neighborFinset_eq_degree] at hc
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
          omega
        · have hvG : v ∈ G.neighborFinset (c ⟨i, 0⟩) := (mem_neighborFinset ..).mpr hadj.symm
          have hv_not : v ∉ (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            rw [heq] at hRadj
            exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr ⟨hctrK, hUB_sub hvU, Or.inr hvU⟩)⟩
          have hsub : insert v ((Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
              G.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
            · exact hvG
            · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩
              rw [mem_neighborFinset]
              exact (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hleaf_inj,
              Finset.card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree] at hc
          have := hG_deg (c ⟨i, 0⟩); omega
      · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            H.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
            intro K hKm ⟨h0K, hlK⟩
            have hKne : K ≠ K_star := fun h => hctrK (h ▸ h0K)
            have hKer := Finset.mem_erase.mpr ⟨hKne, List.mem_toFinset.mpr hKm⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hnotK₁ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hRadj, K, hK1, h0K, hlK⟩)
            · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩⟩
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hRadj.1, hnotK⟩, (hnotX l).1, (hnotX l).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
            H.card_neighborFinset_eq_degree] at hc
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
        omega
    have hc := Finset.card_le_card hBigA_sub
    have hBigA_eq : BigA.card = countGe a D := (countGe_eq_card_fin a D).symm
    have hcg : countGe (a.drop W₁) D = countGe a D - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ D
    omega

end Erdos561
