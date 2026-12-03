module

public import Erdos561.Core.EdgeColoring

@[expose] public section

/-!
# Domination Bounds for Erdős Problem #561

This module proves all closed-form domination inequalities needed by the Iterated Lovász
Step-3 engine:

1. **Ore's Lemma (`ore_domination_le_half`)**:
   If every vertex in `K` has a neighbor in `K`, then `2 * domNumOn G K ≤ K.card`.
2. **5-Line Universal Big-Component Domination (`small_comp_domination`)**:
   For `D ≥ 4` and an odd vertex set `K` of order `2 * w + 1 ≥ D + 1` with internal degrees `≤ D`
   and total internal deficit `∑ v ∈ K, (D - deg_K v) ≤ D - 1`,
   `domNumOn G K ≤ w - (D - 2) / 2`.
3. **6-Line $D = 3$ Bridge-Connected Domination (`cubic_bridge_domination`)**:
   For `D = 3`, `K` of order `2 * w + 1 ≥ 5` with one vertex `u₀` of internal degree `2` and all
   other vertices of internal degree `3`, `domNumOn G (K.erase u₀) ≤ w - 1`.
4. **3-Line Weighted-Finset Domination (`weighted_finset_domination`)**:
   Pure-`ℕ` probabilistic domination over `K.powerset` for any fixed rational `a / m` (`0 < a < m`),
   giving `domNumOn G K * m^(D + 1) ≤ K.card * a * m^D + ∑ v ∈ K, (m - a)^(deg_K v + 1) * m^(D - deg_K v)`.
5. **2-Factor $\frac{2}{5} c$ Domination Theorem for $D = 4$** (to be appended below).
-/

namespace Erdos561

open SimpleGraph Finset

section Domination
open Classical

/-- `Q` is a dominating set of `K` inside `G[K]`. -/
def IsDomSet {N : ℕ} (G : SimpleGraph (Fin N)) (K Q : Finset (Fin N)) : Prop :=
  Q ⊆ K ∧ ∀ v ∈ K, v ∈ Q ∨ ∃ u ∈ Q, G.Adj u v

/-- Internal degree of `v` inside `K`. -/
noncomputable def degIn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) : ℕ :=
  (K.filter (fun w => G.Adj v w)).card

/-- Internal open neighborhood of `v` inside `K`. -/
noncomputable def nbrIn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  K.filter (fun w => G.Adj v w)

lemma degIn_eq_card_nbrIn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) :
    degIn G K v = (nbrIn G K v).card := rfl

lemma nbrIn_subset {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) :
    nbrIn G K v ⊆ K := Finset.filter_subset _ _

lemma notMem_nbrIn_self {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) :
    v ∉ nbrIn G K v := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2

lemma isDomSet_self {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    IsDomSet G K K := ⟨Finset.Subset.rfl, fun _ hv => Or.inl hv⟩

/-- Domination number `γ(G[K])` of `K` in `G[K]`. -/
noncomputable def domNumOn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) : ℕ :=
  ((K.powerset.filter (fun Q => IsDomSet G K Q)).image Finset.card).min'
    (Finset.image_nonempty.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, isDomSet_self G K⟩⟩)

lemma exists_min_domSet {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    ∃ Q : Finset (Fin N), IsDomSet G K Q ∧ Q.card = domNumOn G K := by
  have hmem := Finset.min'_mem ((K.powerset.filter (fun Q => IsDomSet G K Q)).image Finset.card)
    (Finset.image_nonempty.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, isDomSet_self G K⟩⟩)
  rcases Finset.mem_image.mp hmem with ⟨Q, hQ, hcard⟩
  exact ⟨Q, (Finset.mem_filter.mp hQ).2, hcard⟩

lemma domNumOn_le_of_isDomSet {N : ℕ} (G : SimpleGraph (Fin N)) {K Q : Finset (Fin N)}
    (hQ : IsDomSet G K Q) : domNumOn G K ≤ Q.card :=
  Finset.min'_le _ Q.card (Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩, rfl⟩)

lemma domNumOn_empty {N : ℕ} (G : SimpleGraph (Fin N)) : domNumOn G ∅ = 0 :=
  Nat.le_zero.mp (domNumOn_le_of_isDomSet G (Q := ∅) (isDomSet_self G ∅))

lemma domNumOn_le_card {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    domNumOn G K ≤ K.card :=
  domNumOn_le_of_isDomSet G (isDomSet_self G K)

lemma domNumOn_mono_graph {N : ℕ} {H G : SimpleGraph (Fin N)} (hHG : H ≤ G) (K : Finset (Fin N)) :
    domNumOn G K ≤ domNumOn H K := by
  obtain ⟨Q, hQ, hcard⟩ := exists_min_domSet H K
  rw [← hcard]
  exact domNumOn_le_of_isDomSet G ⟨hQ.1, fun v hv => (hQ.2 v hv).imp id (fun ⟨u, hu, hadj⟩ => ⟨u, hu, hHG hadj⟩)⟩

lemma domNumOn_union_le {N : ℕ} (G : SimpleGraph (Fin N)) (K₁ K₂ : Finset (Fin N)) :
    domNumOn G (K₁ ∪ K₂) ≤ domNumOn G K₁ + domNumOn G K₂ := by
  obtain ⟨Q₁, hQ₁, hc₁⟩ := exists_min_domSet G K₁
  obtain ⟨Q₂, hQ₂, hc₂⟩ := exists_min_domSet G K₂
  have hU : IsDomSet G (K₁ ∪ K₂) (Q₁ ∪ Q₂) := by
    refine ⟨Finset.union_subset_union hQ₁.1 hQ₂.1, fun v hv => ?_⟩
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases hQ₁.2 v hv1 with h | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hadj⟩
    · rcases hQ₂.2 v hv2 with h | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
  calc domNumOn G (K₁ ∪ K₂) ≤ (Q₁ ∪ Q₂).card := domNumOn_le_of_isDomSet G hU
    _ ≤ Q₁.card + Q₂.card := Finset.card_union_le Q₁ Q₂
    _ = domNumOn G K₁ + domNumOn G K₂ := by rw [hc₁, hc₂]

lemma domNumOn_biUnion_le {N : ℕ} {ι : Type*} (G : SimpleGraph (Fin N))
    (S : Finset ι) (f : ι → Finset (Fin N)) :
    domNumOn G (S.biUnion f) ≤ ∑ i ∈ S, domNumOn G (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [domNumOn_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (domNumOn_union_le G (f a) (s.biUnion f)) (Nat.add_le_add_left ih _)

/-! ### 1. 3-Line Ore's Lemma (`2 * γ(G[K]) ≤ |K|`) -/

/-- **Ore's Lemma**: If every vertex in `K` has at least one neighbor in `K`, then
`2 * domNumOn G K ≤ K.card`. -/
theorem ore_domination_le_half {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hnoIso : ∀ v ∈ K, ∃ w ∈ K, G.Adj v w) :
    2 * domNumOn G K ≤ K.card := by
  obtain ⟨Q, hQ, hcard⟩ := exists_min_domSet G K
  have hcomp : IsDomSet G K (K \ Q) := by
    refine ⟨Finset.sdiff_subset, fun v hv => ?_⟩
    by_cases hvQ : v ∈ Q
    · right
      -- If `v ∈ Q` had NO neighbor in `K \ Q`, then `Q.erase v` would dominate `K`!
      by_contra hno
      push Not at hno
      obtain ⟨w, hwK, hvw⟩ := hnoIso v hv
      have hwQ : w ∈ Q := by
        by_contra hnot
        exact hno w (Finset.mem_sdiff.mpr ⟨hwK, hnot⟩) hvw.symm
      have hwne : w ≠ v := (G.ne_of_adj hvw).symm
      have hsmaller : IsDomSet G K (Q.erase v) := by
        refine ⟨Finset.Subset.trans (Finset.erase_subset v Q) hQ.1, fun x hxK => ?_⟩
        by_cases hxv : x = v
        · subst hxv; exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨hwne, hwQ⟩, hvw.symm⟩
        · by_cases hxQ : x ∈ Q
          · exact Or.inl (Finset.mem_erase.mpr ⟨hxv, hxQ⟩)
          · rcases hQ.2 x hxK with hxQ' | ⟨u, huQ, hux⟩
            · exact absurd hxQ' hxQ
            · have hune : u ≠ v := by
                rintro rfl
                exact hno x (Finset.mem_sdiff.mpr ⟨hxK, hxQ⟩) hux.symm
              exact Or.inr ⟨u, Finset.mem_erase.mpr ⟨hune, huQ⟩, hux⟩
      have hle := domNumOn_le_of_isDomSet G hsmaller
      have her := Finset.card_erase_of_mem hvQ
      have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨v, hvQ⟩
      omega
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvQ⟩)
  have hle := domNumOn_le_of_isDomSet G hcomp
  rw [Finset.card_sdiff_of_subset hQ.1, hcard] at hle
  have hleK := domNumOn_le_card G K
  omega

lemma domNumOn_le_div_two {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hnoIso : ∀ v ∈ K, ∃ w ∈ K, G.Adj v w) :
    domNumOn G K ≤ K.card / 2 := by
  have := ore_domination_le_half G K hnoIso; omega

/-! ### 2. 5-Line Universal Big-Component Domination (`D ≥ 4, b ≤ D - 1`) -/

/-- **5-Line Universal Big-Component Domination**:
For `D ≥ 4`, if `K` has odd order `2 * w + 1 ≥ D + 1`, internal degrees `≤ D`, and total
internal degree deficit `∑ v ∈ K, (D - degIn G K v) ≤ D - 1`, then
`domNumOn G K ≤ w - (D - 2) / 2`. -/
theorem small_comp_domination {N D w : ℕ} (hD : 4 ≤ D)
    (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hcard : K.card = 2 * w + 1) (hge : D + 1 ≤ K.card)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D)
    (hdef : ∑ v ∈ K, (D - degIn G K v) ≤ D - 1) :
    domNumOn G K ≤ w - (D - 2) / 2 := by
  -- Step 1: Some `v₀ ∈ K` has `degIn G K v₀ = D` (since deficit ≤ D - 1 < D + 1 ≤ |K|).
  have hex_v0 : ∃ v₀ ∈ K, degIn G K v₀ = D := by
    by_contra hall; push Not at hall
    have hge1 : ∀ v ∈ K, 1 ≤ D - degIn G K v := fun v hv => by
      have := hdeg v hv; have := hall v hv; omega
    have hsum_ge : K.card ≤ ∑ v ∈ K, (D - degIn G K v) := by
      calc K.card = ∑ _v ∈ K, 1 := by simp
        _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum hge1
    omega
  obtain ⟨v₀, hv₀K, hv₀deg⟩ := hex_v0
  let N₀ : Finset (Fin N) := nbrIn G K v₀
  have hN₀_card : N₀.card = D := hv₀deg
  have hN₀_sub : N₀ ⊆ K := nbrIn_subset G K v₀
  have hv₀_notN₀ : v₀ ∉ N₀ := notMem_nbrIn_self G K v₀
  let N₀cl : Finset (Fin N) := insert v₀ N₀
  have hN₀cl_sub : N₀cl ⊆ K := Finset.insert_subset hv₀K hN₀_sub
  have hN₀cl_card : N₀cl.card = D + 1 := by
    rw [Finset.card_insert_of_notMem hv₀_notN₀, hN₀_card]
  let R : Finset (Fin N) := K \ N₀cl
  have hR_card : R.card = 2 * w - D := by
    rw [Finset.card_sdiff_of_subset hN₀cl_sub, hcard, hN₀cl_card]; omega
  let Iso : Finset (Fin N) := R.filter (fun u => ∀ z ∈ R, ¬ G.Adj u z)
  let R' : Finset (Fin N) := R \ Iso
  have hIso_sub_R : Iso ⊆ R := Finset.filter_subset _ _
  have hR'_card : R'.card = R.card - Iso.card := Finset.card_sdiff_of_subset hIso_sub_R
  have hR'_noIso : ∀ u ∈ R', ∃ z ∈ R', G.Adj u z := by
    intro u hu
    have huR : u ∈ R := (Finset.mem_sdiff.mp hu).1
    have huNotI : u ∉ Iso := (Finset.mem_sdiff.mp hu).2
    have hex : ∃ z ∈ R, G.Adj u z := by
      by_contra hno; push Not at hno
      exact huNotI (Finset.mem_filter.mpr ⟨huR, hno⟩)
    obtain ⟨z, hzR, huz⟩ := hex
    have hzNotI : z ∉ Iso := fun hzI => (Finset.mem_filter.mp hzI).2 u huR huz.symm
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzR, hzNotI⟩, huz⟩
  obtain ⟨Q', hQ', hQ'_card⟩ := exists_min_domSet G R'
  have hQ'_le : Q'.card ≤ R'.card / 2 := by
    rw [hQ'_card]; exact domNumOn_le_div_two G R' hR'_noIso
  -- Case split on `Iso.card ≤ 1` vs `2 ≤ Iso.card`!
  by_cases hIso1 : Iso.card ≤ 1
  · -- Take `Q := insert v₀ (Iso ∪ Q')`!
    let Q : Finset (Fin N) := insert v₀ (Iso ∪ Q')
    have hQ_dom : IsDomSet G K Q := by
      refine ⟨Finset.insert_subset hv₀K (Finset.union_subset
        (Finset.Subset.trans hIso_sub_R Finset.sdiff_subset)
        (Finset.Subset.trans hQ'.1 (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))),
        fun x hxK => ?_⟩
      by_cases hxcl : x ∈ N₀cl
      · rcases Finset.mem_insert.mp hxcl with rfl | hxN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₀).2⟩
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxK, hxcl⟩
        by_cases hxI : x ∈ Iso
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hxI))
        · have hxR' : x ∈ R' := Finset.mem_sdiff.mpr ⟨hxR, hxI⟩
          rcases hQ'.2 x hxR' with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ hu), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQ_sz : Q.card ≤ 1 + Iso.card + Q'.card := by
      calc Q.card ≤ (Iso ∪ Q').card + 1 := Finset.card_insert_le _ _
        _ ≤ Iso.card + Q'.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ = 1 + Iso.card + Q'.card := by omega
    have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub_R
    omega
  · -- `2 ≤ Iso.card`: Pigeonhole yields ONE vertex `x ∈ N₀` adjacent to ALL of `Iso`!
    push Not at hIso1
    have hIso_nbr_sub : ∀ u ∈ Iso, nbrIn G K u ⊆ N₀ := by
      intro u hu z hz
      have hzK : z ∈ K := (Finset.mem_filter.mp hz).1
      have huz : G.Adj u z := (Finset.mem_filter.mp hz).2
      have huR : u ∈ R := (Finset.mem_filter.mp hu).1
      have huNotcl : u ∉ N₀cl := (Finset.mem_sdiff.mp huR).2
      by_contra hzNotN₀
      by_cases hzv0 : z = v₀
      · subst hzv0
        exact huNotcl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huR).1, huz.symm⟩))
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzK, fun h => by
          rcases Finset.mem_insert.mp h with rfl | hN
          · exact hzv0 rfl
          · exact hzNotN₀ hN⟩
        exact (Finset.mem_filter.mp hu).2 z hzR huz
    -- Double-count edges between `Iso` and `N₀`:
    have hdc : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card = ∑ u ∈ Iso, (nbrIn G K u).card := by
      have hL : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card =
          ((N₀ ×ˢ Iso).filter (fun p => G.Adj p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.card_filter]
      have hR' : ∑ u ∈ Iso, (nbrIn G K u).card =
          ((N₀ ×ˢ Iso).filter (fun p => G.Adj p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have heq : nbrIn G K u = N₀.filter (fun x => G.Adj x u) := by
          ext x; simp only [nbrIn, Finset.mem_filter]
          constructor
          · intro h; exact ⟨hIso_nbr_sub u hu (Finset.mem_filter.mpr h), h.2.symm⟩
          · intro ⟨hxN, hxu⟩; exact ⟨hN₀_sub hxN, hxu.symm⟩
        rw [heq, Finset.card_filter]
      rw [hL, hR']
    have hsum_deg_ge : D * Iso.card - (D - 1) ≤ ∑ u ∈ Iso, (nbrIn G K u).card := by
      have hdef_sub : ∑ u ∈ Iso, (D - degIn G K u) ≤ D - 1 :=
        le_trans (Finset.sum_le_sum_of_subset (Finset.Subset.trans hIso_sub_R Finset.sdiff_subset)) hdef
      have hadd : (∑ u ∈ Iso, degIn G K u) + (∑ u ∈ Iso, (D - degIn G K u)) = D * Iso.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ Iso, (degIn G K u + (D - degIn G K u)) = ∑ _u ∈ Iso, D :=
              Finset.sum_congr rfl (fun u hu => by
                have := hdeg u (Finset.sdiff_subset (hIso_sub_R hu)); omega)
          _ = D * Iso.card := by simp [Nat.mul_comm]
      have hsum_eq : ∑ u ∈ Iso, (nbrIn G K u).card = ∑ u ∈ Iso, degIn G K u := rfl
      omega
    -- Therefore some `x ∈ N₀` has `(Iso.filter (G.Adj x)).card ≥ Iso.card`, i.e., `∀ u ∈ Iso, G.Adj x u`!
    have hex_x : ∃ x ∈ N₀, ∀ u ∈ Iso, G.Adj x u := by
      by_contra hno; push Not at hno
      have hlt_all : ∀ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card ≤ Iso.card - 1 := by
        intro x hx
        obtain ⟨u, huI, hnadj⟩ := hno x hx
        have hsub : Iso.filter (fun w => G.Adj x w) ⊆ Iso.erase u := by
          intro w hw
          have hwI := (Finset.mem_filter.mp hw).1
          have hxw := (Finset.mem_filter.mp hw).2
          exact Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ hxw), hwI⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem huI] at hle; exact hle
      have hsum_ub : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card ≤ D * (Iso.card - 1) := by
        calc ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card
            ≤ ∑ _x ∈ N₀, (Iso.card - 1) := Finset.sum_le_sum hlt_all
          _ = D * (Iso.card - 1) := by rw [Finset.sum_const, smul_eq_mul, hN₀_card]
      have hmul : D * (Iso.card - 1) + D = D * Iso.card := by
        have : Iso.card - 1 + 1 = Iso.card := by omega
        calc D * (Iso.card - 1) + D = D * (Iso.card - 1 + 1) := by ring
          _ = D * Iso.card := by rw [this]
      omega
    obtain ⟨x₀, hx₀N₀, hx₀Iso⟩ := hex_x
    let Q : Finset (Fin N) := insert v₀ (insert x₀ Q')
    have hQ_dom : IsDomSet G K Q := by
      refine ⟨Finset.insert_subset hv₀K (Finset.insert_subset (hN₀_sub hx₀N₀)
        (Finset.Subset.trans hQ'.1 (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))),
        fun y hyK => ?_⟩
      by_cases hycl : y ∈ N₀cl
      · rcases Finset.mem_insert.mp hycl with rfl | hyN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hyN₀).2⟩
      · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyK, hycl⟩
        by_cases hyI : y ∈ Iso
        · exact Or.inr ⟨x₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx₀Iso y hyI⟩
        · have hyR' : y ∈ R' := Finset.mem_sdiff.mpr ⟨hyR, hyI⟩
          rcases hQ'.2 y hyR' with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQ_sz : Q.card ≤ 2 + Q'.card := by
      calc Q.card ≤ (insert x₀ Q').card + 1 := Finset.card_insert_le _ _
        _ ≤ (Q'.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 2 + Q'.card := by omega
    have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub_R
    omega

/-! ### 3. 6-Line `D = 3` Bridge-Connected Domination (`γ(K - u₀) ≤ w - 1`) -/

/-- **6-Line `D = 3` Bridge-Connected Domination**:
If `K` has odd order `2 * w + 1 ≥ 5`, `u₀ ∈ K` has `degIn G K u₀ = 2`, and every
`v ∈ K.erase u₀` has `degIn G K v = 3`, then `domNumOn G (K.erase u₀) ≤ w - 1`. -/
theorem cubic_bridge_domination {N w : ℕ}
    (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (u₀ : Fin N)
    (hu₀ : u₀ ∈ K) (hcard : K.card = 2 * w + 1) (hw : 2 ≤ w)
    (hdeg_u₀ : degIn G K u₀ = 2)
    (hdeg_rest : ∀ v ∈ K.erase u₀, degIn G K v = 3) :
    domNumOn G (K.erase u₀) ≤ w - 1 := by
  let K' : Finset (Fin N) := K.erase u₀
  have hK'_card : K'.card = 2 * w := by rw [Finset.card_erase_of_mem hu₀, hcard]; omega
  -- In `K'`, neighbors of `u₀` have `degIn G K' v = 2`, and all other vertices of `K'` have `degIn G K' v = 3`.
  have hdeg_K' : ∀ v ∈ K', degIn G K' v = if G.Adj u₀ v then 2 else 3 := by
    intro v hv
    have hv3 := hdeg_rest v hv
    have hsplit : nbrIn G K v = if G.Adj u₀ v then insert u₀ (nbrIn G K' v) else nbrIn G K' v := by
      ext z; simp only [nbrIn, K']
      split_ifs with hadj
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hzK, hvz⟩
          by_cases hzu : z = u₀
          · exact Or.inl hzu
          · exact Or.inr ⟨⟨hzu, hzK⟩, hvz⟩
        · rintro (rfl | ⟨⟨_, hzK⟩, hvz⟩)
          · exact ⟨hu₀, hadj.symm⟩
          · exact ⟨hzK, hvz⟩
      · simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hzK, hvz⟩
          refine ⟨⟨?_, hzK⟩, hvz⟩
          rintro rfl; exact hadj hvz.symm
        · rintro ⟨⟨_, hzK⟩, hvz⟩; exact ⟨hzK, hvz⟩
    have hu_not : u₀ ∉ nbrIn G K' v := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    change (nbrIn G K v).card = 3 at hv3
    change (nbrIn G K' v).card = _
    rw [hsplit] at hv3
    split_ifs at hv3 ⊢
    · rw [Finset.card_insert_of_notMem hu_not] at hv3; omega
    · exact hv3
  -- Deficit `∑ v ∈ K', (3 - degIn G K' v) = 2`!
  have hdef_K' : ∑ v ∈ K', (3 - degIn G K' v) = 2 := by
    have heq : ∑ v ∈ K', (3 - degIn G K' v) = (K'.filter (fun v => G.Adj u₀ v)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [hdeg_K' v hv]; split_ifs <;> simp
    rw [heq]
    have hflt : K'.filter (fun v => G.Adj u₀ v) = nbrIn G K u₀ := by
      ext v; simp only [K', nbrIn, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hvK⟩, hadj⟩ => ⟨hvK, hadj⟩, fun ⟨hvK, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hvK⟩, hadj⟩⟩
    rw [hflt]; exact hdeg_u₀
  -- Since `|K'| = 2 w ≥ 4 > 2`, some `v₀ ∈ K'` has `degIn G K' v₀ = 3`!
  have hex_v0 : ∃ v₀ ∈ K', degIn G K' v₀ = 3 := by
    by_contra hall; push Not at hall
    have hge1 : ∀ v ∈ K', 1 ≤ 3 - degIn G K' v := fun v hv => by
      have h1 := hdeg_K' v hv; have h2 := hall v hv; split_ifs at h1 <;> omega
    have hsum : K'.card ≤ ∑ v ∈ K', (3 - degIn G K' v) := by
      calc K'.card = ∑ _v ∈ K', 1 := by simp
        _ ≤ ∑ v ∈ K', (3 - degIn G K' v) := Finset.sum_le_sum hge1
    omega
  obtain ⟨v₀, hv₀K', hv₀deg⟩ := hex_v0
  let N₀ : Finset (Fin N) := nbrIn G K' v₀
  have hN₀_card : N₀.card = 3 := hv₀deg
  have hN₀_sub : N₀ ⊆ K' := nbrIn_subset G K' v₀
  have hv₀_notN₀ : v₀ ∉ N₀ := notMem_nbrIn_self G K' v₀
  let N₀cl : Finset (Fin N) := insert v₀ N₀
  have hN₀cl_sub : N₀cl ⊆ K' := Finset.insert_subset hv₀K' hN₀_sub
  have hN₀cl_card : N₀cl.card = 4 := by rw [Finset.card_insert_of_notMem hv₀_notN₀, hN₀_card]
  let R : Finset (Fin N) := K' \ N₀cl
  have hR_card : R.card = 2 * w - 4 := by
    rw [Finset.card_sdiff_of_subset hN₀cl_sub, hK'_card, hN₀cl_card]
  let Iso : Finset (Fin N) := R.filter (fun u => ∀ z ∈ R, ¬ G.Adj u z)
  let R' : Finset (Fin N) := R \ Iso
  have hIso_sub_R : Iso ⊆ R := Finset.filter_subset _ _
  have hR'_card : R'.card = R.card - Iso.card := Finset.card_sdiff_of_subset hIso_sub_R
  have hR'_noIso : ∀ u ∈ R', ∃ z ∈ R', G.Adj u z := by
    intro u hu
    have huR := (Finset.mem_sdiff.mp hu).1
    have huNotI := (Finset.mem_sdiff.mp hu).2
    have hex : ∃ z ∈ R, G.Adj u z := by
      by_contra hno; push Not at hno; exact huNotI (Finset.mem_filter.mpr ⟨huR, hno⟩)
    obtain ⟨z, hzR, huz⟩ := hex
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzR, fun hzI => (Finset.mem_filter.mp hzI).2 u huR huz.symm⟩, huz⟩
  obtain ⟨Q', hQ', hQ'_card⟩ := exists_min_domSet G R'
  have hQ'_le : Q'.card ≤ R'.card / 2 := by rw [hQ'_card]; exact domNumOn_le_div_two G R' hR'_noIso
  by_cases hIso1 : Iso.card ≤ 1
  · let Q : Finset (Fin N) := insert v₀ (Iso ∪ Q')
    have hQ_dom : IsDomSet G K' Q := by
      refine ⟨Finset.insert_subset hv₀K' (Finset.union_subset
        (Finset.Subset.trans hIso_sub_R Finset.sdiff_subset)
        (Finset.Subset.trans hQ'.1 (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))),
        fun x hxK' => ?_⟩
      by_cases hxcl : x ∈ N₀cl
      · rcases Finset.mem_insert.mp hxcl with rfl | hxN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₀).2⟩
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxK', hxcl⟩
        by_cases hxI : x ∈ Iso
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hxI))
        · rcases hQ'.2 x (Finset.mem_sdiff.mpr ⟨hxR, hxI⟩) with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ hu), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQ_sz : Q.card ≤ 1 + Iso.card + Q'.card := by
      calc Q.card ≤ (Iso ∪ Q').card + 1 := Finset.card_insert_le _ _
        _ ≤ Iso.card + Q'.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ = 1 + Iso.card + Q'.card := by omega
    have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub_R
    change domNumOn G K' ≤ w - 1
    omega
  · push Not at hIso1
    -- Same Pigeonhole as `small_comp_domination`: deficit `= 2 < 3 = N₀.card`, so ONE `x₀ ∈ N₀` dominates ALL of `Iso`!
    have hIso_nbr_sub : ∀ u ∈ Iso, nbrIn G K' u ⊆ N₀ := by
      intro u hu z hz
      have hzK' := (Finset.mem_filter.mp hz).1
      have huz := (Finset.mem_filter.mp hz).2
      have huR := (Finset.mem_filter.mp hu).1
      have huNotcl := (Finset.mem_sdiff.mp huR).2
      by_contra hzNotN₀
      by_cases hzv0 : z = v₀
      · subst hzv0
        exact huNotcl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huR).1, huz.symm⟩))
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzK', fun h => by
          rcases Finset.mem_insert.mp h with rfl | hN
          · exact hzv0 rfl
          · exact hzNotN₀ hN⟩
        exact (Finset.mem_filter.mp hu).2 z hzR huz
    have hdc : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card = ∑ u ∈ Iso, (nbrIn G K' u).card := by
      have hL : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card =
          ((N₀ ×ˢ Iso).filter (fun p => G.Adj p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl (fun x _ => Finset.card_filter _ _)
      have hR' : ∑ u ∈ Iso, (nbrIn G K' u).card =
          ((N₀ ×ˢ Iso).filter (fun p => G.Adj p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have heq : nbrIn G K' u = N₀.filter (fun x => G.Adj x u) := by
          ext x; simp only [nbrIn, Finset.mem_filter]
          exact ⟨fun h => ⟨hIso_nbr_sub u hu (Finset.mem_filter.mpr h), h.2.symm⟩,
            fun ⟨hxN, hxu⟩ => ⟨hN₀_sub hxN, hxu.symm⟩⟩
        rw [heq, Finset.card_filter]
      rw [hL, hR']
    have hsum_deg_ge : 3 * Iso.card - 2 ≤ ∑ u ∈ Iso, (nbrIn G K' u).card := by
      have hdef_sub : ∑ u ∈ Iso, (3 - degIn G K' u) ≤ 2 := by
        rw [← hdef_K']
        exact Finset.sum_le_sum_of_subset (Finset.Subset.trans hIso_sub_R Finset.sdiff_subset)
      have hadd : (∑ u ∈ Iso, degIn G K' u) + (∑ u ∈ Iso, (3 - degIn G K' u)) = 3 * Iso.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ Iso, (degIn G K' u + (3 - degIn G K' u)) = ∑ _u ∈ Iso, 3 :=
              Finset.sum_congr rfl (fun u hu => by
                have := hdeg_K' u (Finset.sdiff_subset (hIso_sub_R hu)); split_ifs at this <;> omega)
          _ = 3 * Iso.card := by simp [Nat.mul_comm]
      have hsum_eq : ∑ u ∈ Iso, (nbrIn G K' u).card = ∑ u ∈ Iso, degIn G K' u := rfl
      omega
    have hex_x : ∃ x ∈ N₀, ∀ u ∈ Iso, G.Adj x u := by
      by_contra hno; push Not at hno
      have hlt_all : ∀ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card ≤ Iso.card - 1 := by
        intro x hx; obtain ⟨u, huI, hnadj⟩ := hno x hx
        have hsub : Iso.filter (fun w => G.Adj x w) ⊆ Iso.erase u := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem huI] at hle; exact hle
      have hsum_ub : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card ≤ 3 * (Iso.card - 1) := by
        calc ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card
            ≤ ∑ _x ∈ N₀, (Iso.card - 1) := Finset.sum_le_sum hlt_all
          _ = 3 * (Iso.card - 1) := by rw [Finset.sum_const, smul_eq_mul, hN₀_card]
      omega
    obtain ⟨x₀, hx₀N₀, hx₀Iso⟩ := hex_x
    let Q : Finset (Fin N) := insert v₀ (insert x₀ Q')
    have hQ_dom : IsDomSet G K' Q := by
      refine ⟨Finset.insert_subset hv₀K' (Finset.insert_subset (hN₀_sub hx₀N₀)
        (Finset.Subset.trans hQ'.1 (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))),
        fun y hyK' => ?_⟩
      by_cases hycl : y ∈ N₀cl
      · rcases Finset.mem_insert.mp hycl with rfl | hyN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hyN₀).2⟩
      · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyK', hycl⟩
        by_cases hyI : y ∈ Iso
        · exact Or.inr ⟨x₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx₀Iso y hyI⟩
        · rcases hQ'.2 y (Finset.mem_sdiff.mpr ⟨hyR, hyI⟩) with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQ_sz : Q.card ≤ 2 + Q'.card := by
      calc Q.card ≤ (insert x₀ Q').card + 1 := Finset.card_insert_le _ _
        _ ≤ (Q'.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 2 + Q'.card := by omega
    have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub_R
    change domNumOn G K' ≤ w - 1
    omega

/-! ### 4. 3-Line Pure-`ℕ` Weighted-Finset Domination (for ALL `p = a / m`) -/

/-- Exact binomial sum over `Finset.powerset`:
`∑ A ∈ K.powerset, a ^ A.card * b ^ (K.card - A.card) = (a + b) ^ K.card`. -/
lemma sum_powerset_weight {α : Type*} [DecidableEq α] (K : Finset α) (a b : ℕ) :
    ∑ A ∈ K.powerset, a ^ A.card * b ^ (K.card - A.card) = (a + b) ^ K.card := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ s.powerset, a ^ A.card * b ^ ((insert x s).card - A.card) =
          b * ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card - A.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A hA => ?_)
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [Finset.card_insert_of_notMem hx, show s.card + 1 - A.card = (s.card - A.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ A ∈ s.powerset.image (insert x), a ^ A.card * b ^ ((insert x s).card - A.card) =
          a * ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card - A.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun A hA => ?_)
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hx,
              Nat.add_sub_add_right, pow_succ]
          ring
        · intro A hA B hB hEq
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have h1' := congrArg (fun T => T.erase x) hEq
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h1'
      rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]; ring
    · rw [Finset.disjoint_left]; intro A hA hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- Weight sum restricted to subsets containing a fixed element `v ∈ K`. -/
lemma sum_powerset_weight_mem {α : Type*} [DecidableEq α] {K : Finset α} {v : α} (hv : v ∈ K) (a b : ℕ) :
    ∑ A ∈ K.powerset.filter (fun A => v ∈ A), a ^ A.card * b ^ (K.card - A.card) =
      a * (a + b) ^ (K.card - 1) := by
  have hbij : K.powerset.filter (fun A => v ∈ A) = (K.erase v).powerset.image (insert v) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAK, hvA⟩
      refine ⟨A.erase v, Finset.erase_subset_erase v hAK, Finset.insert_erase hvA⟩
    · rintro ⟨B, hBK, rfl⟩
      exact ⟨Finset.insert_subset hv (Finset.Subset.trans hBK (Finset.erase_subset v K)), Finset.mem_insert_self v B⟩
  rw [hbij, Finset.sum_image]
  · rw [← Finset.card_erase_of_mem hv, ← sum_powerset_weight (K.erase v) a b, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    have hvB : v ∉ B := fun h => (Finset.notMem_erase v K) (Finset.mem_powerset.mp hB h)
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_insert_of_notMem hvB, Finset.card_erase_of_mem hv,
        show K.card - (B.card + 1) = K.card - 1 - B.card by omega, pow_succ]
    ring
  · intro B₁ hB₁ B₂ hB₂ hEq
    have hv1 : v ∉ B₁ := fun h => (Finset.notMem_erase v K) (Finset.mem_powerset.mp hB₁ h)
    have hv2 : v ∉ B₂ := fun h => (Finset.notMem_erase v K) (Finset.mem_powerset.mp hB₂ h)
    have h1 := congrArg (fun T => T.erase v) hEq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h1

/-- Weight sum restricted to subsets disjoint from a fixed subset `T ⊆ K`. -/
lemma sum_powerset_weight_disjoint {α : Type*} [DecidableEq α] {K T : Finset α} (hTK : T ⊆ K) (a b : ℕ) :
    ∑ A ∈ K.powerset.filter (fun A => Disjoint A T), a ^ A.card * b ^ (K.card - A.card) =
      b ^ T.card * (a + b) ^ (K.card - T.card) := by
  have heq : K.powerset.filter (fun A => Disjoint A T) = (K \ T).powerset := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [heq, ← Finset.card_sdiff_of_subset hTK, ← sum_powerset_weight (K \ T) a b, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  have hAK : A.card ≤ (K \ T).card := Finset.card_le_card (Finset.mem_powerset.mp hA)
  have hKT : (K \ T).card + T.card = K.card := Finset.card_sdiff_add_card_eq_card hTK
  rw [show K.card - A.card = T.card + ((K \ T).card - A.card) by omega, pow_add]
  ring

/-- **3-Line Pure-`ℕ` Weighted-Finset Domination Theorem**:
For ANY graph `G`, vertex set `K` with `∀ v ∈ K, degIn G K v ≤ D`, and ANY `0 < a < m`:
`domNumOn G K * m ^ (D + 1) ≤ K.card * a * m ^ D + ∑ v ∈ K, (m - a) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)`. -/
theorem weighted_finset_domination {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D) {a m : ℕ} (ha : 1 ≤ a) (ham : a < m) :
    domNumOn G K * m ^ (D + 1) ≤
      K.card * a * m ^ D + ∑ v ∈ K, (m - a) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) := by
  by_cases hKe : K = ∅
  · subst hKe; simp [domNumOn_empty]
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hKe)
  set b : ℕ := m - a
  have hab : a + b = m := by omega
  let W : Finset (Fin N) → ℕ := fun A => a ^ A.card * b ^ (K.card - A.card)
  let Ncl : Fin N → Finset (Fin N) := fun v => insert v (nbrIn G K v)
  have hNcl_sub : ∀ v ∈ K, Ncl v ⊆ K := fun v hv => Finset.insert_subset hv (nbrIn_subset G K v)
  have hNcl_card : ∀ v ∈ K, (Ncl v).card = degIn G K v + 1 := fun v _ => by
    rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K v)]; rfl
  -- For EVERY `A ⊆ K`, `A ∪ {v ∈ K : Disjoint A (Ncl v)}` dominates `K`, so `domNumOn G K ≤ A.card + |Undom A|`!
  have hpoint : ∀ A ∈ K.powerset,
      domNumOn G K ≤ A.card + (K.filter (fun v => Disjoint A (Ncl v))).card := by
    intro A hA
    have hAK : A ⊆ K := Finset.mem_powerset.mp hA
    let U : Finset (Fin N) := K.filter (fun v => Disjoint A (Ncl v))
    have hdom : IsDomSet G K (A ∪ U) := by
      refine ⟨Finset.union_subset hAK (Finset.filter_subset _ _), fun v hvK => ?_⟩
      by_cases hdisj : Disjoint A (Ncl v)
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvK, hdisj⟩))
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨u, huA, huN⟩
        rcases Finset.mem_insert.mp huN with rfl | huNbr
        · exact Or.inl (Finset.mem_union_left _ huA)
        · exact Or.inr ⟨u, Finset.mem_union_left _ huA, (Finset.mem_filter.mp huNbr).2.symm⟩
    exact le_trans (domNumOn_le_of_isDomSet G hdom) (Finset.card_union_le A U)
  -- Sum `domNumOn G K * W A ≤ (A.card + |Undom A|) * W A` over `A ∈ K.powerset`!
  have hsum_le : ∑ A ∈ K.powerset, domNumOn G K * W A ≤
      (∑ A ∈ K.powerset, A.card * W A) +
      (∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun A hA => by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (W A) (hpoint A hA))
  -- Evaluate LHS = `domNumOn G K * m ^ K.card`:
  have hLHS : ∑ A ∈ K.powerset, domNumOn G K * W A = domNumOn G K * m ^ K.card := by
    rw [← Finset.mul_sum, sum_powerset_weight, hab]
  -- Evaluate RHS₁ = `K.card * a * m ^ (K.card - 1)`:
  have hRHS1 : ∑ A ∈ K.powerset, A.card * W A = K.card * a * m ^ (K.card - 1) := by
    have h1 : ∑ A ∈ K.powerset, A.card * W A =
        ∑ A ∈ K.powerset, ∑ v ∈ K, if v ∈ A then W A else 0 := by
      refine Finset.sum_congr rfl (fun A hA => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hflt : K.filter (fun v => v ∈ A) = A := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨And.right, fun hv => ⟨Finset.mem_powerset.mp hA hv, hv⟩⟩
      rw [hflt]
    rw [h1, Finset.sum_comm]
    calc ∑ v ∈ K, ∑ A ∈ K.powerset, (if v ∈ A then W A else 0)
        = ∑ v ∈ K, ∑ A ∈ K.powerset.filter (fun A => v ∈ A), W A :=
          Finset.sum_congr rfl (fun v _ => (Finset.sum_filter _ _).symm)
      _ = ∑ _v ∈ K, (a * m ^ (K.card - 1)) :=
          Finset.sum_congr rfl (fun v hv => by rw [sum_powerset_weight_mem hv a b, hab])
      _ = K.card * a * m ^ (K.card - 1) := by simp [Nat.mul_assoc]
  -- Evaluate RHS₂ = `∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1))`:
  have hRHS2 : ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A =
      ∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1)) := by
    have h1 : ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A =
        ∑ A ∈ K.powerset, ∑ v ∈ K, if Disjoint A (Ncl v) then W A else 0 := by
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [← Finset.sum_filter, sum_powerset_weight_disjoint (hNcl_sub v hv) a b, hab, hNcl_card v hv]
  rw [hLHS, hRHS1, hRHS2] at hsum_le
  -- Multiply both sides by `m ^ (D + 1)` and cancel `m ^ K.card` (since `m ≥ 2 > 0`)!
  have hm_pos : 0 < m ^ K.card := pow_pos (by omega) K.card
  refine Nat.le_of_mul_le_mul_left ?_ hm_pos
  have hmul := Nat.mul_le_mul_left (m ^ (D + 1)) hsum_le
  have hL_eq : m ^ K.card * (domNumOn G K * m ^ (D + 1)) = m ^ (D + 1) * (domNumOn G K * m ^ K.card) := by ring
  have hR_eq : m ^ (D + 1) * (K.card * a * m ^ (K.card - 1) +
        ∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1))) =
      m ^ K.card * (K.card * a * m ^ D + ∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) := by
    rw [Nat.mul_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · have hpow : m ^ (D + 1) * m ^ (K.card - 1) = m ^ K.card * m ^ D := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc m ^ (D + 1) * (K.card * a * m ^ (K.card - 1))
          = K.card * a * (m ^ (D + 1) * m ^ (K.card - 1)) := by ring
        _ = K.card * a * (m ^ K.card * m ^ D) := by rw [hpow]
        _ = m ^ K.card * (K.card * a * m ^ D) := by ring
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      have hdv_le_D : degIn G K v ≤ D := hdeg v hv
      have hdv_lt_K : degIn G K v + 1 ≤ K.card := by
        rw [← hNcl_card v hv]; exact Finset.card_le_card (hNcl_sub v hv)
      have hpow : m ^ (D + 1) * m ^ (K.card - (degIn G K v + 1)) = m ^ K.card * m ^ (D - degIn G K v) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc m ^ (D + 1) * (b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1)))
          = b ^ (degIn G K v + 1) * (m ^ (D + 1) * m ^ (K.card - (degIn G K v + 1))) := by ring
        _ = b ^ (degIn G K v + 1) * (m ^ K.card * m ^ (D - degIn G K v)) := by rw [hpow]
        _ = m ^ K.card * (b ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) := by ring
  rw [hL_eq, ← hR_eq]; exact hmul

end Domination

end Erdos561
