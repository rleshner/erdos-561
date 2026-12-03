module

public import Erdos561.Gap2.CaseII.Gap2CaseIISymm
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelDrop

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

def subGraphK_pt {N : ℕ} (G : SimpleGraph (Fin N)) (Ks : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ ∃ K ∈ Ks, u ∈ K ∧ v ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

def redUnion_pt {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N)))
    (R_H : SimpleGraph (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := (G.Adj u v ∧ ∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ R_H.Adj u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, K, hK, hu, hv⟩ | h2
    · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
    · exact Or.inr h2.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | h2
    · exact G.loopless.irrefl u h1
    · exact R_H.loopless.irrefl u h2⟩

private lemma edgeFinset_card_eq_ncard_pt {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1

private lemma star_of_mem_star {N : ℕ} {B : SimpleGraph (Fin N)} {b : List ℕ}
    (c : (starForestL b).Copy B) {i₁ i₂ : Fin b.length} {l₁ : Fin (b[i₁] + 1)} {l₂ : Fin (b[i₂] + 1)}
    (heq : c ⟨i₁, l₁⟩ = c ⟨i₂, l₂⟩) : i₁ = i₂ :=
  congrArg Sigma.fst (c.injective heq)

private lemma starExcess_mixed_pt {N E_Z : ℕ} {B H_rem : SimpleGraph (Fin N)}
    {b : List ℕ} (c : (starForestL b).Copy B)
    (J₁ J₂ : Finset (Fin b.length)) (hdisj12 : Disjoint J₁ J₂)
    (L₂ : Fin b.length → Finset (Fin N))
    (hL₂_sub : ∀ i ∈ J₂, L₂ i ⊆ (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩))
    (hex : StarExcessLe H_rem 1 E_Z)
    (hJ₁_in : ∀ i ∈ J₁, ∀ l : Fin b[i], H_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    (hJ₂_in : ∀ i ∈ J₂, ∀ w ∈ L₂ i, H_rem.Adj (c ⟨i, 0⟩) w) :
    (∑ i ∈ J₁, (b[i] - 1)) + (∑ i ∈ J₂, ((L₂ i).card - 1)) ≤ E_Z := by
  set J := J₁ ∪ J₂
  let e := J.orderEmbOfFin rfl
  let ctr : Fin J.card → Fin N := fun k => c ⟨e k, 0⟩
  let leaves : Fin J.card → Finset (Fin N) := fun k =>
    if e k ∈ J₁ then (Finset.univ : Finset (Fin b[e k])).image (fun l => c ⟨e k, l.succ⟩)
    else L₂ (e k)
  have hmem_star : ∀ k x, x ∈ insert (ctr k) (leaves k) → ∃ l : Fin (b[e k] + 1), c ⟨e k, l⟩ = x := by
    intro k x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact ⟨0, rfl⟩
    · dsimp only [leaves] at h'; split_ifs at h' with h1
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      · have h2 : e k ∈ J₂ := by
          have hm : e k ∈ J := Finset.orderEmbOfFin_mem J rfl k
          rcases Finset.mem_union.mp hm with h | h
          · exact absurd h h1
          · exact h
        rcases Finset.mem_image.mp (hL₂_sub (e k) h2 h') with ⟨l, _, rfl⟩
        exact ⟨l.succ, rfl⟩
  have hctr_not : ∀ k : Fin J.card, ctr k ∉ leaves k := fun k hm => by
    have hsub : leaves k ⊆ (Finset.univ : Finset (Fin b[e k])).image (fun l => c ⟨e k, l.succ⟩) := by
      dsimp only [leaves]; split_ifs with h1
      · exact Subset.rfl
      · have h2 : e k ∈ J₂ := by
          rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem J rfl k) with h | h
          · exact absurd h h1
          · exact h
        exact hL₂_sub (e k) h2
    rcases Finset.mem_image.mp (hsub hm) with ⟨l, _, heq⟩
    have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
  have hdisj : ∀ k₁ k₂ : Fin J.card, k₁ ≠ k₂ →
      Disjoint (insert (ctr k₁) (leaves k₁)) (insert (ctr k₂) (leaves k₂)) := by
    intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨l₁, hl₁⟩ := hmem_star k₁ x h1; obtain ⟨l₂, hl₂⟩ := hmem_star k₂ x h2
    exact hne (e.injective (star_of_mem_star c (hl₁.trans hl₂.symm)))
  have hadj : ∀ k : Fin J.card, ∀ w ∈ leaves k, H_rem.Adj (ctr k) w := by
    intro k w hw; dsimp only [leaves] at hw; split_ifs at hw with h1
    · rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩; exact hJ₁_in (e k) h1 l
    · have h2 : e k ∈ J₂ := by
        rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem J rfl k) with h | h
        · exact absurd h h1
        · exact h
      exact hJ₂_in (e k) h2 w hw
  have hex_res := hex ctr leaves hctr_not hdisj hadj
  have hJeq : J = Finset.univ.image (fun k : Fin J.card => e k) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => by have h : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin J rfl]; exact hx
                        exact h,
           fun ⟨k, hk⟩ => hk ▸ Finset.orderEmbOfFin_mem J rfl k⟩
  have hcards : ∀ k : Fin J.card, (leaves k).card - 1 =
      if e k ∈ J₁ then b[e k] - 1 else (L₂ (e k)).card - 1 := fun k => by
    dsimp only [leaves]; split_ifs with h1
    · have hinj : Function.Injective (fun l : Fin b[e k] => c ⟨e k, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rfl
  have hsum_eq : ∑ i ∈ J, (if i ∈ J₁ then b[i] - 1 else (L₂ i).card - 1) =
      ∑ k : Fin J.card, ((leaves k).card - 1) := by
    conv_lhs => rw [hJeq]
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    exact Finset.sum_congr rfl (fun k _ => (hcards k).symm)
  have hsplit : ∑ i ∈ J, (if i ∈ J₁ then b[i] - 1 else (L₂ i).card - 1) =
      (∑ i ∈ J₁, (b[i] - 1)) + ∑ i ∈ J₂, ((L₂ i).card - 1) := by
    dsimp only [J]; rw [Finset.sum_union hdisj12]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])
    · exact Finset.sum_congr rfl (fun i hi => by rw [if_neg (Finset.disjoint_right.mp hdisj12 hi)])
  omega

set_option maxHeartbeats 600000 in
private lemma blue_peel_partition_M1_tight {N : ℕ}
    {B : SimpleGraph (Fin N)}
    {K_star : Finset (Fin N)}
    {Ks₂ : Finset (Finset (Fin N))}
    {X Z : Finset (Fin N)}
    {H_rem H₀ : SimpleGraph (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy B)
    (hH₀_eq : H₀ = deleteVertsEdges H_rem Z)
    (hH₀_deg : ∀ v : Fin N, H₀.degree v ≤ 1)
    {E_Z : ℕ} (hex : StarExcessLe H_rem 1 E_Z)
    (hB_cov : ∀ u v, B.Adj u v →
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ X ∨ v ∈ X) ∨
      (u ∈ K_star ∧ v ∈ K_star) ∨ H_rem.Adj u v) :
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let b' := b.drop (W₂ + X.card)
    2 * b'.length + excessSum b' ≤ K_star.card + 2 * Z.card + E_Z + 2 * H₀.edgeSet.ncard := by
  intro W₂ b'
  let J_good := Finset.univ.filter (fun i : Fin b.length =>
    ∀ l : Fin b[i], H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let J_bad := Finset.univ \ J_good
  let J_Ks₂ := J_bad.filter (fun i =>
    ∃ K ∈ Ks₂, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  let J_X := (J_bad \ J_Ks₂).filter (fun i =>
    ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ X ∨ c ⟨i, l.succ⟩ ∈ X)
  let J_K := ((J_bad \ J_Ks₂) \ J_X).filter (fun i =>
    ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)
  let J_Z := ((J_bad \ J_Ks₂) \ J_X) \ J_K
  let J_rem := Finset.univ \ (J_Ks₂ ∪ J_X)
  have hJKs₂_le : J_Ks₂.card ≤ W₂ := by
    let BKs₂ := subGraphK_pt B Ks₂
    have h := star_absorb_le_half_sum (R_K := BKs₂) c (fun _ _ h => h.2)
    refine Nat.le_trans (Finset.card_le_card (fun i hi => ?_)) h
    obtain ⟨K, hK, l, h0, hl⟩ := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, l,
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l),
      K, hK, h0, hl⟩
  have hJX_le : J_X.card ≤ X.card := by
    refine Nat.le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card c X)
    obtain ⟨l, h0 | hl⟩ := (Finset.mem_filter.mp hi).2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩
  let V_in : Fin b.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩)
      (((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image
        (fun l => c ⟨i, l.succ⟩))
  let E_out : Fin b.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).image
      (fun l => c ⟨i, l.succ⟩)
  have hleaf_inj : ∀ i : Fin b.length, Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
    fun i _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hVin_sub : J_K.biUnion V_in ⊆ K_star := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases Finset.mem_insert.mp hxi with rfl | h2
    · exact (Classical.choose_spec (Finset.mem_filter.mp hi).2).1
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVin_disj : (J_K : Set (Fin b.length)).PairwiseDisjoint V_in := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
    rw [Finset.disjoint_left]; intro x h1 h2
    have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
    exact hne (star_of_mem_star c (hl₁.trans hl₂.symm))
  have hsum_in : ∑ i ∈ J_K, (V_in i).card ≤ K_star.card := by
    rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
  have hEout_adj : ∀ i ∈ J_K, ∀ w ∈ E_out i, H_rem.Adj (c ⟨i, 0⟩) w := by
    intro i hi w hw
    have hi' := (Finset.mem_filter.mp hi).1
    have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).1
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).2
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi').2
    rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
    rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hll⟩ | hX | hKs | hHr
    · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hll⟩) hnotKs₂
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
    · exact absurd hKs.2 (Finset.mem_filter.mp hl).2
    · exact hHr
  have hJK_sum : 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1) ≤ K_star.card + ∑ i ∈ J_K, (E_out i).card := by
    have hper : ∀ i ∈ J_K, 2 + (b[i] - 1) ≤ (V_in i).card + (E_out i).card := fun i _ => by
      have hbi_pos : 1 ≤ b[i] := hb.2.1 _ (List.getElem_mem _)
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_image_of_injective _ (hleaf_inj i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
        (p := fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    calc 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1)
        = ∑ i ∈ J_K, (2 + (b[i] - 1)) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J_K, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
      _ = (∑ i ∈ J_K, (V_in i).card) + ∑ i ∈ J_K, (E_out i).card := Finset.sum_add_distrib
      _ ≤ K_star.card + ∑ i ∈ J_K, (E_out i).card := Nat.add_le_add_right hsum_in _
  -- Split `J_K` into `J_K_inZ` (`ctr ∈ Z`) and `J_K_outZ` (`ctr ∉ Z`)
  let J_K_inZ := J_K.filter (fun i => c ⟨i, 0⟩ ∈ Z)
  let J_K_outZ := J_K.filter (fun i => c ⟨i, 0⟩ ∉ Z)
  have hJK_split : ∑ i ∈ J_K, (E_out i).card =
      (∑ i ∈ J_K_inZ, (E_out i).card) + ∑ i ∈ J_K_outZ, (E_out i).card :=
    (Finset.sum_filter_add_sum_filter_not J_K (fun i => c ⟨i, 0⟩ ∈ Z) (fun i => (E_out i).card)).symm
  let E_out_H0 : Fin b.length → Finset (Fin N) := fun i => (E_out i).filter (fun w => w ∉ Z)
  let E_out_Z : Fin b.length → Finset (Fin N) := fun i => (E_out i).filter (fun w => w ∈ Z)
  have hEout_split : ∑ i ∈ J_K_outZ, (E_out i).card =
      (∑ i ∈ J_K_outZ, (E_out_H0 i).card) + ∑ i ∈ J_K_outZ, (E_out_Z i).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 := Finset.card_filter_add_card_filter_not (s := E_out i) (p := fun w => w ∈ Z)
    dsimp only [E_out_H0, E_out_Z]; omega
  -- 1. `J_good.card + ∑ i ∈ J_K_outZ, (E_out_H0 i).card ≤ H₀.edgeSet.ncard`
  have hH0_pack : J_good.card + ∑ i ∈ J_K_outZ, (E_out_H0 i).card ≤ H₀.edgeSet.ncard := by
    have hpos : ∀ i : Fin b.length, 0 < b[i] := fun i => hb.2.1 _ (List.getElem_mem _)
    let fg : Fin b.length → Sym2 (Fin N) := fun i => s(c ⟨i, 0⟩, c ⟨i, (⟨0, hpos i⟩ : Fin b[i]).succ⟩)
    let S_g := J_good.image fg
    let fk : Fin b.length → Finset (Sym2 (Fin N)) := fun i => (E_out_H0 i).image (fun w => s(c ⟨i, 0⟩, w))
    let S_k := J_K_outZ.biUnion fk
    have hSg_card : S_g.card = J_good.card := by
      refine Finset.card_image_of_injOn (fun i₁ _ i₂ _ heq => ?_)
      have hmem : c ⟨i₁, 0⟩ ∈ fg i₂ := by rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact star_of_mem_star c h
    have hfk_card : ∀ i ∈ J_K_outZ, (fk i).card = (E_out_H0 i).card := fun i _ =>
      Finset.card_image_of_injOn (fun w₁ _ w₂ _ heq => by
        have hmem : w₁ ∈ s(c ⟨i, 0⟩, w₂) := by rw [← heq]; exact Sym2.mem_mk_right ..
        rcases Sym2.mem_iff.mp hmem with h | h
        · have hmem' : w₂ ∈ s(c ⟨i, 0⟩, w₁) := by rw [heq]; exact Sym2.mem_mk_right ..
          rcases Sym2.mem_iff.mp hmem' with h' | h'
          · exact h.trans h'.symm
          · exact h'.symm
        · exact h)
    have hfk_mem : ∀ i e, e ∈ fk i → ∀ x ∈ e, ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := by
      intro i e he x hx
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hw).1 with ⟨l, _, rfl⟩
        exact ⟨l.succ, rfl⟩
    have hfk_disj : (J_K_outZ : Set (Fin b.length)).PairwiseDisjoint fk := by
      intro i₁ _ i₂ _ hne; change Disjoint (fk i₁) (fk i₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w₁, _, rfl⟩
      obtain ⟨l₂, hl₂⟩ := hfk_mem i₂ s(c ⟨i₁, 0⟩, w₁) h2 (c ⟨i₁, 0⟩) (Sym2.mem_mk_left ..)
      exact hne (star_of_mem_star c hl₂.symm)
    have hSk_card : S_k.card = ∑ i ∈ J_K_outZ, (E_out_H0 i).card := by
      rw [Finset.card_biUnion hfk_disj]; exact Finset.sum_congr rfl hfk_card
    have hSgSk_disj : Disjoint S_g S_k := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hei⟩
      obtain ⟨l, hl⟩ := hfk_mem i (fg j) hei (c ⟨j, 0⟩) (Sym2.mem_mk_left ..)
      have hji : j = i := star_of_mem_star c hl.symm
      subst hji
      have h1a := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      have hbad : j ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1a).1).1
      exact (Finset.mem_sdiff.mp hbad).2 hj
    have hsub : S_g ∪ S_k ⊆ H₀.edgeFinset := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]; exact (Finset.mem_filter.mp hj).2 ⟨0, hpos j⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hei⟩
        rcases Finset.mem_image.mp hei with ⟨w, hw, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, hH₀_eq]
        exact ⟨hEout_adj i (Finset.mem_filter.mp hi).1 w (Finset.mem_filter.mp hw).1,
               (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hw).2⟩
    rw [← edgeFinset_card_eq_ncard_pt, ← hSg_card, ← hSk_card, ← Finset.card_union_of_disjoint hSgSk_disj]
    exact Finset.card_le_card hsub
  -- 2. `J_Z.card + ∑ i ∈ J_K_outZ, (E_out_Z i).card + J_K_inZ.card ≤ Z.card`
  have hJZ_in_Hrem : ∀ i ∈ J_Z, ∀ l : Fin b[i], H_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
    intro i hi l
    have hi' := (Finset.mem_sdiff.mp hi).1
    have hnotK : i ∉ J_K := (Finset.mem_sdiff.mp hi).2
    have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).1
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).2
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi').2
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
    rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hll⟩ | hX | hKs | hHr
    · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hll⟩) hnotKs₂
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
    · exact absurd (Finset.mem_filter.mpr ⟨hi', l, hKs⟩) hnotK
    · exact hHr
  have hZ_pack : J_Z.card + (∑ i ∈ J_K_outZ, (E_out_Z i).card) + J_K_inZ.card ≤ Z.card := by
    let Z₁ := J_K_outZ.biUnion E_out_Z
    let Z₂ := J_K_inZ.image (fun i => c ⟨i, 0⟩)
    let Z_used := Z₁ ∪ Z₂
    have hZ₁_disj : (J_K_outZ : Set (Fin b.length)).PairwiseDisjoint E_out_Z := by
      intro i₁ _ i₂ _ hne; change Disjoint (E_out_Z i₁) (E_out_Z i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (star_of_mem_star c heq.symm)
    have hZ₁_card : Z₁.card = ∑ i ∈ J_K_outZ, (E_out_Z i).card := Finset.card_biUnion hZ₁_disj
    have hZ₂_card : Z₂.card = J_K_inZ.card :=
      Finset.card_image_of_injOn (fun _ _ _ _ h => star_of_mem_star c h)
    have hZ12_disj : Disjoint Z₁ Z₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨i₁, hi₁, hx1⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, hi₂, heq⟩
      have h12 : i₂ = i₁ := star_of_mem_star c heq
      subst h12
      exact (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    have hZused_sub : Z_used ⊆ Z := Finset.union_subset
      (Finset.biUnion_subset.mpr (fun _ _ x hx => (Finset.mem_filter.mp hx).2))
      (Finset.image_subset_iff.mpr (fun _ hi => (Finset.mem_filter.mp hi).2))
    have hZused_star : ∀ x ∈ Z_used, ∃ i ∈ J_K, ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨i, hi, hx1⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨l, _, rfl⟩
        exact ⟨i, (Finset.mem_filter.mp hi).1, l.succ, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
        exact ⟨i, (Finset.mem_filter.mp hi).1, 0, rfl⟩
    have hJZ_touch : J_Z.card ≤ (Z \ Z_used).card := by
      refine Nat.le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card c (Z \ Z_used))
      have hnotK : i ∉ J_K := (Finset.mem_sdiff.mp hi).2
      have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1
      have hnotg : i ∉ J_good := (Finset.mem_sdiff.mp hbad).2
      have hex_not : ∃ l : Fin b[i], ¬ H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        by_contra hall; push Not at hall
        exact hnotg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨l, hnot⟩ := hex_not
      have hHr := hJZ_in_Hrem i hi l
      rw [hH₀_eq] at hnot; simp only [deleteVertsEdges] at hnot
      have hnot_used : ∀ ll : Fin (b[i] + 1), c ⟨i, ll⟩ ∉ Z_used := fun ll hm => by
        obtain ⟨j, hjK, l', heq⟩ := hZused_star _ hm
        exact hnotK ((star_of_mem_star c heq.symm) ▸ hjK)
      by_cases h0Z : c ⟨i, 0⟩ ∈ Z
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h0Z, hnot_used 0⟩⟩
      · have hlZ : c ⟨i, l.succ⟩ ∈ Z := by by_contra h'; exact hnot ⟨hHr, h0Z, h'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨hlZ, hnot_used l.succ⟩⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card hZused_sub
    have hcu := Finset.card_union_of_disjoint hZ12_disj
    dsimp only [Z_used] at hJZ_touch hsdiff
    omega
  -- 3. `StarExcessLe` on `J_Z ∪ J_K_inZ`
  have hEZ_pack : (∑ i ∈ J_Z, (b[i] - 1)) + ∑ i ∈ J_K_inZ, ((E_out i).card - 1) ≤ E_Z := by
    have hd : Disjoint J_Z J_K_inZ := Finset.disjoint_left.mpr (fun i h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1)
    exact starExcess_mixed_pt c J_Z J_K_inZ hd E_out
      (fun i _ => Finset.image_subset_image (Finset.filter_subset ..))
      hex hJZ_in_Hrem (fun i hi => hEout_adj i (Finset.mem_filter.mp hi).1)
  have hEout_inZ_le : ∑ i ∈ J_K_inZ, (E_out i).card ≤
      J_K_inZ.card + ∑ i ∈ J_K_inZ, ((E_out i).card - 1) := by
    calc ∑ i ∈ J_K_inZ, (E_out i).card
        ≤ ∑ i ∈ J_K_inZ, (1 + ((E_out i).card - 1)) := Finset.sum_le_sum (fun _ _ => by omega)
      _ = J_K_inZ.card + ∑ i ∈ J_K_inZ, ((E_out i).card - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  -- 4. Partition `J_rem = J_K ⊔ J_Z ⊔ J_good` and conclude
  have hJg_zero : ∑ i ∈ J_good, (b[i] - 1) = 0 := Finset.sum_eq_zero (fun i hi => by
    have hle : b[i] ≤ H₀.degree (c ⟨i, 0⟩) := by
      rw [← H₀.card_neighborFinset_eq_degree]
      calc b[i] = ((Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩)).card := by
              rw [Finset.card_image_of_injective _ (hleaf_inj i), Finset.card_univ, Fintype.card_fin]
        _ ≤ (H₀.neighborFinset (c ⟨i, 0⟩)).card := Finset.card_le_card (fun w hw => by
              rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr ((Finset.mem_filter.mp hi).2 l))
    have := hH₀_deg (c ⟨i, 0⟩); omega)
  have hsub_JK : J_K ⊆ J_rem := fun i hi => by
    have h1 := (Finset.mem_filter.mp hi).1
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp h1).2
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by rcases Finset.mem_union.mp hu with h | h <;> contradiction⟩
  have hsub_JZ : J_Z ⊆ J_rem := fun i hi => by
    have h1 := (Finset.mem_sdiff.mp hi).1
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp h1).2
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by rcases Finset.mem_union.mp hu with h | h <;> contradiction⟩
  have hsub_Jg : J_good ⊆ J_rem := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
    rcases Finset.mem_union.mp hu with h | h
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 hi⟩
  have hrem_eq : J_rem = J_K ∪ J_Z ∪ J_good := by
    refine Finset.Subset.antisymm (fun i hi => ?_)
      (Finset.union_subset (Finset.union_subset hsub_JK hsub_JZ) hsub_Jg)
    by_cases hg : i ∈ J_good
    · exact Finset.mem_union_right _ hg
    · have hbad : i ∈ J_bad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩
      have hnotu : i ∉ J_Ks₂ ∪ J_X := (Finset.mem_sdiff.mp hi).2
      have h1 : i ∈ (J_bad \ J_Ks₂) \ J_X := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hbad, fun h => hnotu (Finset.mem_union_left _ h)⟩,
         fun h => hnotu (Finset.mem_union_right _ h)⟩
      by_cases hK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hK)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, hK⟩))
  have hd_KZ : Disjoint J_K J_Z := Finset.disjoint_sdiff
  have hd_KZg : Disjoint (J_K ∪ J_Z) J_good := by
    rw [Finset.disjoint_left]; intro i hi hg
    have hbad : i ∈ J_bad := by
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).1
    exact (Finset.mem_sdiff.mp hbad).2 hg
  have hrem_card : J_rem.card = J_K.card + J_Z.card + J_good.card := by
    rw [hrem_eq, Finset.card_union_of_disjoint hd_KZg, Finset.card_union_of_disjoint hd_KZ]
  have hrem_ge : b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_Ks₂ ∪ J_X).card = b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_Ks₂ ∪ J_X))
    have h2 : (J_Ks₂ ∪ J_X).card ≤ J_Ks₂.card + J_X.card := Finset.card_union_le ..
    dsimp only [b']; rw [List.length_drop]; omega
  have hexc_rem : excessSum b' ≤ ∑ i ∈ J_rem, (b[i] - 1) := by
    rw [← excessAbove_one_eq_excessSum]
    exact excessAbove_drop_le_sum hb.2.2 (W₂ + X.card) 1 J_rem hrem_ge
  have hsum_rem : ∑ i ∈ J_rem, (b[i] - 1) = (∑ i ∈ J_K, (b[i] - 1)) + (∑ i ∈ J_Z, (b[i] - 1)) := by
    rw [hrem_eq, Finset.sum_union hd_KZg, Finset.sum_union hd_KZ, hJg_zero, add_zero]
  omega

theorem peelDrop_M1_blue_tight {N D : ℕ}
    {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hW₁ : ∑ K ∈ Ks₁, K.card / 2 < a.length)
    (hnotfit : K_star.card <
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length +
      excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    2 * b'.length + excessSum b' + 2 * (a'.length - 1) +
      (∑ h ∈ Finset.Icc 2 D, tauAB H 0 (h - 1)) ≤
    K_star.card + 2 * H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set s := a'.length
  have hs_pos : 1 ≤ s := by dsimp only [s, a']; rw [List.length_drop]; omega
  have hno_red : ∀ (R_H : SimpleGraph (Fin N)) (U : Finset (Fin N)),
      R_H ≤ H → U.card ≤ s - 1 → (∀ u v, R_H.Adj u v → u ∈ U ∨ v ∈ U) →
      ∃ cB : (starForestL b).Copy (G \ redUnion_pt G Ks₁ R_H), True := by
    intro R_H U hRH_le hU_le hU_cov
    let R := redUnion_pt G Ks₁ R_H
    have hR_le : R ≤ G := fun u v h => by
      rcases h with ⟨h1, _⟩ | h2
      · exact h1
      · exact (delIntEdgesList_le G Ks) ((deleteVertsEdges_le _ _) (hRH_le h2))
    rcases hArr R hR_le with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · exfalso
      let J₁ := Finset.univ.filter (fun i : Fin a.length =>
        ∃ l : Fin a[i], (subGraphK_pt R Ks₁).Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
      let J₂ := Finset.univ.filter (fun i : Fin a.length =>
        ∃ l : Fin (a[i] + 1), cA ⟨i, l⟩ ∈ U)
      have hcov : Finset.univ ⊆ J₁ ∪ J₂ := by
        intro i _
        have hpos : 0 < a[i] := ha.2.1 _ (List.getElem_mem _)
        let l₀ : Fin a[i] := ⟨0, hpos⟩
        have hRadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) :=
          cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l₀)
        rcases (show (G.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) ∧ ∃ K ∈ Ks₁, cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l₀.succ⟩ ∈ K) ∨
            R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) from hRadj) with ⟨_, K, hK', h0, hl⟩ | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀, hRadj, K, hK', h0, hl⟩)
        · rcases hU_cov _ _ h2 with h0 | hl
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hl⟩)
      have h1 : J₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := subGraphK_pt R Ks₁) cA (fun _ _ h => h.2)
      have h2 : J₂.card ≤ U.card := stars_touching_le_card cA U
      have h3 : a.length ≤ J₁.card + J₂.card := by
        calc a.length = (Finset.univ : Finset (Fin a.length)).card := by simp
          _ ≤ (J₁ ∪ J₂).card := Finset.card_le_card hcov
          _ ≤ J₁.card + J₂.card := Finset.card_union_le ..
      dsimp only [s, a'] at hU_le; rw [List.length_drop] at hU_le; omega
    · exact ⟨cB, trivial⟩
  obtain ⟨Z₁, E₁, hZ₁_le, hstop, hZ₁_leE, he₁, htau₁, _, _⟩ :=
    peel_deg_gt_M_bounded (D := D) (M := 1) (by omega) H (s - 1)
  let H₁ := deleteVertsEdges H Z₁
  rcases hstop with hZ₁_eq | hdeg₁
  · obtain ⟨Z₂, E₂, hdeg₂, _, he₂, htau₂, _, hex₂⟩ := peel_deg_gt_M (D := D) (M := 1) (by omega) H₁
    let R_H := H \ H₁
    have hRH_le : R_H ≤ H := fun _ _ h => h.1
    have hRH_cov : ∀ u v, R_H.Adj u v → u ∈ Z₁ ∨ v ∈ Z₁ := fun u v ⟨h1, h2⟩ => by
      simp only [H₁, deleteVertsEdges] at h2; by_contra h'; push Not at h'; exact h2 ⟨h1, h'.1, h'.2⟩
    obtain ⟨cB, _⟩ := hno_red R_H Z₁ hRH_le hZ₁_le hRH_cov
    have hB_cov : ∀ u v, (G \ redUnion_pt G Ks₁ R_H).Adj u v →
        (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ X ∨ v ∈ X) ∨
        (u ∈ K_star ∧ v ∈ K_star) ∨ H₁.Adj u v := by
      intro u v ⟨hG, hnotR⟩
      by_cases hX : u ∈ X ∨ v ∈ X
      · exact Or.inr (Or.inl hX)
      · push Not at hX
        by_cases hKint : ∃ K ∈ Ks, u ∈ K ∧ v ∈ K
        · obtain ⟨K, hKmem, hu, hv⟩ := hKint
          by_cases hKe : K = K_star
          · subst hKe; exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
          · have hKer : K ∈ Ks.toFinset.erase K_star :=
              Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKmem⟩
            by_cases h1 : K ∈ Ks₁
            · exact absurd (Or.inl ⟨hG, K, h1, hu, hv⟩) hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hu, hv⟩
        · have hHuv : H.Adj u v := ⟨(delIntEdgesList_adj_iff G Ks u v).mpr
            ⟨hG, fun K hKm h => hKint ⟨K, hKm, h⟩⟩, hX.1, hX.2⟩
          by_cases h1 : H₁.Adj u v
          · exact Or.inr (Or.inr (Or.inr h1))
          · exact absurd (Or.inr ⟨hHuv, h1⟩) hnotR
    have htight := blue_peel_partition_M1_tight hb cB (H_rem := H₁) (Z := Z₂) rfl hdeg₂ hex₂ hB_cov
    dsimp only [H₁, b', s, a', W₁, W₂, Ks₂] at he₁ he₂ htau₁ htau₂ hZ₁_eq htight ⊢
    rw [show (1 + 1 : ℕ) = 2 from rfl] at htau₁ htau₂
    omega
  · let k_R := min H₁.edgeSet.ncard (s - 1 - Z₁.card)
    have hkR_le : k_R ≤ H₁.edgeFinset.card := by
      rw [edgeFinset_card_eq_ncard_pt]; exact Nat.min_le_left ..
    obtain ⟨S_e, hSe_sub, hSe_card⟩ := Finset.exists_subset_card_eq hkR_le
    let R_m : SimpleGraph (Fin N) := {
      Adj := fun u v => s(u, v) ∈ S_e
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => by
        have h1 : s(u, u) ∈ H₁.edgeFinset := hSe_sub h
        rw [SimpleGraph.mem_edgeFinset] at h1; exact H₁.loopless.irrefl u h1⟩
    }
    have hRm_le : R_m ≤ H₁ := fun u v h => (SimpleGraph.mem_edgeFinset ..).mp (hSe_sub h)
    let U_m : Finset (Fin N) := S_e.image (fun e => (Quot.out e).1)
    have hUm_card : U_m.card ≤ k_R := le_trans Finset.card_image_le (le_of_eq hSe_card)
    have hUm_cov : ∀ u v, R_m.Adj u v → u ∈ U_m ∨ v ∈ U_m := fun u v h => by
      set e := s(u, v)
      have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      let x := (Quot.out e).1
      have hmem : x ∈ e := hq ▸ Sym2.mem_mk_left x (Quot.out e).2
      rcases Sym2.mem_iff.mp hmem with h1 | h1
      · exact Or.inl (Finset.mem_image.mpr ⟨e, h, h1⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨e, h, h1⟩)
    let R_H := (H \ H₁) ⊔ R_m
    have hRH_le : R_H ≤ H := fun u v h => by
      rcases h with h1 | h2
      · exact h1.1
      · exact (deleteVertsEdges_le _ _) (hRm_le h2)
    have hU_card : (Z₁ ∪ U_m).card ≤ s - 1 := by
      have := Finset.card_union_le Z₁ U_m; dsimp only [k_R] at hUm_card; omega
    have hU_cov : ∀ u v, R_H.Adj u v → u ∈ Z₁ ∪ U_m ∨ v ∈ Z₁ ∪ U_m := fun u v h => by
      rcases h with ⟨h1, h2⟩ | h3
      · simp only [H₁, deleteVertsEdges] at h2
        by_contra h'; push Not at h'
        exact h2 ⟨h1, fun hz => h'.1 (Finset.mem_union_left _ hz), fun hz => h'.2 (Finset.mem_union_left _ hz)⟩
      · rcases hUm_cov u v h3 with h1 | h2
        · exact Or.inl (Finset.mem_union_right _ h1)
        · exact Or.inr (Finset.mem_union_right _ h2)
    obtain ⟨cB, _⟩ := hno_red R_H (Z₁ ∪ U_m) hRH_le hU_card hU_cov
    let H_rem := H₁ \ R_m
    have hH₀_eq : H_rem = deleteVertsEdges H_rem ∅ := by
      ext u v; simp only [deleteVertsEdges, Finset.notMem_empty, not_false_eq_true, and_true]
    have hdeg_rem : ∀ v : Fin N, H_rem.degree v ≤ 1 := fun v => by
      have h1 : H_rem.degree v ≤ H₁.degree v := by
        rw [← H_rem.card_neighborFinset_eq_degree, ← H₁.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hw).1)
      exact le_trans h1 (hdeg₁ v)
    have hex_rem : StarExcessLe H_rem 1 0 := fun ctr leaves _ _ hadj => by
      refine Nat.le_of_eq (Finset.sum_eq_zero (fun i _ => ?_))
      have hsub : leaves i ⊆ H_rem.neighborFinset (ctr i) := fun w hw =>
        (mem_neighborFinset ..).mpr (hadj i w hw)
      have hc := Finset.card_le_card hsub
      rw [H_rem.card_neighborFinset_eq_degree] at hc
      have := hdeg_rem (ctr i); omega
    have hB_cov : ∀ u v, (G \ redUnion_pt G Ks₁ R_H).Adj u v →
        (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ X ∨ v ∈ X) ∨
        (u ∈ K_star ∧ v ∈ K_star) ∨ H_rem.Adj u v := by
      intro u v ⟨hG, hnotR⟩
      by_cases hX : u ∈ X ∨ v ∈ X
      · exact Or.inr (Or.inl hX)
      · push Not at hX
        by_cases hKint : ∃ K ∈ Ks, u ∈ K ∧ v ∈ K
        · obtain ⟨K, hKmem, hu, hv⟩ := hKint
          by_cases hKe : K = K_star
          · subst hKe; exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
          · have hKer : K ∈ Ks.toFinset.erase K_star :=
              Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKmem⟩
            by_cases h1 : K ∈ Ks₁
            · exact absurd (Or.inl ⟨hG, K, h1, hu, hv⟩) hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hu, hv⟩
        · have hHuv : H.Adj u v := ⟨(delIntEdgesList_adj_iff G Ks u v).mpr
            ⟨hG, fun K hKm h => hKint ⟨K, hKm, h⟩⟩, hX.1, hX.2⟩
          by_cases h1 : H₁.Adj u v
          · by_cases h2 : R_m.Adj u v
            · exact absurd (Or.inr (Or.inr h2)) hnotR
            · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
          · exact absurd (Or.inr (Or.inl ⟨hHuv, h1⟩)) hnotR
    have htight := blue_peel_partition_M1_tight hb cB (H_rem := H_rem) (Z := ∅)
      hH₀_eq (fun v => by convert hdeg_rem v) hex_rem hB_cov
    have hHrem_edges : H_rem.edgeSet.ncard = H₁.edgeSet.ncard - k_R := by
      rw [Set.ncard_eq_toFinset_card' H_rem.edgeSet, ← edgeFinset_card_eq_ncard_pt]
      have heq : H_rem.edgeSet.toFinset = H₁.edgeFinset \ S_e := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Set.mem_toFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, H_rem, R_m]; rfl
      have hsdiff := Finset.card_sdiff_add_card_eq_card hSe_sub
      rw [heq]; rw [hSe_card] at hsdiff; omega
    have htauH₁_zero : ∑ h ∈ Finset.Icc 2 D, tauAB H₁ 0 (h - 1) = 0 :=
      Finset.sum_eq_zero (fun h hh => tauAB_eq_zero_of_hasABColoring
        (hasABColoring_zeroOffset (fun v => by have := hdeg₁ v; dsimp only [H₁]; have := (Finset.mem_Icc.mp hh).1; omega) (Or.inl rfl)))
    simp only [Finset.card_empty, mul_zero, add_zero] at htight
    dsimp only [k_R, H₁, b', s, a', W₁, W₂, Ks₂] at he₁ htau₁ htauH₁_zero htight hHrem_edges hnotfit ⊢
    rw [show (1 + 1 : ℕ) = 2 from rfl] at htau₁
    omega

/-- Symmetric zero-`b*` tight `M = 1` peeling bound keeping `a' = a.drop W₁` and `b' = b.drop (W₂ + X.card)`. -/
theorem peelDrop_M1_red_tight {N D : ℕ}
    {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hW₂ : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b.length)
    (hnotfit : K_star.card <
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2))) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    2 * a'.length + excessSum a' + 2 * (b'.length - 1) +
      (∑ h ∈ Finset.Icc 2 D, tauAB H (h - 1) 0) ≤
    K_star.card + 2 * H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hXb : X.card < b.length := by omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁ : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_len : ∑ K ∈ Ks₂, K.card / 2 < b₁.length := by
    dsimp only [b₁]; rw [List.length_drop]; omega
  have hres := peelDrop_M1_blue_tight (D := D) hb₁ ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset (X := ∅)
    hb₁_len (by simp only [hsdiff, Finset.card_empty, add_zero]; exact hnotfit)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    ext u v; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, Nat.add_comm]
  have htau_eq : ∑ h ∈ Finset.Icc 2 D, tauAB H (h - 1) 0 = ∑ h ∈ Finset.Icc 2 D, tauAB H 0 (h - 1) :=
    Finset.sum_congr rfl (fun h _ => tauAB_comm _ _ _)
  dsimp only at hres
  simp only [hsdiff, Finset.card_empty, add_zero, hH_eq, hb₁_drop] at hres
  rw [htau_eq]; exact hres

end Erdos561
