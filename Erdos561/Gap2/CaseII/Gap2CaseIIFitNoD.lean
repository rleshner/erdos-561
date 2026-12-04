module

public import Erdos561.Gap2.CaseII.Gap2CaseIIDom
public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. 2-Threshold Partial Dominating Set Potential -/

def pdomPhi (t₁ t₂ u : ℕ) : ℕ :=
  2 * u + min u t₂ + 3 * min u t₁

private lemma pdomPhi_mono (t₁ t₂ : ℕ) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    pdomPhi t₁ t₂ u₁ ≤ pdomPhi t₁ t₂ u₂ := by
  unfold pdomPhi; omega

private lemma pdomPhi_step {t₁ t₂ u c : ℕ} (ht : t₁ ≤ t₂) (hcu : c ≤ u)
    (hc1 : 1 ≤ c) (hc2 : t₁ < u → 2 ≤ c) (hc3 : t₂ < u → 3 ≤ c) :
    pdomPhi t₁ t₂ (u - c) + 6 ≤ pdomPhi t₁ t₂ u := by
  unfold pdomPhi
  by_cases h3 : t₂ < u
  · have := hc3 h3; omega
  · by_cases h2 : t₁ < u
    · have := hc2 h2; omega
    · omega

private lemma exists_partial_dom_step {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, 4 ≤ degIn G K v) (Y : ℕ) (hY1 : 1 ≤ Y)
    (S : Finset (Fin N)) (hSK : S ⊆ K) :
    ∀ k : ℕ, S.card ≤ k →
      ∃ U : Finset (Fin N), U ⊆ K ∧
        (S.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y ∧
        (S.card < Y ∧ U = ∅ ∨
          6 * U.card + pdomPhi (K.card / 5) (2 * K.card / 5) Y ≤
            pdomPhi (K.card / 5) (2 * K.card / 5) S.card + 6) := by
  intro k
  induction k generalizing S with
  | zero =>
    intro hle
    have hS0 : S.card = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨by omega, rfl⟩⟩
    have hsub : S.filter (fun x => x ∉ (∅ : Finset (Fin N)) ∧ ∀ v ∈ (∅ : Finset (Fin N)), ¬ G.Adj v x) ⊆ S :=
      Finset.filter_subset ..
    have := Finset.card_le_card hsub; omega
  | succ k ih =>
    intro hle
    by_cases hlt : S.card < Y
    · refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨hlt, rfl⟩⟩
      have hsub : S.filter (fun x => x ∉ (∅ : Finset (Fin N)) ∧ ∀ v ∈ (∅ : Finset (Fin N)), ¬ G.Adj v x) ⊆ S :=
        Finset.filter_subset ..
      have := Finset.card_le_card hsub; omega
    · push Not at hlt
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hK_pos : 0 < K.card := lt_of_lt_of_le (Finset.card_pos.mpr hSne) (Finset.card_le_card hSK)
      obtain ⟨v, hvK, hcov⟩ := exists_vertex_covering_many G K S hSK hSne (δ := 4) hdeg
      let C := S.filter (fun x => x = v ∨ G.Adj v x)
      have hcov_mul : 5 * S.card ≤ K.card * C.card := by
        have h1 : (5 * S.card + K.card - 1) / K.card ≤ C.card := by simpa [C] using hcov
        have h2 := Nat.mul_le_mul_left K.card h1
        have h3 : 5 * S.card ≤ K.card * ((5 * S.card + K.card - 1) / K.card) := by
          have hdiv := Nat.div_add_mod (5 * S.card + K.card - 1) K.card
          have hmod := Nat.mod_lt (5 * S.card + K.card - 1) hK_pos
          omega
        omega
      have hC_pos : 1 ≤ C.card := by
        by_contra h0; push Not at h0
        have hC0 : C.card = 0 := by omega
        rw [hC0, mul_zero] at hcov_mul; omega
      let S' := S \ C
      have hC_sub : C ⊆ S := Finset.filter_subset ..
      have hS'_card : S'.card = S.card - C.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
        have h2 : (S \ C).card = S'.card := rfl
        omega
      have hS'_le : S'.card ≤ k := by omega
      obtain ⟨U', hU'K, hU'unc, hU'phi⟩ := ih S' (Finset.Subset.trans Finset.sdiff_subset hSK) hS'_le
      refine ⟨insert v U', Finset.insert_subset hvK hU'K, ?_, Or.inr ?_⟩
      · refine lt_of_le_of_lt (Finset.card_le_card (fun x hx => ?_)) hU'unc
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot, hno⟩
        have hxv : x ≠ v := fun h => hxnot (h ▸ Finset.mem_insert_self ..)
        have hxU' : x ∉ U' := fun h => hxnot (Finset.mem_insert_of_mem h)
        have hno_v : ¬ G.Adj v x := hno v (Finset.mem_insert_self ..)
        have hno_U' : ∀ u ∈ U', ¬ G.Adj u x := fun u hu => hno u (Finset.mem_insert_of_mem hu)
        have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, fun hc => by
          rcases (Finset.mem_filter.mp hc).2 with h1 | h2
          · exact hxv h1
          · exact hno_v h2⟩
        exact Finset.mem_filter.mpr ⟨hxS', hxU', hno_U'⟩
      · have hcard_ins : (insert v U').card ≤ U'.card + 1 := Finset.card_insert_le v U'
        have hstep : pdomPhi (K.card / 5) (2 * K.card / 5) S'.card + 6 ≤
            pdomPhi (K.card / 5) (2 * K.card / 5) S.card := by
          rw [hS'_card]
          exact pdomPhi_step (by omega) (Finset.card_le_card hC_sub) hC_pos
            (fun h2 => by
              have hlt1 : K.card < 5 * S.card := by omega
              by_contra hc1; push Not at hc1
              have : K.card * C.card ≤ K.card := by nlinarith
              omega)
            (fun h3 => by
              have hlt2 : 2 * K.card < 5 * S.card := by omega
              by_contra hc2; push Not at hc2
              have : K.card * C.card ≤ 2 * K.card := by nlinarith
              omega)
        rcases hU'phi with ⟨_, rfl⟩ | hbound
        · have hmono := pdomPhi_mono (K.card / 5) (2 * K.card / 5) hlt
          simp only [Finset.card_empty] at hcard_ins; omega
        · omega

theorem exists_partial_dom_set {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, 4 ≤ degIn G K v) {Y : ℕ} (hY1 : 1 ≤ Y) (hY_le : Y ≤ K.card / 5) :
    ∃ U : Finset (Fin N), U ⊆ K ∧
      6 * U.card ≤ 3 * K.card - 6 * Y + 6 ∧
      (K.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y := by
  obtain ⟨U, hUK, hunc, hphi⟩ := exists_partial_dom_step G K hdeg Y hY1 K Subset.rfl K.card le_rfl
  refine ⟨U, hUK, ?_, hunc⟩
  rcases hphi with ⟨hlt, rfl⟩ | hbound
  · omega
  · have hY_phi : pdomPhi (K.card / 5) (2 * K.card / 5) Y = 6 * Y := by
      unfold pdomPhi; omega
    have hK_phi : pdomPhi (K.card / 5) (2 * K.card / 5) K.card ≤ 3 * K.card := by
      unfold pdomPhi; omega
    rw [hY_phi] at hbound; omega

/-! ### 2. Partial Dominating Set Kills Top Stars (`Blue` and `Red`) -/

def subGraphK_fnd {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩

theorem partial_dom_kills_top_star_blue {N D : ℕ} (hD1 : 1 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_R : Finset (Fin N)} (hUR_sub : U_R ⊆ K_star)
    (hUR_lt : U_R.card < (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hunc_lt : (K_star.filter (fun x => x ∉ U_R ∧ ∀ v ∈ U_R, ¬ G.Adj v x)).card <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) D) :
    False := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let S_unc := K_star.filter (fun x => x ∉ U_R ∧ ∀ v ∈ U_R, ¬ G.Adj v x)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_R ∨ y ∈ U_R)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK', hx, hy⟩ | ⟨hx, hy, hu⟩
        · exact Or.inl ⟨K, hK', hy, hx⟩
        · exact Or.inr ⟨hy, hx, hu.symm⟩⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · let RK₁ := subGraphK_fnd R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_UR := by
      intro i _
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
      rcases hRadj.2 with hK1 | ⟨_, _, hx | hy⟩
      · exact Finset.mem_union_left _ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l0, hRadj, hK1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [List.length_drop] at hUR_lt; omega
  · let BK₂ := subGraphK_fnd (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_S := Finset.univ.filter (fun i : Fin b.length => c ⟨i, 0⟩ ∈ S_unc)
    have hIK₂_le : I_K₂.card ≤ W₂ := star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIS_le : I_S.card ≤ S_unc.card := by
      have hinj : Set.InjOn (fun i : Fin b.length => c ⟨i, 0⟩) (I_S : Set (Fin b.length)) :=
        fun _ _ _ _ h => congrArg Sigma.fst (c.injective h)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
    let BigB := Finset.univ.filter (fun i : Fin b.length => D ≤ b[i])
    have hBigB_sub : BigB ⊆ (I_K₂ ∪ I_X) ∪ I_S := by
      intro i hi
      by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotS : i ∉ I_S := fun h => hnot (Finset.mem_union_right _ h)
      have hDi : D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · have hdom : c ⟨i, 0⟩ ∈ U_R ∨ ∃ v ∈ U_R, G.Adj v (c ⟨i, 0⟩) := by
          by_contra hno; push Not at hno
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hctrK, hno⟩⟩)
        rcases hdom with hctrU | ⟨v, hvU, hadj⟩
        · have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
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
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
        · have hvG : v ∈ G.neighborFinset (c ⟨i, 0⟩) := (mem_neighborFinset ..).mpr hadj.symm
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
      · have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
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
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
    have hc := le_trans (Finset.card_le_card hBigB_sub)
      (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _))
    have hBigB_eq : BigB.card = countGe b D := (countGe_eq_card_fin b D).symm
    have hcg := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) D
    dsimp only [S_unc, W₂, Ks₂] at hIK₂_le hIS_le hunc_lt hcg
    omega

theorem partial_dom_kills_top_star_red {N D : ℕ} (hD1 : 1 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star) {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_B : Finset (Fin N)} (hUB_sub : U_B ⊆ K_star)
    (hUB_lt : U_B.card < (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hunc_lt : (K_star.filter (fun x => x ∉ U_B ∧ ∀ v ∈ U_B, ¬ G.Adj v x)).card <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) D) :
    False := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let S_unc := K_star.filter (fun x => x ∉ U_B ∧ ∀ v ∈ U_B, ¬ G.Adj v x)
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
  · let BK₂ := subGraphK_fnd B Ks₂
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
    rw [List.length_drop] at hUB_lt; dsimp only [W₂, Ks₂] at hIK₂_le; omega
  · let RK₁ := subGraphK_fnd (G \ B) Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_S := Finset.univ.filter (fun i : Fin a.length => c ⟨i, 0⟩ ∈ S_unc)
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIS_le : I_S.card ≤ S_unc.card := by
      have hinj : Set.InjOn (fun i : Fin a.length => c ⟨i, 0⟩) (I_S : Set (Fin a.length)) :=
        fun _ _ _ _ h => congrArg Sigma.fst (c.injective h)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
    let BigA := Finset.univ.filter (fun i : Fin a.length => D ≤ a[i])
    have hBigA_sub : BigA ⊆ I_K₁ ∪ I_S := by
      intro i hi
      by_contra hnot
      have hnotK₁ : i ∉ I_K₁ := fun h => hnot (Finset.mem_union_left _ h)
      have hnotS : i ∉ I_S := fun h => hnot (Finset.mem_union_right _ h)
      have hDi : D ≤ a[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hnotX : ∀ l : Fin a[i], c ⟨i, 0⟩ ∉ X ∧ c ⟨i, l.succ⟩ ∉ X := fun l => by
        have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        exact ⟨fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inl hx))⟩,
          fun hy => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inr hy))⟩⟩
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · have hdom : c ⟨i, 0⟩ ∈ U_B ∨ ∃ v ∈ U_B, G.Adj v (c ⟨i, 0⟩) := by
          by_contra hno; push Not at hno
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hctrK, hno⟩⟩)
        rcases hdom with hctrU | ⟨v, hvU, hadj⟩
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
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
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
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
    have hc := le_trans (Finset.card_le_card hBigA_sub) (Finset.card_union_le ..)
    have hBigA_eq : BigA.card = countGe a D := (countGe_eq_card_fin a D).symm
    have hcg := ns_countGe_drop_antitone ha.2.2 W₁ D
    dsimp only [S_unc, W₁] at hIK₁_le hIS_le hunc_lt hcg
    omega

end Erdos561
