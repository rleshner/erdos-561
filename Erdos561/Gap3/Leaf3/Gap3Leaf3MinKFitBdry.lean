module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKCase2
import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryBoth

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Lightweight bundle of a fitting-boundary witness `(a, b)` on `(G, Ks, X, K_star, Ks₁)`
for any `4 ≤ D` and `OddDegDComp`. -/
structure FitBdryL3 where
  N : ℕ
  D : ℕ
  hD : 4 ≤ D
  G : SimpleGraph (Fin N)
  Ks : List (Finset (Fin N))
  hcomp : ∀ K ∈ Ks, OddDegDComp G D K
  X : Finset (Fin N)
  K_star : Finset (Fin N)
  hK : K_star ∈ Ks
  Ks₁ : Finset (Finset (Fin N))
  hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star
  a : List ℕ
  b : List ℕ
  ha : IsValidSeq a
  hb : IsValidSeq b
  hArr : Arrows G (starForestL a) (starForestL b)

namespace FitBdryL3

noncomputable def H (w : FitBdryL3) : SimpleGraph (Fin w.N) :=
  deleteVertsEdges (delIntEdgesList w.G w.Ks) w.X

noncomputable def w_star (w : FitBdryL3) : ℕ := w.K_star.card / 2
noncomputable def b_star (w : FitBdryL3) : ℕ := bdryDef w.G w.D w.K_star
noncomputable def W₁ (w : FitBdryL3) : ℕ := ∑ K ∈ w.Ks₁, K.card / 2
noncomputable def Ks₂ (w : FitBdryL3) : Finset (Finset (Fin w.N)) :=
  (w.Ks.toFinset.erase w.K_star) \ w.Ks₁
noncomputable def W₂ (w : FitBdryL3) : ℕ := ∑ K ∈ w.Ks₂, K.card / 2
noncomputable def a' (w : FitBdryL3) : List ℕ := w.a.drop w.W₁
noncomputable def b' (w : FitBdryL3) : List ℕ := w.b.drop (w.W₂ + w.X.card)

lemma hK_card (w : FitBdryL3) : w.K_star.card = 2 * w.w_star + 1 := by
  have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); dsimp only [w_star]; omega

end FitBdryL3

/-- Any `(Z_R, S_e)` with `|Z_R| + |S_e| ≤ w.a'.length - 1` cannot support a Red `w.a` in
`redGraph_fbm`, so `w.hArr` yields a Blue copy `cB` of `w.b` in `w.G \ redGraph_fbm`. -/
lemma fitBdryL3_red_gives_blue (w : FitBdryL3)
    (Z_R : Finset (Fin w.N)) (S_e : Finset (Sym2 (Fin w.N)))
    (hs_pos : 1 ≤ w.a'.length)
    (hcard : Z_R.card + S_e.card ≤ w.a'.length - 1) :
    Nonempty ((starForestL w.b).Copy (w.G \ redGraph_fbm w.G w.Ks₁ w.H Z_R S_e)) := by
  set R := redGraph_fbm w.G w.Ks₁ w.H Z_R S_e
  have hR_le : R ≤ w.G := fun u v h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (delIntEdgesList_le w.G w.Ks) ((deleteVertsEdges_le _ _) h1)
    · exact (delIntEdgesList_le w.G w.Ks) ((deleteVertsEdges_le _ _) h1)
  rcases w.hArr R hR_le with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    let pickV : Sym2 (Fin w.N) → Fin w.N := fun e => e.out.1
    have hpick_mem : ∀ e : Sym2 (Fin w.N), pickV e ∈ e := fun e => by
      have h1 : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have h2 : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left ..
      rwa [h1] at h2
    let U_R := Z_R ∪ S_e.image pickV
    have hUR_le : U_R.card ≤ w.a'.length - 1 :=
      le_trans (Finset.card_union_le ..) (by have := Finset.card_image_le (s := S_e) (f := pickV); omega)
    have hJ₁ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K)).card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin w.N) := {
        Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cA (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      have hadj : w.G.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) :=
        hR_le (cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l))
      exact ⟨l, hadj, K, hK, h0, hl⟩
    have hJ₂ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R)).card ≤ U_R.card :=
      stars_touching_le_card cA U_R
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K) ∪
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R) := by
      intro i _
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l₀ : Fin w.a[i] := ⟨0, hpos⟩
      have hRadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) :=
        cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l₀)
      rcases hRadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, hZ⟩ | ⟨_, hSe⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l₀, h0, hl⟩)
      · rcases hZ with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, Finset.mem_union_left _ hl⟩)
      · have hmem_pick := hpick_mem s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩)
        have hmemU : pickV s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩) ∈ U_R :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hSe, rfl⟩)
        rcases Sym2.mem_iff.mp hmem_pick with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0 ▸ hmemU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hl ▸ hmemU⟩)
    have hcard_a : w.a.length ≤ w.W₁ + U_R.card := by
      calc w.a.length = (Finset.univ : Finset (Fin w.a.length)).card := by simp
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_union_le ..
        _ ≤ w.W₁ + U_R.card := Nat.add_le_add hJ₁ hJ₂
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    omega
  · exact ⟨cB⟩

/-- When `w.b'` does not fit inside `w.K_star`, `w.a'.length - 1 ≤ Z.card + H₀.edgeSet.ncard`. -/
lemma fitBdryL3_notfit_implies_s_le_ZH₀ (w : FitBdryL3)
    (hs_pos : 1 ≤ w.a'.length)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin w.N)) :
    w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
  set H₀ := deleteVertsEdges w.H Z
  by_contra hlt; push Not at hlt
  rw [← edgeFinset_card_eq_ncard_fbm H₀] at hlt
  obtain ⟨cB⟩ := fitBdryL3_red_gives_blue w Z H₀.edgeFinset hs_pos (by omega)
  set R := redGraph_fbm w.G w.Ks₁ w.H Z H₀.edgeFinset
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ w.Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  let J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, J_K2] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : w.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_card : w.b'.length ≤ J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [J_rem]; omega
  have hJrem_in_K : ∀ i ∈ J_rem, ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.K_star := by
    intro i hi l
    have hnotX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hnotK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hedge_in_K : ∀ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l'.succ⟩ ∈ w.K_star := fun l' => by
      have hBadj : (w.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) :=
        cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l')
      rcases gapSplit_edge_cover w.hK w.hKs₁ (X := w.X) hBadj.1 with
        ⟨K, hK1, h0, hl⟩ | ⟨h0, hl⟩ | ⟨K, hK2, h0, hl⟩ | hX | hH
      · exact absurd (Or.inl ⟨hBadj.1, K, hK1, h0, hl⟩) hBadj.2
      · exact ⟨h0, hl⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK2, l', h0, hl⟩) hnotK2
      · rcases hX with h0 | hl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, hl⟩) hnotX
      · by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l'.succ⟩ ∈ Z
        · exact absurd (Or.inr (Or.inl ⟨hH, hZ⟩)) hBadj.2
        · push Not at hZ
          have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := ⟨hH, hZ.1, hZ.2⟩
          exact absurd (Or.inr (Or.inr ⟨hH, mem_edgeFinset.mpr hH0⟩)) hBadj.2
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
    · exact (hedge_in_K ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩).1
    · exact (hedge_in_K l').2
  have hsum_K : (∑ i ∈ J_rem, (w.b[i] + 1)) ≤ w.K_star.card := by
    let V_i : Fin w.b.length → Finset (Fin w.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
    have hd : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have hcard_eq : ∀ i ∈ J_rem, (V_i i).card = w.b[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) :=
        fun _ _ h => eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : J_rem.biUnion V_i ⊆ w.K_star := Finset.biUnion_subset.mpr fun i hi x hx => by
      rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩; exact hJrem_in_K i hi l
    calc ∑ i ∈ J_rem, (w.b[i] + 1) = ∑ i ∈ J_rem, (V_i i).card := Finset.sum_congr rfl fun i hi => (hcard_eq i hi).symm
      _ = (J_rem.biUnion V_i).card := (Finset.card_biUnion hd).symm
      _ ≤ w.K_star.card := Finset.card_le_card hsub
  have hdrop := drop_tail_sum_le_sum_subset w.hb.2.2 J_rem
  have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
  have hsub_sum : w.b'.sum ≤ (w.b.drop (w.b.length - J_rem.card)).sum := by
    have hle : w.b.length - J_rem.card ≤ w.W₂ + w.X.card := by omega
    have hsplit : w.b.drop (w.b.length - J_rem.card) =
        (w.b.drop (w.b.length - J_rem.card)).take ((w.W₂ + w.X.card) - (w.b.length - J_rem.card)) ++
        (w.b.drop (w.b.length - J_rem.card)).drop ((w.W₂ + w.X.card) - (w.b.length - J_rem.card)) :=
      (List.take_append_drop ..).symm
    have hdd : (w.b.drop (w.b.length - J_rem.card)).drop ((w.W₂ + w.X.card) - (w.b.length - J_rem.card)) = w.b' := by
      rw [List.drop_drop, Nat.add_sub_cancel' hle]; rfl
    rw [hsplit, hdd, List.sum_append]; exact Nat.le_add_left ..
  have hex_eq : excessSum w.b' + w.b'.length = w.b'.sum := by
    by_cases h0 : w.b'.length = 0
    · have hnil : w.b' = [] := List.eq_nil_of_length_eq_zero h0
      rw [hnil]; simp [excessSum]
    · have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by omega)
      have h1 : (∑ i : Fin w.b'.length, w.b'[i]) = (∑ i : Fin w.b'.length, (w.b'[i] - 1)) + w.b'.length := by
        have h2 : ∑ i : Fin w.b'.length, w.b'[i] = ∑ i : Fin w.b'.length, ((w.b'[i] - 1) + 1) :=
          Finset.sum_congr rfl fun i _ => by have := isValidSeq_pos hb'_v i; omega
        rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have h3 : ∑ i : Fin w.b'.length, w.b'[i] = w.b'.sum := by rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem ..
      have h4 : ∑ i : Fin w.b'.length, (w.b'[i] - 1) = excessSum w.b' := by
        unfold excessSum; rw [← List.sum_ofFn]
      omega
  have hsum_add : ∑ i ∈ J_rem, (w.b[i] + 1) = (∑ i ∈ J_rem, w.b[i]) + J_rem.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Effective excess contribution of star `i` in `J_K`: when its center lies in `K_star ∩ Z_B`,
the `H`-edges leaving `K_star` are absorbed by `hhit_le_z` via `peel_deg_gt_1_layers`, so only
the leaves inside `K_star` remain uncancelled. -/
noncomputable def effExcessL3 (w : FitBdryL3) {G' : SimpleGraph (Fin w.N)}
    (cB : (starForestL w.b).Copy G') (Z_B : Finset (Fin w.N)) (i : Fin w.b.length) : ℕ :=
  if cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B then
    (Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).card
  else w.b[i] - 1

lemma fitBdryL3_blue_star_bound (w : FitBdryL3)
    (Z Z_R Z_B : Finset (Fin w.N)) (S_e S_b E_bdry : Finset (Sym2 (Fin w.N)))
    (hH₀_deg : ∀ v : Fin w.N, (deleteVertsEdges w.H Z).degree v ≤ 1)
    (hZB_eq : Z_B = Z \ Z_R)
    (hE_bdry_eq : E_bdry = (deleteVertsEdges w.H Z).edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e))
    (hSb_sub_Se : S_b ⊆ S_e) (hSb_sub : S_b ⊆ E_bdry)
    (cB : (starForestL w.b).Copy (w.G \ redGraph_fbm w.G w.Ks₁ w.H Z_R S_e))
    (J_rem J_K J_ZB : Finset (Fin w.b.length))
    (hJK_def : J_K = J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
      (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star)))
    (hJZB_def : J_ZB = (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B))
    (hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e) :
    2 * J_K.card + 2 * J_ZB.card + ∑ i ∈ J_K, effExcessL3 w cB Z_B i ≤
      w.K_star.card + (E_bdry.card - S_b.card) + 2 * Z_B.card := by
  set H₀ := deleteVertsEdges w.H Z
  let V_K : Fin w.b.length → Finset (Fin w.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let E_b_i : Fin w.b.length → Finset (Sym2 (Fin w.N)) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩))) ∩ (E_bdry \ S_b)
  let V_ZB : Fin w.b.length → Finset (Fin w.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ Z_B
  have hJK_per : ∀ i ∈ J_K, 2 + effExcessL3 w cB Z_B i ≤ (V_K i).card + (E_b_i i).card + 2 * (V_ZB i).card := by
    intro i hi
    rw [hJK_def] at hi
    have hi_rem := (Finset.mem_filter.mp hi).1
    have hcase := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    have hedge_inj : Function.Injective (fun l : Fin w.b[i] => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) := by
      intro l₁ l₂ heq
      dsimp only at heq
      have hmem : cB ⟨i, l₁.succ⟩ ∈ s(cB ⟨i, 0⟩, cB ⟨i, l₂.succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_right ..
      rcases Sym2.mem_iff.mp hmem with h0 | h1
      · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cB.injective h0)).2) (Fin.succ_ne_zero _)
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h1)).2)
    by_cases hcK : cB ⟨i, 0⟩ ∈ w.K_star
    · let L_K := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
      let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ Z_B)
      let L_b := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z_B)
      have hLcov : w.b[i] ≤ L_K.card + L_ZB.card + L_b.card := by
        have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_K ∪ L_ZB ∪ L_b := by
          intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_K, L_ZB, L_b]; tauto
        calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
          _ ≤ (L_K ∪ L_ZB ∪ L_b).card := Finset.card_le_card hsub
          _ ≤ (L_K ∪ L_ZB).card + L_b.card := Finset.card_union_le ..
          _ ≤ L_K.card + L_ZB.card + L_b.card := Nat.add_le_add_right (Finset.card_union_le ..) _
      have hLK_le : L_K.card + 1 ≤ (V_K i).card := by
        have hsub : insert (cB ⟨i, 0⟩) (L_K.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
        have hnotm : cB ⟨i, 0⟩ ∉ L_K.image (fun l => cB ⟨i, l.succ⟩) := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
      have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
        have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
      by_cases hcZB : cB ⟨i, 0⟩ ∈ Z_B
      · have hVZB_pos : 1 ≤ (V_ZB i).card := Finset.card_pos.mpr ⟨cB ⟨i, 0⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcZB⟩⟩
        have heff : effExcessL3 w cB Z_B i = L_K.card := by
          dsimp only [effExcessL3, L_K]; rw [if_pos ⟨hcK, hcZB⟩]
        omega
      · have heff : effExcessL3 w cB Z_B i = w.b[i] - 1 := by
          dsimp only [effExcessL3]; rw [if_neg (fun h => hcZB h.2)]
        have hLb_le : L_b.card ≤ (E_b_i i).card := by
          have hsub : L_b.image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) ⊆ E_b_i i := fun e he => by
            rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
            have ⟨hnotK, hnotZBl⟩ := (Finset.mem_filter.mp hl).2
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l (fun h => hnotK h.2)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hcZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZBl (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, 0⟩, hcK, Sym2.mem_mk_left ..⟩⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hedge_inj] at hc; exact hc
        have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
        omega
    · rcases hcase with hK | ⟨hc_notZB, l_K, hlK⟩
      · exact absurd hK hcK
      · have heff : effExcessL3 w cB Z_B i = w.b[i] - 1 := by
          dsimp only [effExcessL3]; rw [if_neg (fun h => hcK h.1)]
        have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
        have hVK_pos : 1 ≤ (V_K i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK⟩⟩
        let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ Z_B)
        let L_H0 := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ Z_B)
        have hLcov : w.b[i] ≤ L_ZB.card + L_H0.card := by
          have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_ZB ∪ L_H0 := by
            intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_ZB, L_H0]; tauto
          calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
            _ ≤ (L_ZB ∪ L_H0).card := Finset.card_le_card hsub
            _ ≤ L_ZB.card + L_H0.card := Finset.card_union_le ..
        have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
          have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
        have hLH0_le1 : L_H0.card ≤ 1 := by
          have hsub : L_H0.image (fun l => cB ⟨i, l.succ⟩) ⊆ H₀.neighborFinset (cB ⟨i, 0⟩) := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            obtain ⟨hH, h0nR, hlnR, _⟩ := hedge_H i hi_rem l (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => (Finset.mem_filter.mp hl).2 (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            exact (mem_neighborFinset ..).mpr ⟨hH, h0nZ, hlnZ⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, H₀.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hH₀_deg (cB ⟨i, 0⟩))
        by_cases hlK_ZB : cB ⟨i, l_K.succ⟩ ∈ Z_B
        · have hVZB_pos : 1 ≤ (V_ZB i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK_ZB⟩⟩
          omega
        · have hEb_pos : 1 ≤ (E_b_i i).card := by
            refine Finset.card_pos.mpr ⟨s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩), Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l_K, Finset.mem_univ _, rfl⟩, ?_⟩⟩
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l_K (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l_K.succ⟩ ∉ Z := fun h => hlK_ZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l_K.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, l_K.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
            exact Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩
          omega
  have hsum_VK : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_Eb : ∑ i ∈ J_K, (E_b_i i).card ≤ E_bdry.card - S_b.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint E_b_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (E_b_i i₁) (E_b_i i₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      have hm : cB ⟨i₁, 0⟩ ∈ s(cB ⟨i₂, 0⟩, cB ⟨i₂, l₂.succ⟩) := by rw [heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact hne (congrArg Sigma.fst (cB.injective h))
    rw [← Finset.card_biUnion hd]
    have hle : (J_K.biUnion E_b_i).card ≤ (E_bdry \ S_b).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hs := Finset.card_sdiff_add_card_eq_card hSb_sub
    omega
  have hd_K_ZB : Disjoint J_K J_ZB := by
    rw [hJZB_def]; exact Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hsum_VZB : J_ZB.card + ∑ i ∈ J_K, (V_ZB i).card ≤ Z_B.card := by
    have hd : ((J_K ∪ J_ZB : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint V_ZB := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_ZB i₁) (V_ZB i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have h1 : J_ZB.card ≤ ∑ i ∈ J_ZB, (V_ZB i).card := by
      calc J_ZB.card = ∑ _ ∈ J_ZB, 1 := by simp
        _ ≤ ∑ i ∈ J_ZB, (V_ZB i).card := Finset.sum_le_sum (fun i hi => by
            rw [hJZB_def] at hi
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.card_pos.mpr ⟨cB ⟨i, l⟩, Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
    have h2 : ∑ i ∈ J_K ∪ J_ZB, (V_ZB i).card ≤ Z_B.card := by
      rw [← Finset.card_biUnion hd]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    rw [Finset.sum_union hd_K_ZB] at h2; omega
  have h1 : ∑ i ∈ J_K, (2 + effExcessL3 w cB Z_B i) = 2 * J_K.card + ∑ i ∈ J_K, effExcessL3 w cB Z_B i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ J_K, (2 + effExcessL3 w cB Z_B i) ≤
      (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
    calc ∑ i ∈ J_K, (2 + effExcessL3 w cB Z_B i)
        ≤ ∑ i ∈ J_K, ((V_K i).card + (E_b_i i).card + 2 * (V_ZB i).card) := Finset.sum_le_sum hJK_per
      _ = (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

set_option maxHeartbeats 400000 in
private lemma fitBdryL3_hit_ZB_KZ_le_z {N D : ℕ} {H G' : SimpleGraph (Fin N)}
    {b : List ℕ} (cB : (starForestL b).Copy G')
    (K_star Z Z_B : Finset (Fin N)) (z : ℕ → ℕ)
    (hZB_sub : Z_B ⊆ Z)
    (J_ZB J_KZ : Finset (Fin b.length)) (hd : Disjoint J_ZB J_KZ)
    (hZB_adj : ∀ i ∈ J_ZB, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
    (hZB_hit : ∀ i ∈ J_ZB, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z_B)
    (hKZ_adj : ∀ i ∈ J_KZ, ∀ l : Fin b[i], cB ⟨i, l.succ⟩ ∉ K_star → H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
    (hKZ_hit : ∀ i ∈ J_KZ, cB ⟨i, 0⟩ ∈ Z_B)
    (hhit_le_z : ∀ (b' : List ℕ) (G : SimpleGraph (Fin N)) (cB' : (starForestL b').Copy G)
      (J : Finset (Fin b'.length)),
      (∀ i ∈ J, ∀ l : Fin b'[i], H.Adj (cB' ⟨i, 0⟩) (cB' ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b'[i] + 1), cB' ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b'[i])).card ≤ z h) :
    ∀ h ∈ Finset.Icc 2 D,
      (J_ZB.filter (fun i => h ≤ b[i])).card +
      (J_KZ.filter (fun i => h ≤ (Finset.univ.filter (fun l : Fin b[i] => cB ⟨i, l.succ⟩ ∉ K_star)).card)).card ≤ z h := by
  let L_out : ∀ i : Fin b.length, Finset (Fin b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin b[i] => cB ⟨i, l.succ⟩ ∉ K_star)
  let deg_H : Fin b.length → ℕ := fun i =>
    if i ∈ J_ZB then b[i] else if i ∈ J_KZ then (L_out i).card else 0
  let b_H : List ℕ := List.ofFn deg_H
  have hbH_len : b_H.length = b.length := List.length_ofFn
  have hbH_get : ∀ i : Fin b_H.length, b_H[i.val] = deg_H (i.cast hbH_len) := fun i => List.getElem_ofFn ..
  let mapIdx : ∀ (i : Fin b_H.length), Fin (b_H[i] + 1) → Fin (b[i.cast hbH_len] + 1) := fun i j =>
    let i₀ : Fin b.length := i.cast hbH_len
    if hj0 : j.val = 0 then 0
    else
      have hlt : j.val - 1 < deg_H i₀ := by
        have hjlt : j.val < b_H[i.val] + 1 := j.isLt
        rw [hbH_get i] at hjlt; dsimp only [i₀]; omega
      if hZB : i₀ ∈ J_ZB then
        Fin.succ ⟨j.val - 1, by simpa [deg_H, hZB, i₀] using hlt⟩
      else if hKZ : i₀ ∈ J_KZ then
        ((L_out i₀).equivFin.symm ⟨j.val - 1, by simpa [deg_H, hZB, hKZ] using hlt⟩).val.succ
      else
        False.elim (by simp [deg_H, hZB, hKZ] at hlt)
  have hmapIdx_inj : ∀ i, Function.Injective (mapIdx i) := fun i j₁ j₂ heq => by
    let i₀ : Fin b.length := i.cast hbH_len
    by_cases hZB : i₀ ∈ J_ZB
    · by_cases hj1 : j₁.val = 0 <;> by_cases hj2 : j₂.val = 0
      · exact Fin.ext (by omega)
      · simp only [mapIdx, hj1, hj2, ↓reduceDIte] at heq
        rw [dif_pos hZB] at heq
        exact absurd heq.symm (Fin.succ_ne_zero _)
      · simp only [mapIdx, hj1, hj2, ↓reduceDIte] at heq
        rw [dif_pos hZB] at heq
        exact absurd heq (Fin.succ_ne_zero _)
      · simp only [mapIdx, hj1, hj2, ↓reduceDIte] at heq
        rw [dif_pos hZB, dif_pos hZB] at heq
        have h := Fin.succ_injective _ heq
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · by_cases hKZ : i₀ ∈ J_KZ
      · by_cases hj1 : j₁.val = 0 <;> by_cases hj2 : j₂.val = 0
        · exact Fin.ext (by omega)
        · simp only [mapIdx, hj1, hj2, ↓reduceDIte] at heq
          rw [dif_neg hZB, dif_pos hKZ] at heq
          exact absurd heq.symm (Fin.succ_ne_zero _)
        · simp only [mapIdx, hj1, hj2, ↓reduceDIte] at heq
          rw [dif_neg hZB, dif_pos hKZ] at heq
          exact absurd heq (Fin.succ_ne_zero _)
        · simp only [mapIdx, hj1, hj2, ↓reduceDIte] at heq
          rw [dif_neg hZB, dif_pos hKZ, dif_neg hZB, dif_pos hKZ] at heq
          have h := Fin.succ_injective _ heq
          have h' : (L_out i₀).equivFin.symm ⟨j₁.val - 1, _⟩ =
              (L_out i₀).equivFin.symm ⟨j₂.val - 1, _⟩ := Subtype.ext h
          have h'' := (L_out i₀).equivFin.symm.injective h'
          exact Fin.ext (by have := congrArg Fin.val h''; dsimp at this; omega)
      · have h0 : b_H[i] = 0 := by change b_H[i.val] = _; rw [hbH_get i]; simp [deg_H, i₀, hZB, hKZ]
        have h1 : j₁.val < 1 := by have := j₁.isLt; omega
        have h2 : j₂.val < 1 := by have := j₂.isLt; omega
        exact Fin.ext (by omega)
  let mapV : (Σ i : Fin b_H.length, Fin (b_H[i] + 1)) → Fin N := fun p =>
    cB ⟨p.1.cast hbH_len, mapIdx p.1 p.2⟩
  have hmapV_inj : Function.Injective mapV := by
    intro p₁ p₂ heq
    rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    have hc := cB.injective heq
    have hi_eq : i₁ = i₂ := Fin.cast_injective hbH_len (congrArg Sigma.fst hc)
    subst hi_eq
    have hj_eq : mapIdx i₁ j₁ = mapIdx i₁ j₂ := eq_of_heq (Sigma.ext_iff.mp hc).2
    exact Sigma.ext rfl (heq_of_eq (hmapIdx_inj i₁ hj_eq))
  let cB_H : (starForestL b_H).Copy (⊤ : SimpleGraph (Fin N)) :=
    ⟨⟨mapV, fun h => hmapV_inj.ne h.ne⟩, hmapV_inj⟩
  let J_H : Finset (Fin b_H.length) :=
    (J_ZB ∪ J_KZ).map (Fin.castOrderIso hbH_len.symm).toEmbedding
  have hJH_adj : ∀ i ∈ J_H, ∀ l : Fin b_H[i], H.Adj (cB_H ⟨i, 0⟩) (cB_H ⟨i, l.succ⟩) := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨i₀, hi₀, rfl⟩
    set i' := (Fin.castOrderIso hbH_len.symm).toEmbedding i₀
    intro l
    have hcast : i'.cast hbH_len = i₀ := Fin.ext rfl
    change H.Adj (cB ⟨i'.cast hbH_len, mapIdx i' 0⟩) (cB ⟨i'.cast hbH_len, mapIdx i' l.succ⟩)
    have hm0 : mapIdx i' 0 = 0 := by simp [mapIdx]
    rw [hm0]
    rcases Finset.mem_union.mp hi₀ with hZB | hKZ
    · have hZB' : i'.cast hbH_len ∈ J_ZB := hcast.symm ▸ hZB
      have hbi : b_H[i'] = b[i'.cast hbH_len] := by
        change b_H[i'.val] = _; rw [hbH_get i']; simp [deg_H, hZB']
      have hml : mapIdx i' l.succ = Fin.succ ⟨l.val, by have := l.isLt; omega⟩ := by
        simp [mapIdx, hZB']
      rw [hml]
      exact hZB_adj (i'.cast hbH_len) hZB' ⟨l.val, by have := l.isLt; omega⟩
    · have hnotZB : i₀ ∉ J_ZB := Finset.disjoint_right.mp hd hKZ
      have hnotZB' : i'.cast hbH_len ∉ J_ZB := hcast.symm ▸ hnotZB
      have hKZ' : i'.cast hbH_len ∈ J_KZ := hcast.symm ▸ hKZ
      have hbi : b_H[i'] = (L_out (i'.cast hbH_len)).card := by
        change b_H[i'.val] = _; rw [hbH_get i']; simp [deg_H, hnotZB', hKZ']
      have hml : mapIdx i' l.succ = ((L_out (i'.cast hbH_len)).equivFin.symm
          ⟨l.val, by have := l.isLt; omega⟩).val.succ := by
        simp [mapIdx, hnotZB', hKZ']
      rw [hml]
      have hmem_out := ((L_out (i'.cast hbH_len)).equivFin.symm
        ⟨l.val, by have := l.isLt; omega⟩).2
      have hnotK : cB ⟨i'.cast hbH_len, ((L_out (i'.cast hbH_len)).equivFin.symm _).val.succ⟩ ∉ K_star :=
        (Finset.mem_filter.mp hmem_out).2
      exact hKZ_adj (i'.cast hbH_len) hKZ' _ hnotK
  have hJH_hit : ∀ i ∈ J_H, ∃ l : Fin (b_H[i] + 1), cB_H ⟨i, l⟩ ∈ Z := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨i₀, hi₀, rfl⟩
    set i' := (Fin.castOrderIso hbH_len.symm).toEmbedding i₀
    have hcast : i'.cast hbH_len = i₀ := Fin.ext rfl
    rcases Finset.mem_union.mp hi₀ with hZB | hKZ
    · obtain ⟨l, hl⟩ := hZB_hit i₀ hZB
      have hZB' : i'.cast hbH_len ∈ J_ZB := hcast.symm ▸ hZB
      have hlen_eq : b_H[i'] = b[i₀] := by
        change b_H[i'.val] = _; rw [hbH_get i', hcast]; simp [deg_H, hZB]
      refine ⟨⟨l.val, by have := l.isLt; omega⟩, ?_⟩
      change cB ⟨i'.cast hbH_len, mapIdx i' ⟨l.val, _⟩⟩ ∈ Z
      have hml : cB ⟨i'.cast hbH_len, mapIdx i' ⟨l.val, by have := l.isLt; omega⟩⟩ = cB ⟨i₀, l⟩ := by
        congr 1
        refine Sigma.ext hcast (heq_of_eq ?_)
        by_cases hl0 : l.val = 0
        · simp only [mapIdx, hl0, ↓reduceDIte]
          exact Fin.ext (by simp [hl0])
        · simp only [mapIdx, hl0, hZB', ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
      rw [hml]; exact hZB_sub hl
    · refine ⟨0, ?_⟩
      change cB ⟨i'.cast hbH_len, mapIdx i' 0⟩ ∈ Z
      have hm0 : mapIdx i' 0 = 0 := by simp [mapIdx]
      rw [hm0]
      have h0 : cB ⟨i'.cast hbH_len, 0⟩ = cB ⟨i₀, 0⟩ := by congr 1
      rw [h0]; exact hZB_sub (hKZ_hit i₀ hKZ)
  intro h hh
  have hle := hhit_le_z b_H ⊤ cB_H J_H hJH_adj hJH_hit h hh
  have hd_filt : Disjoint (J_ZB.filter (fun i => h ≤ b[i])) (J_KZ.filter (fun i => h ≤ (L_out i).card)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset ..)
      (Finset.disjoint_of_subset_right (Finset.filter_subset ..) hd)
  have hcard_eq : (J_H.filter (fun i => h ≤ b_H[i])).card =
      (J_ZB.filter (fun i => h ≤ b[i])).card + (J_KZ.filter (fun i => h ≤ (L_out i).card)).card := by
    rw [← Finset.card_union_of_disjoint hd_filt]
    refine Finset.card_bij (fun i _ => i.cast hbH_len) (fun i hi => ?_)
      (fun _ _ _ _ heq => Fin.cast_injective hbH_len heq) (fun i₀ hi₀ => ?_)
    · rcases Finset.mem_filter.mp hi with ⟨hiH, hbi⟩
      rcases Finset.mem_map.mp hiH with ⟨i₀, hi₀, rfl⟩
      have hcast : ((Fin.castOrderIso hbH_len.symm).toEmbedding i₀).cast hbH_len = i₀ := Fin.ext rfl
      change h ≤ b_H[((Fin.castOrderIso hbH_len.symm).toEmbedding i₀).val] at hbi
      rw [hbH_get, hcast] at hbi; rw [hcast]
      rcases Finset.mem_union.mp hi₀ with hZB | hKZ
      · simp only [deg_H, hZB, ↓reduceIte] at hbi
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZB, hbi⟩)
      · have hnotZB : i₀ ∉ J_ZB := Finset.disjoint_right.mp hd hKZ
        simp only [deg_H, hnotZB, hKZ, ↓reduceIte] at hbi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hKZ, hbi⟩)
    · refine ⟨(Fin.castOrderIso hbH_len.symm).toEmbedding i₀, ?_, Fin.ext rfl⟩
      have hcast : ((Fin.castOrderIso hbH_len.symm).toEmbedding i₀).cast hbH_len = i₀ := Fin.ext rfl
      rcases Finset.mem_union.mp hi₀ with hZB | hKZ
      · rcases Finset.mem_filter.mp hZB with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i₀, Finset.mem_union_left _ h1, rfl⟩, ?_⟩
        change h ≤ b_H[((Fin.castOrderIso hbH_len.symm).toEmbedding i₀).val]
        rw [hbH_get, hcast]; simp only [deg_H, h1, ↓reduceIte]; exact h2
      · rcases Finset.mem_filter.mp hKZ with ⟨h1, h2⟩
        have hnotZB : i₀ ∉ J_ZB := Finset.disjoint_right.mp hd h1
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i₀, Finset.mem_union_right _ h1, rfl⟩, ?_⟩
        change h ≤ b_H[((Fin.castOrderIso hbH_len.symm).toEmbedding i₀).val]
        rw [hbH_get, hcast]; simp only [deg_H, hnotZB, h1, ↓reduceIte]; exact h2
  dsimp only [L_out] at hcard_eq
  omega

set_option maxHeartbeats 400000 in
/-- **Blue-Side Accounting (`b_Z = 0` unconditionally for all `4 ≤ D` and all `b_star`)**:
using `hhit_le_z` on the vertex-disjoint `H`-substars of `J_ZB ∪ J_KZ`, all `H`-edges leaving `K_star`
from `Z_B ∩ K_star` are cancelled directly against `z h`, yielding a sharp bound with no `b_Z` term. -/
lemma fitBdryL3_blue_accounting (w : FitBdryL3)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 w.D)
    (Z : Finset (Fin w.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin w.N, (deleteVertsEdges w.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin w.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 w.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (hs_pos : 1 ≤ w.a'.length)
    (hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard) :
    2 * (w.a'.length + w.b'.length - 1) + (∑ h ∈ T_fb, (countGe w.b' h - z h)) ≤
      2 * w.w_star + 1 + 2 * ((deleteVertsEdges w.H Z).edgeSet.ncard + Z.card) := by
  have hKcard := w.hK_card
  set s := w.a'.length
  set H₀ := deleteVertsEdges w.H Z
  set Ks₂ := (w.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set E_bdry := H₀.edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e)
  set E_int := H₀.edgeFinset \ E_bdry
  have hE_part : E_int.card + E_bdry.card = H₀.edgeSet.ncard := by
    rw [← edgeFinset_card_eq_ncard_fbm H₀]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  obtain ⟨Z_R, hZR_sub, hZR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (s - 1) Z.card)
  have hrem1 : min (s - 1 - Z_R.card) E_int.card ≤ E_int.card := Nat.min_le_right ..
  obtain ⟨S_int, hSint_sub, hSint_card⟩ := Finset.exists_subset_card_eq hrem1
  have hrem2 : s - 1 - Z_R.card - S_int.card ≤ E_bdry.card := by omega
  obtain ⟨S_b, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq hrem2
  have hd_S : Disjoint S_int S_b := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (hSint_sub h1)).2 (hSb_sub h2)
  set S_e := S_int ∪ S_b
  have hSe_card : S_e.card = S_int.card + S_b.card := Finset.card_union_of_disjoint hd_S
  have htot_R : Z_R.card + S_e.card = s - 1 := by omega
  obtain ⟨cB⟩ := fitBdryL3_red_gives_blue w Z_R S_e hs_pos (le_of_eq htot_R)
  set R := redGraph_fbm w.G w.Ks₁ w.H Z_R S_e
  set Z_B := Z \ Z_R
  have hZB_card : Z_B.card + Z_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hZR_sub
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : w.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hblen : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    omega
  have hedge_H_of_not_inK : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e := by
    intro i hi l hnotK
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ w.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hHadj : w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff w.G w.Ks _ _).mpr ⟨hadj.1, fun K hKm hK2 => ?_⟩,
        hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hK2)
      · by_cases hK1 : K ∈ w.Ks₁
        · exact hadj.2 (Or.inl ⟨hadj.1, K, hK1, hK2.1, hK2.2⟩)
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    exact ⟨hHadj, fun h0 => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inl h0⟩)),
      fun hl => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inr hl⟩)),
      fun hs => hadj.2 (Or.inr (Or.inr ⟨hHadj, hs⟩))⟩
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
    (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star))
  set J_ZB := (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B)
  set J_good := (J_rem \ J_K) \ J_ZB
  have hd_K_ZB : Disjoint J_K J_ZB :=
    Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hd_KZB_g : Disjoint (J_K ∪ J_ZB) J_good := by
    rw [Finset.disjoint_left]; intro i hi hg
    have hg1 := Finset.mem_sdiff.mp hg
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact (Finset.mem_sdiff.mp hg1.1).2 h1
    · exact hg1.2 h2
  have hpart_rem : J_rem = J_K ∪ J_ZB ∪ J_good := by
    have h1 : J_K ⊆ J_rem := Finset.filter_subset ..
    have h2 : J_ZB ⊆ J_rem \ J_K := Finset.filter_subset ..
    ext i; constructor
    · intro hi
      by_cases hK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hK)
      · by_cases hZB : i ∈ J_ZB
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hZB)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, hK⟩, hZB⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with h12 | hg
      · rcases Finset.mem_union.mp h12 with hK | hZB
        · exact h1 hK
        · exact (Finset.mem_sdiff.mp (h2 hZB)).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1
  have hrem_card : J_rem.card = J_K.card + J_ZB.card + J_good.card := by
    rw [hpart_rem, Finset.card_union_of_disjoint hd_KZB_g, Finset.card_union_of_disjoint hd_K_ZB]
  have hJgood_edge : ∀ i ∈ J_good, w.b[i] = 1 ∧
      ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
    intro i hi
    have hi_rem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hnotJK := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotJZB := (Finset.mem_sdiff.mp hi).2
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inl h⟩)
    have hnotZB : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ Z_B := fun l hl =>
      hnotJZB (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hnotJK⟩, l, hl⟩)
    have hl_notK : ∀ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∉ w.K_star := fun l hl =>
      hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inr ⟨hnotZB 0, l, hl⟩⟩)
    have hedge : ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
      intro l
      obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H_of_not_inK i hi_rem l (fun h => hc_notK h.1)
      have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hnotZB 0 (Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
      have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZB l.succ (Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
      have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
      have hnotHits : ¬ ∃ x ∈ w.K_star, x ∈ s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) := by
        rintro ⟨x, hxK, hxe⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hc_notK hxK
        · exact hl_notK l hxK
      have hmem_Eint : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hH0, fun hm => hnotHits (Finset.mem_filter.mp hm).2⟩
      exact Finset.mem_sdiff.mpr ⟨hmem_Eint, fun hm => hnSe (Finset.mem_union_left _ hm)⟩
    have hb1 : w.b[i] = 1 := by
      have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      have hdeg1 : w.b[i] ≤ H₀.degree (cB ⟨i, 0⟩) := by
        rw [← H₀.card_neighborFinset_eq_degree]
        have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
          fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        calc w.b[i] = ((Finset.univ : Finset (Fin w.b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (H₀.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (mem_edgeFinset.mp
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hedge l)).1).1))
      have := hH₀_deg (cB ⟨i, 0⟩); omega
    exact ⟨hb1, hedge⟩
  have hJgood_card : J_good.card ≤ E_int.card - S_int.card := by
    let l0 : ∀ i : Fin w.b.length, Fin w.b[i] := fun i => ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩
    let f : Fin w.b.length → Sym2 (Fin w.N) := fun i => s(cB ⟨i, 0⟩, cB ⟨i, (l0 i).succ⟩)
    have hle : J_good.card ≤ (E_int \ S_int).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hJgood_edge i hi).2 (l0 i))
        (fun i₁ _ i₂ _ heq => ?_)
      have hmem : cB ⟨i₁, 0⟩ ∈ f i₂ := by rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg Sigma.fst (cB.injective h)
    have hs := Finset.card_sdiff_add_card_eq_card hSint_sub
    omega
  set J_KZ := J_K.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)
  set J_K0 := J_K \ J_KZ
  let L_out : ∀ i : Fin w.b.length, Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star)
  let L_in : ∀ i : Fin w.b.length, Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
  have hL_part : ∀ i : Fin w.b.length, (L_in i).card + (L_out i).card = w.b[i] := fun i => by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (L_in i))
    have heq : (Finset.univ : Finset (Fin w.b[i])) \ L_in i = L_out i := by
      ext l; simp [L_in, L_out]
    rw [heq, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hJZB_KZ_layer : ∀ h ∈ Finset.Icc 2 w.D,
      (J_ZB.filter (fun i => h ≤ w.b[i])).card + (J_KZ.filter (fun i => h ≤ (L_out i).card)).card ≤ z h :=
    fitBdryL3_hit_ZB_KZ_le_z cB w.K_star Z Z_B z Finset.sdiff_subset J_ZB J_KZ
      (Finset.disjoint_of_subset_right (Finset.filter_subset ..) hd_K_ZB.symm)
      (fun i hi l => by
        have hi1 := (Finset.mem_filter.mp hi).1
        have hi_rem := (Finset.mem_sdiff.mp hi1).1
        have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
          (Finset.mem_sdiff.mp hi1).2 (Finset.mem_filter.mpr ⟨hi_rem, Or.inl hK⟩)
        exact (hedge_H_of_not_inK i hi_rem l (fun h' => hc_notK h'.1)).1)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi l hnotK =>
        (hedge_H_of_not_inK i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1 l (fun h' => hnotK h'.2)).1)
      (fun i hi => (Finset.mem_filter.mp hi).2.2)
      hhit_le_z
  have hST_le_JK : ∑ h ∈ T_fb, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, effExcessL3 w cB Z_B i := by
    have hper : ∀ h ∈ T_fb, countGe w.b' h - z h ≤
        (J_K0.filter (fun i => h ≤ w.b[i])).card +
        (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])).card := fun h hh => by
      have hh2 := (Finset.mem_Icc.mp (hT_sub hh)).1
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [FitBdryL3.b']
        exact countGe_drop_le_filter_card (w.W₂ + w.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          (J_K0.filter (fun i => h ≤ w.b[i])) ∪
          (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])) ∪
          (J_KZ.filter (fun i => h ≤ (L_out i).card)) ∪
          (J_ZB.filter (fun i => h ≤ w.b[i])) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        rw [hpart_rem] at hi_rem
        rcases Finset.mem_union.mp hi_rem with h1 | hg
        · rcases Finset.mem_union.mp h1 with hK | hZB
          · by_cases hKZ : i ∈ J_KZ
            · by_cases hlt : (L_out i).card < h
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hKZ, hlt, hbi⟩)))
              · exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hKZ, by omega⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hK, hKZ⟩, hbi⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZB, hbi⟩)
        · have := (hJgood_edge i hg).1; omega
      have hle_u := le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le ..)
          (Nat.add_le_add_right (le_trans (Finset.card_union_le ..)
            (Nat.add_le_add_right (Finset.card_union_le ..) _)) _))
      have hzb := hJZB_KZ_layer h (hT_sub hh)
      omega
    have hsum1 : ∑ h ∈ T_fb, (J_K0.filter (fun i => h ≤ w.b[i])).card ≤ ∑ i ∈ J_K0, (w.b[i] - 1) :=
      sum_filter_le_sum_sub_one w.hb w.D J_K0 T_fb hT_sub
    have hsum2 : ∑ h ∈ T_fb, (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])).card ≤
        ∑ i ∈ J_KZ, (L_in i).card := by
      calc ∑ h ∈ T_fb, (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])).card
          = ∑ h ∈ T_fb, ∑ i ∈ J_KZ, if (L_out i).card < h ∧ h ≤ w.b[i] then 1 else 0 :=
              Finset.sum_congr rfl fun h _ => Finset.card_filter ..
        _ = ∑ i ∈ J_KZ, ∑ h ∈ T_fb, if (L_out i).card < h ∧ h ≤ w.b[i] then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ i ∈ J_KZ, (T_fb.filter (fun h => (L_out i).card < h ∧ h ≤ w.b[i])).card :=
              Finset.sum_congr rfl fun i _ => (Finset.card_filter ..).symm
        _ ≤ ∑ i ∈ J_KZ, (L_in i).card := Finset.sum_le_sum fun i _ => by
              have hsub : T_fb.filter (fun h => (L_out i).card < h ∧ h ≤ w.b[i]) ⊆
                  Finset.Icc ((L_out i).card + 1) w.b[i] := fun h hh => by
                have := (Finset.mem_filter.mp hh).2; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
              have hc := Finset.card_le_card hsub
              rw [Nat.card_Icc] at hc
              have hp := hL_part i; omega
    have hJK_split : ∑ i ∈ J_K, effExcessL3 w cB Z_B i =
        (∑ i ∈ J_K0, (w.b[i] - 1)) + ∑ i ∈ J_KZ, (L_in i).card := by
      have hsub_KZ : J_KZ ⊆ J_K := Finset.filter_subset ..
      rw [← Finset.sum_sdiff hsub_KZ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hnotKZ := (Finset.mem_sdiff.mp hi).2
        have hnot : ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B) := fun h =>
          hnotKZ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h⟩)
        dsimp only [effExcessL3]; rw [if_neg hnot]
      · refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [effExcessL3, L_in]; rw [if_pos (Finset.mem_filter.mp hi).2]
    have htot := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib] at htot
    omega
  have hstar_bd := fitBdryL3_blue_star_bound w Z Z_R Z_B S_e S_b E_bdry hH₀_deg rfl rfl
    Finset.subset_union_right hSb_sub cB J_rem J_K J_ZB rfl rfl hedge_H_of_not_inK
  clear hJZB_KZ_layer hJgood_edge hedge_H_of_not_inK hH₀_deg hhit_le_z
  omega

/-- **`fitBdryL3_U_bound`**: when `2 * s + excessSum w.a' ≤ w.K_star.card`,
`∀ h ≥ 2, countGe w.b' h ≤ (2 * (w.w_star + 1 - s) - excessSum w.a') + tauAB w.H 0 (h - 1)`. -/
lemma fitBdryL3_U_bound (w : FitBdryL3)
    (hs_pos : 1 ≤ w.a'.length)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe w.b' h ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + tauAB w.H 0 (h - 1) := by
  set s := w.a'.length
  set E_a := excessSum w.a'
  set k_U := 2 * (w.w_star + 1 - s) - E_a
  have hKcard := w.hK_card
  have hk_le : k_U ≤ w.K_star.card := by dsimp only [k_U, s, E_a] at *; omega
  obtain ⟨U, hUK, hUcard⟩ := Finset.exists_subset_card_eq hk_le
  let R₀ : SimpleGraph (Fin w.N) := {
    Adj := fun u v => w.G.Adj u v ∧ u ∈ w.K_star \ U ∧ v ∈ w.K_star \ U
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
  }
  let R : SimpleGraph (Fin w.N) := {
    Adj := fun u v => (w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v
    symm := ⟨fun _ _ h => by rcases h with ⟨h1, K, hK, hu, hv⟩ | h2; exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩; exact Or.inr h2.symm⟩
    loopless := ⟨fun x h => by rcases h with ⟨h1, _⟩ | h2; exact w.G.loopless.irrefl x h1; exact R₀.loopless.irrefl x h2⟩
  }
  have hR_le : R ≤ w.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin w.N) := {
        Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [J_K, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, j, h0, hj⟩
      have hadj : w.G.Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) :=
        hR_le (cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i j))
      exact ⟨j, hadj, K, hK, h0, hj⟩
    let J_R := Finset.univ \ J_K
    have hJR_card : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    let V_i : Fin w.a.length → Finset (Fin w.N) := fun i =>
      (Finset.univ : Finset (Fin (w.a[i] + 1))).image (fun j => cR ⟨i, j⟩)
    have hV_sub : J_R.biUnion V_i ⊆ w.K_star \ U := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
      · let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, _, hl⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_R : Set (Fin w.a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cR.injective heq)).symm
    have hV_card : ∀ i ∈ J_R, (V_i i).card = w.a[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.a[i] + 1) => cR ⟨i, j⟩) := fun _ _ heq =>
        eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i ∈ J_R, (w.a[i] + 1) ≤ (w.K_star \ U).card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    have hdrop := drop_tail_sum_le_sum_subset w.ha.2.2 J_R
    have hsub_sum : w.a'.sum ≤ (w.a.drop (w.a.length - J_R.card)).sum := by
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      have hle : w.a.length - J_R.card ≤ w.W₁ := by omega
      have hsplit : w.a.drop (w.a.length - J_R.card) =
          (w.a.drop (w.a.length - J_R.card)).take (w.W₁ - (w.a.length - J_R.card)) ++
          (w.a.drop (w.a.length - J_R.card)).drop (w.W₁ - (w.a.length - J_R.card)) :=
        (List.take_append_drop ..).symm
      have hdd : (w.a.drop (w.a.length - J_R.card)).drop (w.W₁ - (w.a.length - J_R.card)) = w.a' := by
        rw [List.drop_drop, Nat.add_sub_cancel' hle]; rfl
      rw [hsplit, hdd, List.sum_append]; exact Nat.le_add_left ..
    have ha'_sum : w.a'.sum = s + E_a := by
      have h1 : w.a'.sum = ∑ r : Fin w.a'.length, w.a'[r] := by
        conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
        rw [List.sum_ofFn]; rfl
      rw [h1]
      have h2 : ∑ r : Fin w.a'.length, w.a'[r] = ∑ r : Fin w.a'.length, (1 + (w.a'[r] - 1)) :=
        Finset.sum_congr rfl fun r _ => by
          have hpos : 0 < w.a'[r] := w.ha.2.1 _ (List.mem_of_mem_drop (List.getElem_mem r.isLt))
          omega
      rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rfl
    have hsum_add : ∑ i ∈ J_R, (w.a[i] + 1) = (∑ i ∈ J_R, w.a[i]) + J_R.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hUK
    dsimp only [k_U, s, E_a] at hUcard hsum_le hsum_add hdrop hsub_sum ha'_sum hcard_sdiff hKcard hJR_card ⊢
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  set Ks₂ := (w.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : w.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hblen : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    omega
  have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
    dsimp only [FitBdryL3.b']
    exact countGe_drop_le_filter_card (w.W₂ + w.X.card) h J_rem
      (by have hblen : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
      w.hb.2.2
  let J_U := (J_rem.filter (fun i => h ≤ w.b[i])).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ U)
  let J_H := (J_rem.filter (fun i => h ≤ w.b[i])) \ J_U
  have hJU_le : J_U.card ≤ k_U := by
    rw [← hUcard]
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB U)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hJH_le : J_H.card ≤ tauAB w.H 0 (h - 1) := by
    have hsub_H : ∀ i ∈ J_H, ∀ l : Fin w.b[i], w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      intro i hi l
      have hi_rem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      have hnotU : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ U := fun l' hm =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, l', hm⟩)
      have hnotu := (Finset.mem_sdiff.mp hi_rem).2
      have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ w.X := fun l' hm =>
        hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
      have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
        fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
      refine ⟨(delIntEdgesList_adj_iff w.G w.Ks _ _).mpr ⟨hadj.1, fun K hKm hK2 => ?_⟩,
        hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · rw [hKe] at hK2
        exact hadj.2 (Or.inr ⟨hadj.1, Finset.mem_sdiff.mpr ⟨hK2.1, hnotU 0⟩, Finset.mem_sdiff.mpr ⟨hK2.2, hnotU l.succ⟩⟩)
      · by_cases hK1 : K ∈ w.Ks₁
        · exact hadj.2 (Or.inl ⟨hadj.1, K, hK1, hK2.1, hK2.2⟩)
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    have hdeg_ge : ∀ i ∈ J_H, h ≤ w.b[i] := fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    obtain ⟨U_tau, ⟨R_tau, _, hR_deg, hB_deg⟩, hU_tau_card⟩ := exists_min_tauAB w.H 0 (h - 1)
    have hhit : ∀ i ∈ J_H, ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U_tau := fun i hi => by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin w.b[i])).image (fun j => cB ⟨i, j.succ⟩) ⊆
          (deleteVertsEdges w.H U_tau \ R_tau).neighborFinset (cB ⟨i, 0⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        rw [mem_neighborFinset]
        refine ⟨⟨hsub_H i hi j, hall 0, hall j.succ⟩, fun hR => ?_⟩
        have hdeg0 := hR_deg (cB ⟨i, 0⟩)
        have hpos : 0 < R_tau.degree (cB ⟨i, 0⟩) := by
          rw [← R_tau.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hR⟩
        omega
      have hc := Finset.card_le_card hsub
      have hinj_l : Function.Injective (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj_l,
        Finset.card_univ, Fintype.card_fin, (deleteVertsEdges w.H U_tau \ R_tau).card_neighborFinset_eq_degree] at hc
      have hdegB := hB_deg (cB ⟨i, 0⟩); have hbi := hdeg_ge i hi; omega
    have hle_U : J_H.card ≤ U_tau.card := by
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB U_tau)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit i hi⟩
    omega
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ U) (J_rem.filter (fun i => h ≤ w.b[i])))
  dsimp only [J_H, J_U, k_U] at hpart hJU_le hJH_le ⊢
  omega

/-- **Unified Gap 3 FitBdry Master Closure from `s - 1 ≤ Z.card + e(H₀)`** (with optional
per-layer bonus `extra h` absorbed by `e_min - W`):
works for ALL `4 ≤ D`, ALL `b_star`, and `W + ∑ extra ≤ e_min`. -/
theorem fitBdryL3_master_of_le_ZH0 (w : FitBdryL3)
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (hD4 : 4 ≤ w.D)
    (he_tot : w.D * Δ + e_min + w.H.edgeSet.ncard ≤ w.G.edgeSet.ncard)
    (hs_pos : 1 ≤ w.a'.length)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hW1 : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 w.D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)))
    (extra : ℕ → ℕ)
    (hW_extra : W + ∑ h ∈ Finset.Icc 2 w.D \ T_fb, extra h ≤ e_min)
    (hU_fb : ∀ h ∈ Finset.Icc 2 w.D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB w.H α β + extra h)
    (Z : Finset (Fin w.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin w.N, (deleteVertsEdges w.H Z).degree v ≤ 1)
    (he_peel : (∑ h ∈ Finset.Icc 2 w.D, z h) + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard ≤
      w.H.edgeSet.ncard)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 w.D, ∀ α β : ℕ,
      α + β = h - 1 → (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB w.H α β ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin w.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ j : Fin l[i], w.H.Adj (c ⟨i, 0⟩) (c ⟨i, j.succ⟩)) →
      (∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 w.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h)
    (hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard) :
    (∑ h ∈ Finset.Icc 1 w.D, layerW F h) + W ≤ w.G.edgeSet.ncard := by
  have hmain_peel :=
    fitBdryL3_blue_accounting w T_fb hT_sub Z z hH₀_deg hhit_le_z hs_pos hs_le_ZH₀
  set S_T := ∑ h ∈ T_fb, (countGe w.b' h - z h)
  have hT_per : ∀ h ∈ T_fb, 2 * layerW F h ≤ 2 * Δ + 2 * z h + (countGe w.b' h - z h) := fun h hh => by
    have hWh := hT_fb h hh
    have hU := fitBdryL3_U_bound w hs_pos hfit (Finset.mem_Icc.mp (hT_sub hh)).1
    have htau := htau_le_z h (hT_sub hh) 0 (h - 1) (by omega) (Or.inl rfl)
    omega
  have hU_per : ∀ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h ≤ 2 * Δ + 2 * z h + 2 * extra h := fun h hh => by
    rcases hU_fb h hh with ⟨α, β, hsum, hzo, hle⟩
    have htau := htau_le_z h (Finset.mem_sdiff.mp hh).1 α β hsum hzo
    omega
  have hsum_Icc2 : ∑ h ∈ Finset.Icc 2 w.D, 2 * layerW F h =
      (∑ h ∈ T_fb, 2 * layerW F h) + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * layerW F h) hT_sub; omega
  have hsum_z2 : ∑ h ∈ Finset.Icc 2 w.D, 2 * z h =
      (∑ h ∈ T_fb, 2 * z h) + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * z h) hT_sub; omega
  have hsum_2T : ∑ h ∈ T_fb, 2 * layerW F h ≤
      2 * T_fb.card * Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by
    calc ∑ h ∈ T_fb, 2 * layerW F h
        ≤ ∑ h ∈ T_fb, (2 * Δ + 2 * z h + (countGe w.b' h - z h)) := Finset.sum_le_sum hT_per
      _ = (∑ _ ∈ T_fb, 2 * Δ) + (∑ h ∈ T_fb, 2 * z h) + S_T := by
          simp only [Finset.sum_add_distrib, S_T]
      _ = 2 * T_fb.card * Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hsum_2U : ∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h ≤
      2 * (Finset.Icc 2 w.D \ T_fb).card * Δ + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) +
      2 * ∑ h ∈ Finset.Icc 2 w.D \ T_fb, extra h := by
    calc ∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h
        ≤ ∑ h ∈ Finset.Icc 2 w.D \ T_fb, (2 * Δ + 2 * z h + 2 * extra h) := Finset.sum_le_sum hU_per
      _ = (∑ _ ∈ Finset.Icc 2 w.D \ T_fb, 2 * Δ) + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) +
          ∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * extra h := by simp only [Finset.sum_add_distrib]
      _ = 2 * (Finset.Icc 2 w.D \ T_fb).card * Δ + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) +
          2 * ∑ h ∈ Finset.Icc 2 w.D \ T_fb, extra h := by
          rw [Finset.sum_const, smul_eq_mul, Finset.mul_sum]; ring
  have hcard_TU : T_fb.card + (Finset.Icc 2 w.D \ T_fb).card = w.D - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT_sub; rw [Nat.card_Icc] at this; omega
  have hsum_1D : ∑ h ∈ Finset.Icc 1 w.D, 2 * layerW F h =
      2 * layerW F 1 + ∑ h ∈ Finset.Icc 2 w.D, 2 * layerW F h := by
    have h1 : Finset.Icc 1 w.D = insert 1 (Finset.Icc 2 w.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h2sum_eq : ∑ h ∈ Finset.Icc 1 w.D, 2 * layerW F h = 2 * ∑ h ∈ Finset.Icc 1 w.D, layerW F h :=
    (Finset.mul_sum ..).symm
  have h2z_eq : ∑ h ∈ Finset.Icc 2 w.D, 2 * z h = 2 * ∑ h ∈ Finset.Icc 2 w.D, z h :=
    (Finset.mul_sum ..).symm
  have hD_Δ : 2 * Δ + 2 * T_fb.card * Δ + 2 * (Finset.Icc 2 w.D \ T_fb).card * Δ =
      2 * (w.D * Δ) := by
    have : 1 + T_fb.card + (Finset.Icc 2 w.D \ T_fb).card = w.D := by omega
    calc 2 * Δ + 2 * T_fb.card * Δ + 2 * (Finset.Icc 2 w.D \ T_fb).card * Δ
        = 2 * ((1 + T_fb.card + (Finset.Icc 2 w.D \ T_fb).card) * Δ) := by ring
      _ = 2 * (w.D * Δ) := by rw [this]
  clear hT_per hU_per hH₀_deg htau_le_z hhit_le_z hT_fb hU_fb
  omega

/-- **Unified Gap 3 One-Fits Master Closure (`fitBdryL3_master_oneFit_close`)**:
works unconditionally for ALL `4 ≤ D`, ALL `b_star`, and ZERO bonus (`W ≤ e_min`) thanks to the
`b_Z = 0` upgrade in `fitBdryL3_blue_accounting`! -/
theorem fitBdryL3_master_oneFit_close (w : FitBdryL3)
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (hD4 : 4 ≤ w.D) (hW_le : W ≤ e_min)
    (he_tot : w.D * Δ + e_min + w.H.edgeSet.ncard ≤ w.G.edgeSet.ncard)
    (hdegH : ∀ v : Fin w.N, w.H.degree v ≤ w.D - 1)
    (hs_pos : 1 ≤ w.a'.length)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hW1 : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 w.D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)))
    (hU_fb : ∀ h ∈ Finset.Icc 2 w.D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB w.H α β) :
    (∑ h ∈ Finset.Icc 1 w.D, layerW F h) + W ≤ w.G.edgeSet.ncard := by
  obtain ⟨Z, z, hH₀_deg, _hZ_ge2, he_peel, htau_le_z, hhit_le_z⟩ :=
    peel_deg_gt_1_layers (by omega : 2 ≤ w.D) w.H hdegH
  exact fitBdryL3_master_of_le_ZH0 w F Δ W e_min hD4 he_tot hs_pos hfit hW1
    T_fb hT_sub hT_fb (fun _ => 0) (by simpa using hW_le)
    (fun h hh => by rcases hU_fb h hh with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by omega⟩)
    Z z hH₀_deg (by omega) htau_le_z hhit_le_z
    (fitBdryL3_notfit_implies_s_le_ZH₀ w hs_pos hb_notfit Z)

/-- `BothFit` Blue vertex-budget bound: whenever `Z.card + e(H₀) < w.a'.length - 1` and
`w.a'.length ≤ w.w_star`, coloring `Ks₁ ∪ H ∪ U_R` Red (with `U_R ⊆ K_star` of size
`w.a'.length - 1 - (Z.card + e(H₀))`) forces `w.b'` into `K_star \ U_R`, giving
`2 * w.b'.length + excessSum w.b' + w.a'.length ≤ w.K_star.card + 1 + Z.card + e(H₀)`. -/
lemma fitBdryL3_bothFit_edge_bound (w : FitBdryL3)
    (hs_pos : 1 ≤ w.a'.length) (hs_le : w.a'.length ≤ w.w_star)
    (Z : Finset (Fin w.N))
    (hlt : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.a'.length - 1) :
    2 * w.b'.length + excessSum w.b' + w.a'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
  set H₀ := deleteVertsEdges w.H Z
  set k_R := (w.a'.length - 1) - (Z.card + H₀.edgeSet.ncard)
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); dsimp only [FitBdryL3.w_star]; omega
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (show k_R ≤ w.K_star.card by omega)
  let R : SimpleGraph (Fin w.N) := {
    Adj := fun u v =>
      (w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (w.H.Adj u v ∧ (u ∈ Z ∨ v ∈ Z)) ∨
      (w.H.Adj u v ∧ s(u, v) ∈ H₀.edgeFinset) ∨
      (w.G.Adj u v ∧ u ∈ w.K_star ∧ v ∈ w.K_star ∧ (u ∈ U_R ∨ v ∈ U_R))
    symm := ⟨fun u v h => by
      rcases h with ⟨h1, K, hK, hu, hv⟩ | ⟨h1, hZ⟩ | ⟨h1, hE⟩ | ⟨h1, hu, hv, hU⟩
      · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨h1.symm, hZ.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, by simpa [Sym2.eq_swap] using hE⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, hv, hu, hU.symm⟩))⟩
    loopless := ⟨fun x h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact w.G.loopless.irrefl x h1
      · exact w.H.loopless.irrefl x h1
      · exact w.H.loopless.irrefl x h1
      · exact w.G.loopless.irrefl x h1⟩
  }
  have hR_le : R ≤ w.G := fun u v h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (delIntEdgesList_adj_iff w.G w.Ks u v).mp h1.1 |>.1
    · exact (delIntEdgesList_adj_iff w.G w.Ks u v).mp h1.1 |>.1
    · exact h1
  have hnoR : ¬ Nonempty ((starForestL w.a).Copy R) := by
    intro ⟨cR⟩
    let pickV : Sym2 (Fin w.N) → Fin w.N := fun e => e.out.1
    have hpick_mem : ∀ e : Sym2 (Fin w.N), pickV e ∈ e := fun e => Sym2.out_fst_mem e
    let Z_all : Finset (Fin w.N) := Z ∪ H₀.edgeFinset.image pickV ∪ U_R
    have hZall_card : Z_all.card ≤ Z.card + H₀.edgeFinset.card + U_R.card := by
      have h1 := Finset.card_union_le (Z ∪ H₀.edgeFinset.image pickV) U_R
      have h2 := Finset.card_union_le Z (H₀.edgeFinset.image pickV)
      have h3 := Finset.card_image_le (f := pickV) (s := H₀.edgeFinset)
      dsimp only [Z_all]; omega
    let J_K1 := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_Z := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z_all)
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆ J_K1 ∪ J_Z := by
      intro i _
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l0 : Fin w.a[i] := ⟨0, hpos⟩
      have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
      rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, hZ⟩ | ⟨_, hE⟩ | ⟨_, _, _, hU⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · rcases hZ with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0,
            Finset.mem_union_left _ (Finset.mem_union_left _ h0)⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ,
            Finset.mem_union_left _ (Finset.mem_union_left _ hl)⟩)
      · have hmem_pick := hpick_mem s(cR ⟨i, 0⟩, cR ⟨i, l0.succ⟩)
        have hmemU : pickV s(cR ⟨i, 0⟩, cR ⟨i, l0.succ⟩) ∈ Z_all :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hE, rfl⟩))
        rcases Sym2.mem_iff.mp hmem_pick with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0 ▸ hmemU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl ▸ hmemU⟩)
      · rcases hU with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, Finset.mem_union_right _ hl⟩)
    have hJK1 : J_K1.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin w.N) := {
        Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [J_K1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      exact ⟨l, hR_le (cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)),
        K, hK, h0, hl⟩
    have hJZ : J_Z.card ≤ Z_all.card := stars_touching_le_card cR Z_all
    have hcard_u : w.a.length ≤ J_K1.card + J_Z.card := by
      have h1 := Finset.card_le_card hcov
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have := Finset.card_union_le J_K1 J_Z
      omega
    have he_card := edgeFinset_card_eq_ncard_fbm H₀
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ w.Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  let J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, J_K2] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    exact ⟨l, (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1,
      K, hK, h0, hl⟩
  have hJrem_card : w.b'.length ≤ J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [J_rem]; omega
  have hJrem_in_KU : ∀ i ∈ J_rem, ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.K_star \ U_R := by
    intro i hi l
    have hnotX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hnotK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hedge : ∀ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ w.K_star \ U_R ∧ cB ⟨i, l'.succ⟩ ∈ w.K_star \ U_R := fun l' => by
      have hBadj : (w.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) :=
        cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l')
      rcases gapSplit_edge_cover w.hK w.hKs₁ (X := w.X) hBadj.1 with
        ⟨K, hK1, h0, hl⟩ | ⟨h0, hl⟩ | ⟨K, hK2, h0, hl⟩ | hX | hH
      · exact absurd (Or.inl ⟨hBadj.1, K, hK1, h0, hl⟩) hBadj.2
      · refine ⟨Finset.mem_sdiff.mpr ⟨h0, fun hu => hBadj.2 (Or.inr (Or.inr (Or.inr ⟨hBadj.1, h0, hl, Or.inl hu⟩)))⟩,
          Finset.mem_sdiff.mpr ⟨hl, fun hv => hBadj.2 (Or.inr (Or.inr (Or.inr ⟨hBadj.1, h0, hl, Or.inr hv⟩)))⟩⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK2, l', h0, hl⟩) hnotK2
      · rcases hX with h0 | hl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, hl⟩) hnotX
      · by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l'.succ⟩ ∈ Z
        · exact absurd (Or.inr (Or.inl ⟨hH, hZ⟩)) hBadj.2
        · push Not at hZ
          have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := ⟨hH, hZ.1, hZ.2⟩
          exact absurd (Or.inr (Or.inr (Or.inl ⟨hH, mem_edgeFinset.mpr hH0⟩))) hBadj.2
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
    · exact (hedge ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩).1
    · exact (hedge l').2
  have hsum_le : ∑ i ∈ J_rem, (w.b[i] + 1) ≤ (w.K_star \ U_R).card := by
    let V_i : Fin w.b.length → Finset (Fin w.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
    have hV_disj : Set.PairwiseDisjoint (J_rem : Set (Fin w.b.length)) V_i := by
      intro i₁ _ i₂ _ hne
      change Disjoint (V_i i₁) (V_i i₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨l₂, _, heq⟩
      exact hne (Sigma.ext_iff.mp (cB.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_rem, (V_i i).card = w.b[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) :=
        fun l₁ l₂ heq => eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hbi_sub : J_rem.biUnion V_i ⊆ w.K_star \ U_R := by
      intro y hy; rcases Finset.mem_biUnion.mp hy with ⟨i, hi, hyi⟩
      rcases Finset.mem_image.mp hyi with ⟨l, _, rfl⟩
      exact hJrem_in_KU i hi l
    have hc := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc
    exact hc
  have hdrop := drop_tail_sum_le_sum_subset w.hb.2.2 J_rem
  have hsub_sum : w.b'.sum ≤ (w.b.drop (w.b.length - J_rem.card)).sum := by
    have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    have hle : w.b.length - J_rem.card ≤ w.W₂ + w.X.card := by omega
    have hsplit : w.b.drop (w.b.length - J_rem.card) =
        (w.b.drop (w.b.length - J_rem.card)).take (w.W₂ + w.X.card - (w.b.length - J_rem.card)) ++
        (w.b.drop (w.b.length - J_rem.card)).drop (w.W₂ + w.X.card - (w.b.length - J_rem.card)) :=
      (List.take_append_drop ..).symm
    have hdd : (w.b.drop (w.b.length - J_rem.card)).drop (w.W₂ + w.X.card - (w.b.length - J_rem.card)) = w.b' := by
      rw [List.drop_drop, Nat.add_sub_cancel' hle]; rfl
    rw [hsplit, hdd, List.sum_append]; exact Nat.le_add_left ..
  have hb'_sum : w.b'.sum = w.b'.length + excessSum w.b' := by
    have h1 : w.b'.sum = ∑ r : Fin w.b'.length, w.b'[r] := by
      conv_lhs => rw [← List.ofFn_getElem (xs := w.b')]
      rw [List.sum_ofFn]; rfl
    rw [h1]
    have h2 : ∑ r : Fin w.b'.length, w.b'[r] = ∑ r : Fin w.b'.length, (1 + (w.b'[r] - 1)) :=
      Finset.sum_congr rfl fun r _ => by
        have hpos : 0 < w.b'[r] := w.hb.2.1 _ (List.mem_of_mem_drop (List.getElem_mem r.isLt))
        omega
    rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rfl
  have hsum_add : ∑ i ∈ J_rem, (w.b[i] + 1) = (∑ i ∈ J_rem, w.b[i]) + J_rem.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hUR_sub
  omega

/-- **Max-Cut Upper-Layer Bound (`fitBdryL3_maxcut_bound`)**: for every `h ∈ Icc 2 w.D` with
`w.D < 2 * h` (e.g. `h = 3, 4` when `D = 4`, and `h = D` for all `D`),
`countGe w.b' h ≤ (w.w_star + 1 - w.a'.length) + w.b_star / (2 * h - w.D) + tauAB w.H 0 (h - 1)`. -/
theorem fitBdryL3_maxcut_bound (w : FitBdryL3) (hD : 3 ≤ w.D)
    (hs_pos : 1 ≤ w.a'.length) (hs_le : w.a'.length ≤ w.w_star)
    {h : ℕ} (hh2 : 2 ≤ h) (h2h : w.D < 2 * h)
    (hGdeg : ∀ v ∈ w.K_star, w.G.degree v ≤ w.D) :
    countGe w.b' h ≤
      (w.w_star + 1 - w.a'.length) + w.b_star / (2 * h - w.D) + tauAB w.H 0 (h - 1) := by
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); dsimp only [FitBdryL3.w_star]; omega
  -- 1. Max-cut `(A, B)` of `w.K_star` with `B.card ≤ A.card`.
  let cutVal : Finset (Fin w.N) → ℕ := fun S =>
    ∑ v ∈ S, ((w.K_star \ S).filter (fun u => w.G.Adj v u)).card
  have hcut_symm : ∀ S ⊆ w.K_star, cutVal (w.K_star \ S) = cutVal S := fun S hS => by
    dsimp only [cutVal]
    rw [Finset.sdiff_sdiff_eq_self hS]
    have h1 : ∀ P Q : Finset (Fin w.N),
        ∑ v ∈ P, (Q.filter (fun u => w.G.Adj v u)).card =
        ((P ×ˢ Q).filter (fun p => w.G.Adj p.1 p.2)).card := fun P Q => by
      calc ∑ v ∈ P, (Q.filter (fun u => w.G.Adj v u)).card
          = ∑ v ∈ P, ((Q.filter (fun u => w.G.Adj v u)).image (fun u => (v, u))).card :=
              Finset.sum_congr rfl fun v _ =>
                (Finset.card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2)).symm
        _ = (P.biUnion (fun v => (Q.filter (fun u => w.G.Adj v u)).image (fun u => (v, u)))).card :=
              (Finset.card_biUnion fun v₁ _ v₂ _ hne => by
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro p hp1 hp2
                rcases Finset.mem_image.mp hp1 with ⟨u₁, _, rfl⟩
                rcases Finset.mem_image.mp hp2 with ⟨u₂, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm).symm
        _ = ((P ×ˢ Q).filter (fun p => w.G.Adj p.1 p.2)).card := by
              congr 1; ext ⟨v, u⟩
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
              constructor
              · rintro ⟨v', hv', u', ⟨hu', hadj⟩, rfl, rfl⟩; exact ⟨⟨hv', hu'⟩, hadj⟩
              · rintro ⟨⟨hv, hu⟩, hadj⟩; exact ⟨v, hv, u, ⟨hu, hadj⟩, rfl, rfl⟩
    rw [h1, h1]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p₁ _ p₂ _ heq => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ :=
    Finset.exists_max_image w.K_star.powerset cutVal ⟨∅, Finset.empty_mem_powerset _⟩
  have hS₀_sub : S₀ ⊆ w.K_star := Finset.mem_powerset.mp hS₀_mem
  have hcut_max_deg : ∀ S ⊆ w.K_star, (∀ T ⊆ w.K_star, cutVal T ≤ cutVal S) →
      ∀ v ∈ S, (S.filter (fun u => w.G.Adj v u)).card ≤
        ((w.K_star \ S).filter (fun u => w.G.Adj v u)).card := by
    intro S hS hmax v hv
    set S' := S.erase v
    have hS'_sub : S' ⊆ w.K_star := Subset.trans (Finset.erase_subset v S) hS
    have hle := hmax S' hS'_sub
    have hKS' : w.K_star \ S' = insert v (w.K_star \ S) := by
      ext x; simp only [S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hxv : x = v
      · subst hxv; simp [hS hv, hv]
      · simp [hxv]
    have hv_notKS : v ∉ w.K_star \ S := fun h => (Finset.mem_sdiff.mp h).2 hv
    have hcutS : cutVal S = ((w.K_star \ S).filter (fun u => w.G.Adj v u)).card +
        ∑ x ∈ S', ((w.K_star \ S).filter (fun u => w.G.Adj x u)).card := by
      dsimp only [cutVal]; exact (Finset.add_sum_erase S _ hv).symm
    have hcutS' : cutVal S' = (∑ x ∈ S', ((w.K_star \ S).filter (fun u => w.G.Adj x u)).card) +
        (S'.filter (fun x => w.G.Adj x v)).card := by
      dsimp only [cutVal]
      have hterm : ∀ x ∈ S', ((w.K_star \ S').filter (fun u => w.G.Adj x u)).card =
          ((w.K_star \ S).filter (fun u => w.G.Adj x u)).card + if w.G.Adj x v then 1 else 0 := fun x _ => by
        rw [hKS', Finset.filter_insert]
        split_ifs with hadj
        · rw [Finset.card_insert_of_notMem (fun h => hv_notKS (Finset.mem_filter.mp h).1)]
        · omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have hS'_eq : (S'.filter (fun x => w.G.Adj x v)).card = (S.filter (fun u => w.G.Adj v u)).card := by
      congr 1; ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxS⟩, hadj⟩; exact ⟨hxS, hadj.symm⟩
      · rintro ⟨hxS, hadj⟩; exact ⟨⟨fun h => w.G.loopless.irrefl v (h ▸ hadj), hxS⟩, hadj.symm⟩
    omega
  let B : Finset (Fin w.N) := if S₀.card ≤ (w.K_star \ S₀).card then S₀ else w.K_star \ S₀
  let A : Finset (Fin w.N) := w.K_star \ B
  have hB_sub : B ⊆ w.K_star := by
    dsimp only [B]; split_ifs
    · exact hS₀_sub
    · exact Finset.sdiff_subset
  have hA_sub : A ⊆ w.K_star := Finset.sdiff_subset
  have hB_le_A : B.card ≤ A.card := by
    dsimp only [A, B]; split_ifs with h
    · exact h
    · rw [Finset.sdiff_sdiff_eq_self hS₀_sub]; omega
  have hB_le_w : B.card ≤ w.w_star := by
    have := Finset.card_sdiff_add_card_eq_card hB_sub
    dsimp only [A] at hB_le_A; omega
  have hB_max : ∀ T ⊆ w.K_star, cutVal T ≤ cutVal B := fun T hT => by
    have h1 := hS₀_max T (Finset.mem_powerset.mpr hT)
    dsimp only [B]; split_ifs
    · exact h1
    · rw [hcut_symm S₀ hS₀_sub]; exact h1
  have hA_max : ∀ T ⊆ w.K_star, cutVal T ≤ cutVal A := fun T hT => by
    have h1 := hB_max T hT
    dsimp only [A]; rw [hcut_symm B hB_sub]; exact h1
  have hdegA_le : ∀ v ∈ A, 2 * (A.filter (fun u => w.G.Adj v u)).card ≤
      (w.K_star.filter (fun u => w.G.Adj v u)).card := fun v hv => by
    have h1 := hcut_max_deg A hA_sub hA_max v hv
    have hdisj : Disjoint (A.filter (fun u => w.G.Adj v u)) ((w.K_star \ A).filter (fun u => w.G.Adj v u)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
    have hunion : A.filter (fun u => w.G.Adj v u) ∪ (w.K_star \ A).filter (fun u => w.G.Adj v u) =
        w.K_star.filter (fun u => w.G.Adj v u) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      by_cases huA : u ∈ A
      · simp [huA, hA_sub huA]
      · simp [huA]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard; omega
  have hdegB_le : ∀ v ∈ B, 2 * (B.filter (fun u => w.G.Adj v u)).card ≤
      (w.K_star.filter (fun u => w.G.Adj v u)).card := fun v hv => by
    have h1 := hcut_max_deg B hB_sub hB_max v hv
    have hdisj : Disjoint (B.filter (fun u => w.G.Adj v u)) ((w.K_star \ B).filter (fun u => w.G.Adj v u)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
    have hunion : B.filter (fun u => w.G.Adj v u) ∪ (w.K_star \ B).filter (fun u => w.G.Adj v u) =
        w.K_star.filter (fun u => w.G.Adj v u) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      by_cases huB : u ∈ B
      · simp [huB, hB_sub huB]
      · simp [huB]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard; omega
  -- 2. Trim `B` to `B' := B \ U` with `B'.card ≤ w.a'.length - 1` and `U.card ≤ w.w_star + 1 - w.a'.length`.
  set k_U := B.card - min B.card (w.a'.length - 1)
  obtain ⟨U, hUB, hUcard⟩ := Finset.exists_subset_card_eq (show k_U ≤ B.card by omega)
  set B' := B \ U
  have hB'_card : B'.card ≤ w.a'.length - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hUB; dsimp only [B', k_U] at *; omega
  -- 3. Color `Ks₁` and `E(A, B')` Red → NO Red `w.a` → obtain Blue `cB`.
  let R : SimpleGraph (Fin w.N) := {
    Adj := fun u v =>
      (w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (w.G.Adj u v ∧ ((u ∈ A ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A)))
    symm := ⟨fun u v h => by
      rcases h with ⟨h1, K, hK, hu, hv⟩ | ⟨h1, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
      · exact Or.inr ⟨h1.symm, Or.inr ⟨hv, hu⟩⟩
      · exact Or.inr ⟨h1.symm, Or.inl ⟨hv, hu⟩⟩⟩
    loopless := ⟨fun x h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact w.G.loopless.irrefl x h1
      · exact w.G.loopless.irrefl x h1⟩
  }
  have hR_le : R ≤ w.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ Nonempty ((starForestL w.a).Copy R) := by
    intro ⟨cR⟩
    let J_K1 := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_B' := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ B')
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆ J_K1 ∪ J_B' := by
      intro i _
      let l0 : Fin w.a[i] := ⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩
      rcases cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0) with
        ⟨_, K, hK, h0, hl⟩ | ⟨_, ⟨_, hl⟩ | ⟨h0, _⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
    have hJK1 : J_K1.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin w.N) := {
        Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [J_K1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      exact ⟨l, hR_le (cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)),
        K, hK, h0, hl⟩
    have hJB' : J_B'.card ≤ B'.card := stars_touching_le_card cR B'
    have h1 := Finset.card_le_card hcov
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le J_K1 J_B'
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  -- 4. Filter `w.b'` `h`-stars into `J_U`, `J_mix` (center ∈ K_star), and `J_H` (center ∉ K_star).
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ w.Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    exact ⟨l, (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1,
      K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le J_X J_K2
    have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    dsimp only [J_rem]; omega
  have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
    dsimp only [FitBdryL3.b']
    exact countGe_drop_le_filter_card (w.W₂ + w.X.card) h J_rem
      (by have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
      w.hb.2.2
  set J_all := J_rem.filter (fun i => h ≤ w.b[i])
  set J_U := J_all.filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ U)
  set J_noU := J_all \ J_U
  set J_mix := J_noU.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_H := J_noU \ J_mix
  have hJU_le : J_U.card ≤ w.w_star + 1 - w.a'.length := by
    have h1 : J_U.card ≤ U.card := by
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB U)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    omega
  have hJmix_le : J_mix.card ≤ w.b_star / (2 * h - w.D) := by
    have hper : ∀ i ∈ J_mix, 2 * h - w.D ≤ (delIntEdgesList w.G w.Ks).degree (cB ⟨i, 0⟩) := by
      intro i hi
      have hi_noU := (Finset.mem_filter.mp hi).1
      have hi_K := (Finset.mem_filter.mp hi).2
      have hi_all := (Finset.mem_sdiff.mp hi_noU).1
      have hi_rem := (Finset.mem_filter.mp hi_all).1
      have hbi : h ≤ w.b[i] := (Finset.mem_filter.mp hi_all).2
      have hnotU : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ U := fun l hm =>
        (Finset.mem_sdiff.mp hi_noU).2 (Finset.mem_filter.mpr ⟨hi_all, l, hm⟩)
      have hnotu := (Finset.mem_sdiff.mp hi_rem).2
      have hnotX : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ w.X := fun l hm =>
        hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hm⟩))
      have hnotK2 : ∀ K ∈ w.Ks₂, ∀ l : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) :=
        fun K hK l h' => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h'⟩))
      set v := cB ⟨i, 0⟩
      let L_in := (Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∈ w.K_star)
      let L_out := (Finset.univ : Finset (Fin w.b[i])) \ L_in
      have hinj_l : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      have hLout_le : L_out.card ≤ (delIntEdgesList w.G w.Ks).degree v := by
        rw [← (delIntEdgesList w.G w.Ks).card_neighborFinset_eq_degree]
        calc L_out.card = (L_out.image (fun l => cB ⟨i, l.succ⟩)).card :=
              (Finset.card_image_of_injective _ hinj_l).symm
          _ ≤ ((delIntEdgesList w.G w.Ks).neighborFinset v).card := Finset.card_le_card fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
              rw [mem_neighborFinset]
              have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := fun hK =>
                (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
              have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
              rcases gapSplit_edge_cover w.hK w.hKs₁ (X := w.X) hBadj.1 with
                ⟨K, hK1, h0, hl'⟩ | ⟨_, hl'⟩ | ⟨K, hK2, h0, hl'⟩ | hX | hH
              · exact absurd (Or.inl ⟨hBadj.1, K, hK1, h0, hl'⟩) hBadj.2
              · exact absurd hl' hnotK
              · exact absurd ⟨h0, hl'⟩ (hnotK2 K hK2 l)
              · rcases hX with h0 | hl'
                · exact absurd h0 (hnotX 0)
                · exact absurd hl' (hnotX l.succ)
              · exact hH.1
      have h2Lin_le : 2 * L_in.card ≤ (w.K_star.filter (fun u => w.G.Adj v u)).card := by
        by_cases hvA : v ∈ A
        · refine le_trans (Nat.mul_le_mul_left 2 ?_) (hdegA_le v hvA)
          calc L_in.card = (L_in.image (fun l => cB ⟨i, l.succ⟩)).card :=
                (Finset.card_image_of_injective _ hinj_l).symm
            _ ≤ (A.filter (fun u => w.G.Adj v u)).card := Finset.card_le_card fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
                have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
                have hyK : cB ⟨i, l.succ⟩ ∈ w.K_star := (Finset.mem_filter.mp hl).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyK, fun hyB => ?_⟩, hBadj.1⟩
                have hyB' : cB ⟨i, l.succ⟩ ∈ B' := Finset.mem_sdiff.mpr ⟨hyB, hnotU l.succ⟩
                exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inl ⟨hvA, hyB'⟩⟩)
        · have hvB : v ∈ B := by
            by_contra hnotB; exact hvA (Finset.mem_sdiff.mpr ⟨hi_K, hnotB⟩)
          have hvB' : v ∈ B' := Finset.mem_sdiff.mpr ⟨hvB, hnotU 0⟩
          refine le_trans (Nat.mul_le_mul_left 2 ?_) (hdegB_le v hvB)
          calc L_in.card = (L_in.image (fun l => cB ⟨i, l.succ⟩)).card :=
                (Finset.card_image_of_injective _ hinj_l).symm
            _ ≤ (B.filter (fun u => w.G.Adj v u)).card := Finset.card_le_card fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
                have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
                have hyK : cB ⟨i, l.succ⟩ ∈ w.K_star := (Finset.mem_filter.mp hl).2
                refine Finset.mem_filter.mpr ⟨?_, hBadj.1⟩
                by_contra hnotB
                have hyA : cB ⟨i, l.succ⟩ ∈ A := Finset.mem_sdiff.mpr ⟨hyK, hnotB⟩
                exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inr ⟨hvB', hyA⟩⟩)
      have hdeg_split : (w.K_star.filter (fun u => w.G.Adj v u)).card +
          (delIntEdgesList w.G w.Ks).degree v ≤ w.D := by
        have hdisj : Disjoint (w.K_star.filter (fun u => w.G.Adj v u))
            ((delIntEdgesList w.G w.Ks).neighborFinset v) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          have huK := (Finset.mem_filter.mp hu1).1
          have hadj := (mem_neighborFinset ..).mp hu2
          exact ((delIntEdgesList_adj_iff w.G w.Ks v u).mp hadj).2 w.K_star w.hK ⟨hi_K, huK⟩
        have hsub : w.K_star.filter (fun u => w.G.Adj v u) ∪
            (delIntEdgesList w.G w.Ks).neighborFinset v ⊆ w.G.neighborFinset v := by
          intro u hu; rw [mem_neighborFinset]
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact ((delIntEdgesList_adj_iff w.G w.Ks v u).mp ((mem_neighborFinset ..).mp h2)).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, (delIntEdgesList w.G w.Ks).card_neighborFinset_eq_degree,
          w.G.card_neighborFinset_eq_degree] at hc
        have := hGdeg v hi_K; omega
      have hLpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
        (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hLpart
      dsimp only [L_out, L_in] at hLout_le h2Lin_le hLpart
      omega
    have hmul : (2 * h - w.D) * J_mix.card ≤ w.b_star := by
      have hinj_c : Function.Injective (fun i : Fin w.b.length => cB ⟨i, 0⟩) :=
        fun _ _ heq => (Sigma.ext_iff.mp (cB.injective heq)).1
      calc (2 * h - w.D) * J_mix.card
          = ∑ _i ∈ J_mix, (2 * h - w.D) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ J_mix, (delIntEdgesList w.G w.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hper
        _ = ∑ v ∈ J_mix.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList w.G w.Ks).degree v := by
              rw [Finset.sum_image (fun _ _ _ _ heq => hinj_c heq)]
        _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList w.G w.Ks).degree v :=
              Finset.sum_le_sum_of_subset fun v hv => by
                rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                exact (Finset.mem_filter.mp hi).2
        _ ≤ w.b_star :=
              sum_degree_delIntEdgesList_le_bdryDef w.hK ((w.hcomp w.K_star w.hK).toSmallBdryComp_one (by omega))
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
  have hJH_le : J_H.card ≤ tauAB w.H 0 (h - 1) := by
    have hsub_H : ∀ i ∈ J_H, ∀ l : Fin w.b[i], w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      intro i hi l
      have hi_noU := (Finset.mem_sdiff.mp hi).1
      have hi_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_noU, hK⟩)
      have hi_all := (Finset.mem_sdiff.mp hi_noU).1
      have hi_rem := (Finset.mem_filter.mp hi_all).1
      have hnotu := (Finset.mem_sdiff.mp hi_rem).2
      have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ w.X := fun l' hm =>
        hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
      have hnotK2 : ∀ K ∈ w.Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
        fun K hK l' h' => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h'⟩))
      have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
      rcases gapSplit_edge_cover w.hK w.hKs₁ (X := w.X) hBadj.1 with
        ⟨K, hK1, h0, hl'⟩ | ⟨h0, _⟩ | ⟨K, hK2, h0, hl'⟩ | hX | hH
      · exact absurd (Or.inl ⟨hBadj.1, K, hK1, h0, hl'⟩) hBadj.2
      · exact absurd h0 hi_notK
      · exact absurd ⟨h0, hl'⟩ (hnotK2 K hK2 l)
      · rcases hX with h0 | hl'
        · exact absurd h0 (hnotX 0)
        · exact absurd hl' (hnotX l.succ)
      · exact hH
    have hdeg_ge : ∀ i ∈ J_H, h ≤ w.b[i] := fun i hi =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).2
    obtain ⟨U_tau, ⟨R_tau, _, hR_deg, hB_deg⟩, hU_tau_card⟩ := exists_min_tauAB w.H 0 (h - 1)
    have hhit : ∀ i ∈ J_H, ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U_tau := fun i hi => by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin w.b[i])).image (fun j => cB ⟨i, j.succ⟩) ⊆
          (deleteVertsEdges w.H U_tau \ R_tau).neighborFinset (cB ⟨i, 0⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        rw [mem_neighborFinset]
        refine ⟨⟨hsub_H i hi j, hall 0, hall j.succ⟩, fun hR => ?_⟩
        have hdeg0 := hR_deg (cB ⟨i, 0⟩)
        have hpos : 0 < R_tau.degree (cB ⟨i, 0⟩) := by
          rw [← R_tau.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hR⟩
        omega
      have hc := Finset.card_le_card hsub
      have hinj_l : Function.Injective (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj_l,
        Finset.card_univ, Fintype.card_fin, (deleteVertsEdges w.H U_tau \ R_tau).card_neighborFinset_eq_degree] at hc
      have hdegB := hB_deg (cB ⟨i, 0⟩); have hbi := hdeg_ge i hi; omega
    have hle_U : J_H.card ≤ U_tau.card := by
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB U_tau)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit i hi⟩
    omega
  have hpart1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ U) J_all)
  have hpart2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_noU)
  dsimp only [J_all, J_U, J_noU, J_mix, J_H] at hcg hJU_le hJmix_le hJH_le hpart1 hpart2 ⊢
  omega

/-- Tight `+ 3` Theorem 3.3 LP-dual inequality for ALL `4 ≤ D`:
`Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3`. -/
lemma gap3_thm33_tight {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 4 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hst : w + 2 ≤ s + t)
    (hSa : Sa + s ≤ 2 * w + 1) (hSb : Sb + t ≤ 2 * w + 1)
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) (hSb_e : Sb + s + t ≤ 2 * w + 2 + e)
    (hMa : Ma ≤ D - 2) (hMb : Mb ≤ D - 2) (hMsum : Ma + Mb ≤ D - 1) :
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3 := by
  by_cases hD5 : 5 ≤ D
  · exact gap2_thm33_tight hD5 hs ht hst hSa hSb hSa_e hSb_e hMa hMb hMsum
  · have hD4 : D = 4 := by omega
    subst D
    interval_cases Ma <;> interval_cases Mb <;> simp_all <;> omega

/-- **Gap 3 `BothFit` LP-Dual Closure (`fitBdryL3_bothFit_thm33_close`)**:
for ALL `4 ≤ w.D`, whenever both `w.a'` and `w.b'` fit inside `w.K_star`,
`Ma ≤ w.D - 2` (i.e. `∃ h ∈ Icc 1 w.D, 2 ≤ u h`), and `Mb ≤ w.D - 2` (i.e. `∃ h ∈ Icc 1 w.D, 2 ≤ v h`),
`∑ h ∈ Finset.Icc 1 w.D, layerW F h ≤ w.D * Δ + e` (and hence `+ W ≤ G.edgeSet.ncard` when `W ≤ e_const`). -/
theorem fitBdryL3_bothFit_thm33_close (w : FitBdryL3)
    (F : Finset (List ℕ × List ℕ)) (Δ e : ℕ)
    (hs_pos : 1 ≤ w.a'.length) (ht_pos : 1 ≤ w.b'.length)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hst : w.w_star + 2 ≤ w.a'.length + w.b'.length)
    (hSa_e : w.a'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + e)
    (hSb_e : w.b'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + e)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 w.D, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      layerW F h + w.w_star + 1 ≤ Δ + countGe w.a' (u h) + countGe w.b' (v h))
    (hu_ne1 : ∃ h ∈ Finset.Icc 1 w.D, 2 ≤ u h)
    (hv_ne1 : ∃ h ∈ Finset.Icc 1 w.D, 2 ≤ v h) :
    ∑ h ∈ Finset.Icc 1 w.D, layerW F h ≤ w.D * Δ + e := by
  have hD4 := w.hD
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); dsimp only [FitBdryL3.w_star]; omega
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    have : w.a'.length = w.a.length - w.W₁ := List.length_drop ..; omega)
  have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
    have : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by
    have := list_sum_eq_len_add_excessSum ha'_v; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by
    have := list_sum_eq_len_add_excessSum hb'_v; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  let a1 : ℕ := max 1 (w.a'[0]'(by omega))
  let b1 : ℕ := max 1 (w.b'[0]'(by omega))
  have ha'_le : ∀ x ∈ w.a', x ≤ a1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp ha'_v.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hb'_le : ∀ x ∈ w.b', x ≤ b1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp hb'_v.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hcountA_gt : ∀ j, a1 < j → countGe w.a' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := ha'_le w.a'[idx] (List.getElem_mem idx.isLt); omega
  have hcountB_gt : ∀ j, b1 < j → countGe w.b' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := hb'_le w.b'[idx] (List.getElem_mem idx.isLt); omega
  set J := Finset.Icc 1 w.D
  have hJ_card : J.card = w.D := by simp [J]
  let P : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Q : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma : ℕ := (Finset.Icc 1 a1).sup (fun k => P k - k)
  let Mb : ℕ := (Finset.Icc 1 b1).sup (fun ℓ => Q ℓ - ℓ)
  have hMsum : Ma + Mb ≤ w.D - 1 := by
    have ha1_ne : (Finset.Icc 1 a1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    have hb1_ne : (Finset.Icc 1 b1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    obtain ⟨k, hk, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a1) ha1_ne (fun k => P k - k)
    obtain ⟨ℓ, hℓ, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b1) hb1_ne (fun ℓ => Q ℓ - ℓ)
    have hpref := gap2_prefix_sum_le (D := w.D) (a1 := a1) (b1 := b1) (δ := 0) J Subset.rfl u v
      (fun h hh => Or.inr (Or.inr (by have := (huv h hh).2.2.1; omega)))
      (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hℓ).2
    change P k + Q ℓ ≤ J.card + (k + ℓ - 1 - 0) at hpref
    have hP_le : P k ≤ J.card := Finset.card_filter_le ..
    have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    dsimp only [Ma, Mb]; rw [hMa_eq, hMb_eq]; omega
  have hMa_le : Ma ≤ w.D - 2 := by
    refine Finset.sup_le (fun k hk => ?_)
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases hk1eq : k = 1
    · subst hk1eq
      obtain ⟨h0, hh0J, hu0⟩ := hu_ne1
      have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ J.erase h0 := fun h hh =>
        Finset.mem_erase.mpr ⟨fun heq => by subst heq; have := (Finset.mem_filter.mp hh).2.2; omega,
          (Finset.mem_filter.mp hh).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hh0J, hJ_card] at hc
      change P 1 ≤ w.D - 1 at hc; omega
    · have hP_le : P k ≤ w.D := le_trans (Finset.card_filter_le ..) (le_of_eq hJ_card)
      omega
  have hMb_le : Mb ≤ w.D - 2 := by
    refine Finset.sup_le (fun ℓ hℓ => ?_)
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    by_cases hℓ1eq : ℓ = 1
    · subst hℓ1eq
      obtain ⟨h0, hh0J, hv0⟩ := hv_ne1
      have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ J.erase h0 := fun h hh =>
        Finset.mem_erase.mpr ⟨fun heq => by subst heq; have := (Finset.mem_filter.mp hh).2.2; omega,
          (Finset.mem_filter.mp hh).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hh0J, hJ_card] at hc
      change Q 1 ≤ w.D - 1 at hc; omega
    · have hQ_le : Q ℓ ≤ w.D := le_trans (Finset.card_filter_le ..) (le_of_eq hJ_card)
      omega
  let xA : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.a' j
  let xB : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.b' j
  have hsumA_le : ∑ h ∈ J, countGe w.a' (u h) ≤ Ma * s + Sa := by
    have heq1 : ∑ h ∈ J, countGe w.a' (u h) = ∑ h ∈ J, xA (u h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xA]; rw [if_neg (by have := (huv h hh).1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := a1) J u
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by simp [xA]) (fun j hj => by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := a1) (x := xA) P
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := a1) (M := Ma) (x := xA) (P := P)
      (fun k hk => Finset.le_sup (f := fun k => P k - k) hk)
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hxA1 : xA 1 = s := by dsimp only [xA, s]; rw [if_neg (by omega), ns_countGe_one_eq_length ha'_v]
    have hsum_xA : ∑ k ∈ Finset.Icc 1 a1, xA k = Sa := by
      have h1 : ∑ k ∈ Finset.Icc 1 a1, xA k = ∑ k ∈ Finset.Icc 1 a1, countGe w.a' k :=
        Finset.sum_congr rfl fun k hk => by dsimp only [xA]; rw [if_neg (by have := (Finset.mem_Icc.mp hk).1; omega)]
      rw [h1]
      -- `∑ k ∈ Icc 1 a1, countGe w.a' k = w.a'.sum`
      have htot : ∀ (l : List ℕ), (∀ z ∈ l, z ≤ a1) → ∑ k ∈ Finset.Icc 1 a1, countGe l k = l.sum := by
        intro l hl; induction l with
        | nil => simp [countGe]
        | cons z zs ih =>
          have hz : z ≤ a1 := hl z (List.mem_cons_self ..)
          have hzs : ∀ y ∈ zs, y ≤ a1 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
          have hcg : ∀ k ∈ Finset.Icc 1 a1, countGe (z :: zs) k = (if k ≤ z then 1 else 0) + countGe zs k := fun k _ => by
            simp only [countGe, List.filter_cons]; split_ifs <;> simp_all [add_comm]
          rw [Finset.sum_congr rfl hcg, Finset.sum_add_distrib, ih hzs, List.sum_cons]
          have hfilt : (Finset.Icc 1 a1).filter (fun k => k ≤ z) = Finset.Icc 1 z := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc]; omega
      exact htot w.a' ha'_le
    rw [hxA1] at hstep2; rw [hsum_xA] at hstep1; dsimp only [P] at hstep1 hstep2; omega
  have hsumB_le : ∑ h ∈ J, countGe w.b' (v h) ≤ Mb * t + Sb := by
    have heq1 : ∑ h ∈ J, countGe w.b' (v h) = ∑ h ∈ J, xB (v h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xB]; rw [if_neg (by have := (huv h hh).2.1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := b1) J v
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by simp [xB]) (fun j hj => by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := b1) (x := xB) Q
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := b1) (M := Mb) (x := xB) (P := Q)
      (fun k hk => Finset.le_sup (f := fun k => Q k - k) hk)
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hxB1 : xB 1 = t := by dsimp only [xB, t]; rw [if_neg (by omega), ns_countGe_one_eq_length hb'_v]
    have hsum_xB : ∑ k ∈ Finset.Icc 1 b1, xB k = Sb := by
      have h1 : ∑ k ∈ Finset.Icc 1 b1, xB k = ∑ k ∈ Finset.Icc 1 b1, countGe w.b' k :=
        Finset.sum_congr rfl fun k hk => by dsimp only [xB]; rw [if_neg (by have := (Finset.mem_Icc.mp hk).1; omega)]
      rw [h1]
      have htot : ∀ (l : List ℕ), (∀ z ∈ l, z ≤ b1) → ∑ k ∈ Finset.Icc 1 b1, countGe l k = l.sum := by
        intro l hl; induction l with
        | nil => simp [countGe]
        | cons z zs ih =>
          have hz : z ≤ b1 := hl z (List.mem_cons_self ..)
          have hzs : ∀ y ∈ zs, y ≤ b1 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
          have hcg : ∀ k ∈ Finset.Icc 1 b1, countGe (z :: zs) k = (if k ≤ z then 1 else 0) + countGe zs k := fun k _ => by
            simp only [countGe, List.filter_cons]; split_ifs <;> simp_all [add_comm]
          rw [Finset.sum_congr rfl hcg, Finset.sum_add_distrib, ih hzs, List.sum_cons]
          have hfilt : (Finset.Icc 1 b1).filter (fun k => k ≤ z) = Finset.Icc 1 z := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc]; omega
      exact htot w.b' hb'_le
    rw [hxB1] at hstep2; rw [hsum_xB] at hstep1; dsimp only [Q] at hstep1 hstep2; omega
  have hthm := gap3_thm33_tight (Sa := Sa) (Sb := Sb) (e := e) hD4 hs_le ht_le hst
    (by omega) (by omega) (by omega) (by omega) hMa_le hMb_le hMsum
  have hsum_J : (∑ h ∈ J, layerW F h) + w.D * w.w_star + w.D ≤
      w.D * Δ + (∑ h ∈ J, countGe w.a' (u h)) + ∑ h ∈ J, countGe w.b' (v h) := by
    have h1 := Finset.sum_le_sum (fun h hh => (huv h hh).2.2.2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, hJ_card, smul_eq_mul, mul_one] at h1
    omega
  omega

end Erdos561
