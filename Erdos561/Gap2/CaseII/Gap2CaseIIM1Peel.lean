module

public import Erdos561.Gap2.Core.Gap2Tools
public import Erdos561.Gap2.CaseII.Gap2CaseIIZeroPeel
public import Erdos561.Gap2.CaseII.Gap2CaseIIDeg2Nu

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma matchingNum_bot {N : ℕ} : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
  obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
  have hsub : M.edgeSet ⊆ (⊥ : SimpleGraph (Fin N)).edgeSet := SimpleGraph.edgeSet_mono hMle
  have h0 : (⊥ : SimpleGraph (Fin N)).edgeSet = ∅ := by simp
  rw [h0, Set.subset_empty_iff] at hsub; rw [← hMcard, hsub, Set.ncard_empty]

private lemma matchingNum_inducedOn_le_half_card {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    2 * matchingNum (inducedOn G S) ≤ S.card := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G S)
  have h2 := inducedOn_twice_edges M S
  have hEq : inducedOn M S = M := by
    ext x y; constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨(hMle h).1, (hMle h).2.1, h⟩
  rw [hEq, hMcard] at h2
  have hle : ∑ v ∈ S, degIn M S v ≤ S.card := by
    calc ∑ v ∈ S, degIn M S v
        ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum (fun v _ => by
          have hsub : S.filter (M.Adj v) ⊆ M.neighborFinset v := fun y hy =>
            (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hy).2
          unfold degIn; exact le_trans (Finset.card_le_card hsub) (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v))
      _ = S.card := by simp
  omega

private lemma matchingNum_split_closed {N : ℕ} (G : SimpleGraph (Fin N)) (C : Finset (Fin N))
    (hclosed : ∀ u ∈ C, ∀ x, G.Adj u x → x ∈ C) :
    matchingNum G ≤ matchingNum (inducedOn G C) + matchingNum (deleteVertsEdges G C) := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  set M_C := inducedOn M C
  set M_1 := deleteVertsEdges M C
  have hMC_le : M_C.edgeSet.ncard ≤ matchingNum (inducedOn G C) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M_C, fun _ _ h => ⟨h.1, h.2.1, hMle h.2.2⟩,
      fun v => by
        rw [← M_C.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card (t := M.neighborFinset v)
          (fun y hy => (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hy).2.2))
          (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v), rfl⟩
  have hM1_le : M_1.edgeSet.ncard ≤ matchingNum (deleteVertsEdges G C) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M_1, fun _ _ h => ⟨hMle h.1, h.2.1, h.2.2⟩,
      fun v => by
        rw [← M_1.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card (t := M.neighborFinset v)
          (fun y hy => (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hy).1))
          (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v), rfl⟩
  have hpart : M.edgeFinset = M_C.edgeFinset ∪ M_1.edgeFinset := by
    ext e'; induction e' using Sym2.ind with | _ x y =>
      rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]
      change M.Adj x y ↔ (x ∈ C ∧ y ∈ C ∧ M.Adj x y) ∨ (M.Adj x y ∧ x ∉ C ∧ y ∉ C)
      constructor
      · intro hxy; by_cases hx : x ∈ C
        · exact Or.inl ⟨hx, hclosed x hx y (hMle hxy), hxy⟩
        · exact Or.inr ⟨hxy, hx, fun hy => hx (hclosed y hy x (hMle hxy).symm)⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _, _⟩) <;> exact h
  have hdisj : Disjoint M_C.edgeFinset M_1.edgeFinset := by
    rw [Finset.disjoint_left]; intro e' he1 he2
    induction e' using Sym2.ind with | _ x y => exact (mem_edgeFinset.mp he2).2.1 (mem_edgeFinset.mp he1).1
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have h1 : M.edgeSet.ncard = M.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card' M.edgeSet]; congr 1
  have h2 : M_C.edgeSet.ncard = M_C.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card' M_C.edgeSet]; congr 1
  have h3 : M_1.edgeSet.ncard = M_1.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card' M_1.edgeSet]; congr 1
  omega

/-- Pure matching-number Ramsey bound for `Δ(G) ≤ 2`: if every `R ≤ G` has
`p ≤ matchingNum R ∨ q ≤ matchingNum (G \ R)`, then `p + q - 1 ≤ matchingNum G + 1`. -/
lemma nu_arrows_le_nu_add_one {N : ℕ} (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hArr : ∀ R : SimpleGraph (Fin N), R ≤ G → p ≤ matchingNum R ∨ q ≤ matchingNum (G \ R)) :
    p + q - 1 ≤ matchingNum G + 1 := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      (∀ v : Fin N, G.degree v ≤ 2) → ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      (∀ R : SimpleGraph (Fin N), R ≤ G → p ≤ matchingNum R ∨ q ≤ matchingNum (G \ R)) →
      p + q - 1 ≤ matchingNum G + 1 by
    exact hmain G.edgeSet.ncard G rfl hdeg p q hp hq hArr
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he hdegG p q hp hq hArr1
    by_cases hp1 : p = 1
    · rcases hArr1 ⊥ bot_le with h1 | h2
      · rw [matchingNum_bot] at h1; omega
      · have hle := matchingNum_mono (sdiff_le : G \ ⊥ ≤ G); omega
    · by_cases hq1 : q = 1
      · rcases hArr1 G le_rfl with h1 | h2
        · omega
        · have hbot : G \ G = ⊥ := sdiff_self; rw [hbot, matchingNum_bot] at h2; omega
      · by_cases he0 : G.edgeSet.ncard = 0
        · rcases hArr1 G le_rfl with h1 | h2
          · obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum G
            have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite G.edgeSet); omega
          · have hbot : G \ G = ⊥ := sdiff_self; rw [hbot, matchingNum_bot] at h2; omega
        · have hdeg_sub : ∀ (H₁ H₂ : SimpleGraph (Fin N)), H₁ ≤ H₂ → ∀ x, H₁.degree x ≤ H₂.degree x := fun H₁ H₂ hle x => by
            rw [← H₁.card_neighborFinset_eq_degree, ← H₂.card_neighborFinset_eq_degree]
            exact Finset.card_le_card (fun y hy => (mem_neighborFinset ..).mpr (hle ((mem_neighborFinset ..).mp hy)))
          by_cases hdeg1 : ∃ v : Fin N, G.degree v = 1
          · obtain ⟨v, hv1⟩ := hdeg1
            obtain ⟨u, hu_nb⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree]; exact hv1)
            have huv : G.Adj v u := (mem_neighborFinset G v u).mp (by rw [hu_nb]; simp)
            set G₁ := deleteVertexEdges G u
            have he_eq := edgeSet_ncard_eq_degree_add_deleteVertexEdges G u
            have hdu_pos : 1 ≤ G.degree u := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv.symm⟩
            have hArr_sub : ∀ R₁ : SimpleGraph (Fin N), R₁ ≤ G₁ →
                p - 1 ≤ matchingNum R₁ ∨ q ≤ matchingNum (G₁ \ R₁) := by
              intro R₁ hR₁
              let R : SimpleGraph (Fin N) := {
                Adj := fun x y => R₁.Adj x y ∨ (G.Adj x y ∧ (x = u ∨ y = u))
                symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
                loopless := ⟨fun x h => h.elim (R₁.loopless.irrefl x) (fun ⟨h1, _⟩ => G.loopless.irrefl x h1)⟩
              }
              have hR_le : R ≤ G := fun _ _ h => h.elim (fun h1 => (hR₁ h1).1) (fun h1 => h1.1)
              have hdel : deleteVertexEdges R u = R₁ := by
                ext x y; simp only [deleteVertexEdges, R]
                constructor
                · rintro ⟨h1 | ⟨_, hx | hy⟩, hxu, hyu⟩
                  · exact h1
                  · exact absurd hx hxu
                  · exact absurd hy hyu
                · intro h1; have h := hR₁ h1; exact ⟨Or.inl h1, h.2.1, h.2.2⟩
              have hB_eq : G \ R = G₁ \ R₁ := by
                ext x y; simp only [SimpleGraph.sdiff_adj, R, G₁, deleteVertexEdges]
                constructor
                · rintro ⟨hxy, hnr⟩
                  exact ⟨⟨hxy, fun hx => hnr (Or.inr ⟨hxy, Or.inl hx⟩), fun hy => hnr (Or.inr ⟨hxy, Or.inr hy⟩)⟩,
                    fun hr1 => hnr (Or.inl hr1)⟩
                · rintro ⟨⟨hxy, hxu, hyu⟩, hnr1⟩
                  exact ⟨hxy, fun h => h.elim hnr1 (fun ⟨_, h2⟩ => h2.elim hxu hyu)⟩
              rcases hArr1 R hR_le with h1 | h2
              · left; have := matchingNum_le_deleteVertexEdges_succ R u; rw [hdel] at this; omega
              · right; rwa [hB_eq] at h2
            -- `matchingNum G₁ + 1 ≤ matchingNum G`: add edge `uv` to a max matching of `G₁`!
            have hnu_ge : matchingNum G₁ + 1 ≤ matchingNum G := by
              obtain ⟨M₁, hM₁le, hM₁deg, hM₁card⟩ := hasMatchingOfSize_matchingNum G₁
              let M : SimpleGraph (Fin N) := {
                Adj := fun x y => M₁.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
                symm := ⟨fun _ _ h => by rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                loopless := ⟨fun x h => by rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩; exact M₁.loopless.irrefl x h1; exact G.ne_of_adj huv h2.symm; exact G.ne_of_adj huv h2⟩
              }
              have hv_only : ∀ y, G.Adj v y → y = u := fun y hy =>
                Finset.mem_singleton.mp (by rw [← hu_nb, mem_neighborFinset]; exact hy)
              have hM₁_no_u : ∀ y, ¬ M₁.Adj u y := fun y h => (hM₁le h).2.1 rfl
              have hM₁_no_v : ∀ y, ¬ M₁.Adj v y := fun y h => (hM₁le h).2.2 (hv_only y (hM₁le h).1)
              have hM_deg : ∀ x, M.degree x ≤ 1 := fun x => by
                rw [← M.card_neighborFinset_eq_degree]
                by_cases hxu : x = u
                · rw [hxu]; refine le_trans (Finset.card_le_card (t := {v}) (fun y hy => ?_)) (by simp)
                  rcases (mem_neighborFinset M u y).mp hy with h1 | ⟨_, rfl⟩ | ⟨huv', _⟩
                  · exact absurd h1 (hM₁_no_u y)
                  · exact Finset.mem_singleton_self y
                  · exact absurd huv' (G.ne_of_adj huv).symm
                · by_cases hxv : x = v
                  · rw [hxv]; refine le_trans (Finset.card_le_card (t := {u}) (fun y hy => ?_)) (by simp)
                    rcases (mem_neighborFinset M v y).mp hy with h1 | ⟨hvu, _⟩ | ⟨_, rfl⟩
                    · exact absurd h1 (hM₁_no_v y)
                    · exact absurd hvu (G.ne_of_adj huv)
                    · exact Finset.mem_singleton_self y
                  · have hsub : M.neighborFinset x ⊆ M₁.neighborFinset x := fun y hy => by
                      rcases (mem_neighborFinset M x y).mp hy with h1 | ⟨h, _⟩ | ⟨h, _⟩
                      · exact (mem_neighborFinset ..).mpr h1
                      · exact absurd h hxu
                      · exact absurd h hxv
                    exact le_trans (Finset.card_le_card hsub) (by rw [M₁.card_neighborFinset_eq_degree]; exact hM₁deg x)
              have hM_edges : M.edgeFinset = insert s(u, v) M₁.edgeFinset := by
                ext e'; induction e' using Sym2.ind with | _ x y =>
                  rw [Finset.mem_insert, mem_edgeFinset, mem_edgeFinset, Sym2.eq_iff]
                  change (M₁.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∨ M₁.Adj x y
                  tauto
              have hnot : s(u, v) ∉ M₁.edgeFinset := fun hm => (hM₁le (mem_edgeFinset.mp hm)).2.1 rfl
              have hM_ncard : M.edgeSet.ncard = M₁.edgeSet.ncard + 1 := by
                rw [Set.ncard_eq_toFinset_card' M.edgeSet, Set.ncard_eq_toFinset_card' M₁.edgeSet]
                have h1 : M.edgeSet.toFinset.card = M.edgeFinset.card := by congr 1
                have h2 : M₁.edgeSet.toFinset.card = M₁.edgeFinset.card := by congr 1
                rw [h1, h2, hM_edges, Finset.card_insert_of_notMem hnot]
              have hle := le_matchingNum_of_hasMatchingOfSize (G := G) ⟨M, fun _ _ h => by
                rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hM₁le h1).1
                · exact huv.symm
                · exact huv, fun v => by convert hM_deg v, hM_ncard⟩
              omega
            have hih := ih G₁.edgeSet.ncard (by change G.edgeSet.ncard = G.degree u + G₁.edgeSet.ncard at he_eq; omega)
              G₁ rfl (fun x => le_trans (hdeg_sub G₁ G (fun _ _ h => h.1) x) (hdegG x)) (p - 1) q (by omega) hq hArr_sub
            omega
          · -- All degrees in `{0, 2}`: extract closed cycle `C`!
            have hdeg02 : ∀ v : Fin N, G.degree v = 0 ∨ G.degree v = 2 := fun v => by
              have := hdegG v; have hne : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩; omega
            have hex2 : ∃ v₀ : Fin N, G.degree v₀ = 2 := by
              by_contra hall; push Not at hall
              have h0 : ∀ v, G.degree v = 0 := fun v => (hdeg02 v).elim id (fun h => absurd h (hall v))
              exact he0 (by
                rw [Set.ncard_eq_zero (Set.toFinite G.edgeSet), Set.eq_empty_iff_forall_notMem]
                intro e' he'; induction e' using Sym2.ind with | _ x y =>
                  have hpos : 0 < G.degree x := by
                    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr he'⟩
                  have := h0 x; omega)
            obtain ⟨v₀, hv₀⟩ := hex2
            obtain ⟨m, f, hm3, hinj, hadj, hnb⟩ := exists_cycle_from_deg_two hdeg02 hv₀
            let C : Finset (Fin N) := Finset.univ.image f
            have hC_card : C.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
            have hC_closed : ∀ u ∈ C, ∀ x, G.Adj u x → x ∈ C := fun u hu x hux => by
              rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
              rcases hnb i x hux with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            set G₁ := deleteVertsEdges G C
            have he_lt : G₁.edgeSet.ncard < G.edgeSet.ncard := by
              have hsub : G₁.edgeFinset ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr ⟨fun e' he' => by
                induction e' using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he').1, fun heq => by
                have hmem : s(f ⟨0, by omega⟩, f ⟨1 % m, Nat.mod_lt _ (by omega)⟩) ∈ G.edgeFinset :=
                  mem_edgeFinset.mpr (hadj ⟨0, by omega⟩)
                rw [← heq] at hmem; exact (mem_edgeFinset.mp hmem).2.1 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩
              rw [Set.ncard_eq_toFinset_card' G₁.edgeSet, Set.ncard_eq_toFinset_card' G.edgeSet]
              have h1 : G₁.edgeSet.toFinset.card = G₁.edgeFinset.card := by congr 1
              have h2 : G.edgeSet.toFinset.card = G.edgeFinset.card := by congr 1
              have := Finset.card_lt_card hsub; omega
            -- `m / 2 + matchingNum G₁ ≤ matchingNum G`
            have hnu_ge : m / 2 + matchingNum G₁ ≤ matchingNum G := by
              obtain ⟨M₁, hM₁le, hM₁deg, hM₁card⟩ := hasMatchingOfSize_matchingNum G₁
              let M_C : SimpleGraph (Fin N) := {
                Adj := fun x y => ∃ j : Fin (m / 2),
                  (f ⟨2 * j.val, by omega⟩ = x ∧ f ⟨2 * j.val + 1, by omega⟩ = y) ∨
                  (f ⟨2 * j.val, by omega⟩ = y ∧ f ⟨2 * j.val + 1, by omega⟩ = x)
                symm := ⟨fun _ _ ⟨j, hc⟩ => ⟨j, hc.symm⟩⟩
                loopless := ⟨fun x ⟨j, hc⟩ => by
                  rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd (congrArg Fin.val (hinj h)) (by dsimp only; omega)⟩
              }
              have hMC_le : M_C ≤ inducedOn G C := fun x y ⟨j, hc⟩ => by
                have hadj' := hadj ⟨2 * j.val, by omega⟩
                have hmod : (2 * j.val + 1) % m = 2 * j.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hfin : (⟨(2 * j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨2 * j.val + 1, by omega⟩ :=
                  Fin.ext hmod
                have h1 : G.Adj (f ⟨2 * j.val, by omega⟩) (f ⟨2 * j.val + 1, by omega⟩) := hfin ▸ hadj'
                rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, h1⟩
                · exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, h1.symm⟩
              have hMC_deg : ∀ x, M_C.degree x ≤ 1 := fun x => by
                rw [← M_C.card_neighborFinset_eq_degree]
                refine Finset.card_le_one.mpr (fun y₁ hy₁ y₂ hy₂ => ?_)
                obtain ⟨j₁, hc1⟩ := (mem_neighborFinset M_C x y₁).mp hy₁
                obtain ⟨j₂, hc2⟩ := (mem_neighborFinset M_C x y₂).mp hy₂
                rcases hc1 with ⟨h1x, rfl⟩ | ⟨rfl, h1x⟩ <;> rcases hc2 with ⟨h2x, rfl⟩ | ⟨rfl, h2x⟩
                · have := congrArg Fin.val (hinj (h1x.trans h2x.symm)); dsimp only at this
                  congr 1; exact Fin.ext (by dsimp only; omega)
                · have := congrArg Fin.val (hinj (h1x.trans h2x.symm)); dsimp only at this; omega
                · have := congrArg Fin.val (hinj (h1x.trans h2x.symm)); dsimp only at this; omega
                · have := congrArg Fin.val (hinj (h1x.trans h2x.symm)); dsimp only at this
                  congr 1; exact Fin.ext (by dsimp only; omega)
              have hMC_card : M_C.edgeFinset.card = m / 2 := by
                have hEq : M_C.edgeFinset = (Finset.univ : Finset (Fin (m / 2))).image
                    (fun j => s(f ⟨2 * j.val, by omega⟩, f ⟨2 * j.val + 1, by omega⟩)) := by
                  ext e'; induction e' using Sym2.ind with | _ x y =>
                    rw [mem_edgeFinset, Finset.mem_image]
                    simp only [Finset.mem_univ, true_and, Sym2.eq_iff, M_C]; rfl
                rw [hEq, Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
                intro j₁ _ j₂ _ heq
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Fin.ext (by have := congrArg Fin.val (hinj h1); dsimp only at this; omega)
                · exact absurd (congrArg Fin.val (hinj h1)) (by dsimp only; omega)
              let M : SimpleGraph (Fin N) := M_C ⊔ M₁
              have hM_deg : ∀ x, M.degree x ≤ 1 := fun x => by
                rw [← M.card_neighborFinset_eq_degree]
                by_cases hxC : x ∈ C
                · have hsub : M.neighborFinset x ⊆ M_C.neighborFinset x := fun y hy => by
                    rcases (mem_neighborFinset M x y).mp hy with h1 | h2
                    · exact (mem_neighborFinset ..).mpr h1
                    · exact absurd hxC (hM₁le h2).2.1
                  exact le_trans (Finset.card_le_card hsub) (by rw [M_C.card_neighborFinset_eq_degree]; exact hMC_deg x)
                · have hsub : M.neighborFinset x ⊆ M₁.neighborFinset x := fun y hy => by
                    rcases (mem_neighborFinset M x y).mp hy with h1 | h2
                    · exact absurd (hMC_le h1).1 hxC
                    · exact (mem_neighborFinset ..).mpr h2
                  exact le_trans (Finset.card_le_card hsub) (by rw [M₁.card_neighborFinset_eq_degree]; exact hM₁deg x)
              have hM_edges : M.edgeFinset = M_C.edgeFinset ∪ M₁.edgeFinset := by
                ext e'; induction e' using Sym2.ind with | _ x y =>
                  rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]; rfl
              have hdisj_MM : Disjoint M_C.edgeFinset M₁.edgeFinset := by
                rw [Finset.disjoint_left]; intro e' h1 h2
                induction e' using Sym2.ind with | _ x y =>
                  exact (hM₁le (mem_edgeFinset.mp h2)).2.1 (hMC_le (mem_edgeFinset.mp h1)).1
              have hM_ncard : M.edgeSet.ncard = m / 2 + M₁.edgeSet.ncard := by
                rw [Set.ncard_eq_toFinset_card' M.edgeSet, Set.ncard_eq_toFinset_card' M₁.edgeSet]
                have h1 : M.edgeSet.toFinset.card = M.edgeFinset.card := by congr 1
                have h2 : M₁.edgeSet.toFinset.card = M₁.edgeFinset.card := by congr 1
                rw [h1, h2, hM_edges, Finset.card_union_of_disjoint hdisj_MM, hMC_card]
              have hle := le_matchingNum_of_hasMatchingOfSize (G := G) ⟨M, sup_le (fun _ _ h => (hMC_le h).2.2)
                (fun _ _ h => (hM₁le h).1), fun v => by convert hM_deg v, hM_ncard⟩
              omega
            by_cases hpm : m / 2 < p
            · have hArr_sub : ∀ R₁ : SimpleGraph (Fin N), R₁ ≤ G₁ →
                  p - m / 2 ≤ matchingNum R₁ ∨ q ≤ matchingNum (G₁ \ R₁) := by
                intro R₁ hR₁
                let R : SimpleGraph (Fin N) := R₁ ⊔ inducedOn G C
                have hR_le : R ≤ G := sup_le (fun _ _ h => (hR₁ h).1) (fun _ _ h => h.2.2)
                have hB_eq : G \ R = G₁ \ R₁ := by
                  ext x y; simp only [SimpleGraph.sdiff_adj, R, G₁, deleteVertsEdges, inducedOn, SimpleGraph.sup_adj, not_or]
                  exact ⟨fun ⟨hxy, hnr1, hnc⟩ => ⟨⟨hxy, fun hx => hnc ⟨hx, hC_closed x hx y hxy, hxy⟩,
                    fun hy => hnc ⟨hC_closed y hy x hxy.symm, hy, hxy⟩⟩, hnr1⟩,
                    fun ⟨⟨hxy, hx, _⟩, hnr1⟩ => ⟨hxy, hnr1, fun h => hx h.1⟩⟩
                rcases hArr1 R hR_le with h1 | h2
                · left
                  have hsp := matchingNum_split_closed R C (fun u hu x hux => hC_closed u hu x (hR_le hux))
                  have hRC : 2 * matchingNum (inducedOn R C) ≤ m := hC_card ▸ matchingNum_inducedOn_le_half_card R C
                  have hR1 : deleteVertsEdges R C = R₁ := by
                    ext x y; simp only [deleteVertsEdges, R, inducedOn, SimpleGraph.sup_adj]
                    exact ⟨fun ⟨h, hx, _⟩ => h.elim id (fun hc => absurd hc.1 hx),
                      fun h => ⟨Or.inl h, (hR₁ h).2.1, (hR₁ h).2.2⟩⟩
                  rw [hR1] at hsp; omega
                · right; rwa [hB_eq] at h2
              have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl
                (fun x => le_trans (hdeg_sub G₁ G (deleteVertsEdges_le G C) x) (hdegG x)) (p - m / 2) q (by omega) hq hArr_sub
              omega
            · by_cases hqm : m / 2 < q
              · have hArr_sub : ∀ R₁ : SimpleGraph (Fin N), R₁ ≤ G₁ →
                    p ≤ matchingNum R₁ ∨ q - m / 2 ≤ matchingNum (G₁ \ R₁) := by
                  intro R₁ hR₁
                  have hR_le : R₁ ≤ G := fun _ _ h => (hR₁ h).1
                  rcases hArr1 R₁ hR_le with h1 | h2
                  · exact Or.inl h1
                  · right
                    have hsp := matchingNum_split_closed (G \ R₁) C (fun u hu x hux => hC_closed u hu x hux.1)
                    have hBC : 2 * matchingNum (inducedOn (G \ R₁) C) ≤ m :=
                      hC_card ▸ matchingNum_inducedOn_le_half_card (G \ R₁) C
                    have hB1 : deleteVertsEdges (G \ R₁) C = G₁ \ R₁ := by
                      ext x y; simp only [deleteVertsEdges, SimpleGraph.sdiff_adj, G₁]; tauto
                    rw [hB1] at hsp; omega
                have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl
                  (fun x => le_trans (hdeg_sub G₁ G (deleteVertsEdges_le G C) x) (hdegG x)) p (q - m / 2) hp (by omega) hArr_sub
                omega
              · push Not at hpm hqm
                let B_path : SimpleGraph (Fin N) := {
                  Adj := fun x y => ∃ i : Fin m, i.val < 2 * (q - 1) ∧
                    ((f i = x ∧ f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = y) ∨
                     (f i = y ∧ f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = x))
                  symm := ⟨fun _ _ ⟨i, hi, hc⟩ => ⟨i, hi, hc.symm⟩⟩
                  loopless := ⟨fun x ⟨i, _, hc⟩ => by
                    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · have h := hadj i; rw [h1, h2] at h; exact G.loopless.irrefl x h
                    · have h := hadj i; rw [h1, h2] at h; exact G.loopless.irrefl x h⟩
                }
                have hB_le : B_path ≤ G := by
                  rintro x y ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                  · exact hadj i
                  · exact (hadj i).symm
                let V_B : Finset (Fin N) := (Finset.univ : Finset (Fin (2 * q - 1))).image (fun j => f ⟨j.val, by omega⟩)
                have hVB_card : V_B.card ≤ 2 * q - 1 := le_trans Finset.card_image_le (by simp)
                have hB_eq_ind : B_path = inducedOn B_path V_B := by
                  ext x y; constructor
                  · rintro ⟨i, hi, hc⟩
                    have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                    have hm1 : f i ∈ V_B := Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩
                    have hm2 : f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ V_B :=
                      Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, congrArg f (Fin.ext hmod.symm)⟩
                    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨hm1, hm2, ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
                    · exact ⟨hm2, hm1, ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩⟩
                  · exact fun h => h.2.2
                have hnuB : matchingNum B_path < q := by
                  have h2 := matchingNum_inducedOn_le_half_card B_path V_B
                  rw [← hB_eq_ind] at h2; omega
                have hG_sdiff : G \ (G \ B_path) = B_path := by
                  ext x y; simp only [SimpleGraph.sdiff_adj]
                  exact ⟨fun ⟨_, h⟩ => by by_contra hnb; exact h ⟨‹_›, hnb⟩, fun h => ⟨hB_le h, fun hn => hn.2 h⟩⟩
                rcases hArr1 (G \ B_path) sdiff_le with hR | hB
                · have hsp := matchingNum_split_closed (G \ B_path) C (fun u hu x hux => hC_closed u hu x hux.1)
                  have hR1 : deleteVertsEdges (G \ B_path) C = G₁ := by
                    ext x y; simp only [deleteVertsEdges, SimpleGraph.sdiff_adj, G₁]
                    constructor
                    · rintro ⟨⟨hxy, _⟩, hx, hy⟩; exact ⟨hxy, hx, hy⟩
                    · rintro ⟨hxy, hx, hy⟩
                      refine ⟨⟨hxy, ?_⟩, hx, hy⟩
                      rintro ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
                        exact hx (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
                  let V_in : Finset (Fin N) := (Finset.univ : Finset (Fin (2 * q - 3))).image (fun j => f ⟨j.val + 1, by omega⟩)
                  have hVin_sub : V_in ⊆ C := fun x hx => by
                    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
                  have hVin_card : V_in.card = 2 * q - 3 := by
                    rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
                    intro j₁ _ j₂ _ heq; exact Fin.ext (by have := congrArg Fin.val (hinj heq); dsimp only at this; omega)
                  have hno_in : ∀ x y, (G \ B_path).Adj x y → x ∉ V_in := by
                    intro x y hxy hxV; rcases Finset.mem_image.mp hxV with ⟨j, _, rfl⟩
                    rcases hnb ⟨j.val + 1, by omega⟩ y hxy.1 with rfl | rfl
                    · exact hxy.2 ⟨⟨j.val + 1, by omega⟩, by dsimp only; omega, Or.inl ⟨rfl, rfl⟩⟩
                    · have hmod : (j.val + 1 + m - 1) % m = j.val := by
                        have : j.val + 1 + m - 1 = j.val + m := by omega
                        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      have hmod2 : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                      exact hxy.2 ⟨⟨j.val, by omega⟩, by dsimp only; omega,
                        Or.inr ⟨congrArg f (Fin.ext hmod.symm), congrArg f (Fin.ext hmod2)⟩⟩
                  have hRC_eq : inducedOn (G \ B_path) C = inducedOn (G \ B_path) (C \ V_in) := by
                    ext x y; simp only [inducedOn, Finset.mem_sdiff]
                    exact ⟨fun ⟨hx, hy, hxy⟩ => ⟨⟨hx, hno_in x y hxy⟩, ⟨hy, hno_in y x hxy.symm⟩, hxy⟩,
                      fun ⟨hx, hy, hxy⟩ => ⟨hx.1, hy.1, hxy⟩⟩
                  have hRC_le := matchingNum_inducedOn_le_half_card (G \ B_path) (C \ V_in)
                  have hsdiff : (C \ V_in).card + V_in.card = C.card := Finset.card_sdiff_add_card_eq_card hVin_sub
                  rw [← hRC_eq] at hRC_le
                  rw [hR1] at hsp; omega
                · rw [hG_sdiff] at hB; omega

/-- For `Δ(G) ≤ 2` and `ArrowsFam G F₀`, `layerW F₀ 1 ≤ matchingNum G + 1`. -/
lemma layerW1_le_matchingNum_add_one {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) {F₀ : Finset (List ℕ × List ℕ)}
    (hF₀ : IsValidFam F₀) (hG : ArrowsFam G F₀) :
    layerW F₀ 1 ≤ matchingNum G + 1 := by
  by_cases h0 : layerW F₀ 1 = 0
  · omega
  have hne : F₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h0 (by rw [hemp]; unfold layerW; simp [lenFam])
  obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F₀ hne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) 1)
  have hWh : layerW F₀ 1 = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by
    rw [layerW_eq_sup_singleton hF₀ 1 le_rfl, hpmax]
  have hpos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by omega
  obtain ⟨U, V, hU1, hV1, hUV, _, _, hEq⟩ :=
    layerW_singleton_achieved (hF₀ _ hmem).1 (hF₀ _ hmem).2 le_rfl hpos
  have hU : U = 1 := by omega
  have hV : V = 1 := by omega
  subst hU; subst hV
  have ha := (hF₀ _ hmem).1; have hb := (hF₀ _ hmem).2
  change layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 = countGe a 1 + countGe b 1 - 1 at hEq
  rw [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] at hEq
  have hle := nu_arrows_le_nu_add_one G hdeg (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)
    (fun R hR => by
      rcases hG _ hmem R hR with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
      · exact Or.inl (length_le_matchingNum_of_copy ha cR)
      · exact Or.inr (length_le_matchingNum_of_copy hb cB))
  omega

/-- **`M = 1` + `tau_{1,1}` Degree Peel (`degree_peel_sum_M1_plus_tau11`)**:
For any `3 ≤ D`, `α₂ + β₂ = 1`, and zero-offset `(αf, βf)` on `Icc 4 D`:
`layerW F' 1 + tauAB H α₂ β₂ + tauAB H 1 1 + ∑_{4..D} tauAB H (αf h) (βf h) ≤ e(H) + 1`. -/
theorem degree_peel_sum_M1_plus_tau11 {N D α₂ β₂ : ℕ}
    (_hD3 : 3 ≤ D) (hsum2 : α₂ + β₂ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 4 D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    layerW (shiftFam n m d' S' k) 1 + tauAB H α₂ β₂ + tauAB H 1 1 +
      (∑ h ∈ Finset.Icc 4 D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 1 := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) →
      layerW (shiftFam n m d₀ S₀ k) 1 + tauAB G α₂ β₂ + tauAB G 1 1 +
        (∑ h ∈ Finset.Icc 4 D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard + 1 by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG
    by_cases hdeg2 : ∀ v : Fin N, G.degree v ≤ 2
    · have htau4 : ∑ h ∈ Finset.Icc 4 D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have ⟨hsum, hz⟩ := hzo h hh; have := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg2 v; omega) hz))
      rw [htau4, add_zero]
      have hW1 := layerW1_le_matchingNum_add_one hdeg2 (isValidFam_shiftFam hn hm d₀ S₀ k) hG
      have hbase := matchingNum_add_tau10_add_tau11_le_edges G hdeg2
      have hcases : (α₂ = 1 ∧ β₂ = 0) ∨ (α₂ = 0 ∧ β₂ = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [tauAB_comm]; omega
    · push Not at hdeg2
      obtain ⟨v₀, hv₀⟩ := hdeg2
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : 3 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hG₁_eq : G₁ = deleteVertsEdges G {v} := by
        ext x y; simp [G₁, deleteVertexEdges, deleteVertsEdges]
      set S₁ := finsetAdd S₀ (Finset.range 2)
      have hS₁ : ∀ z ∈ S₁, z ≤ d₀ + 1 := finsetAdd_range_le hS₀
      have hG₁_arr : ArrowsFam G₁ (shiftFam n m (d₀ + 1) S₁ k) := by
        rw [hG₁_eq]; simpa [Finset.card_singleton] using arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
      have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl (d₀ + 1) S₁ hS₁ hG₁_arr
      have hW_drop : layerW (shiftFam n m d₀ S₀ k) 1 ≤ 1 + layerW (shiftFam n m (d₀ + 1) S₁ k) 1 :=
        layerW_shiftFam_drop1_le (k := k) hn hm hS₀ 1 le_rfl
      have htau2_drop : tauAB G α₂ β₂ ≤ 1 + tauAB G₁ α₂ β₂ := by
        have := tauAB_le_deleteVertexEdges_succ G v α₂ β₂; change tauAB G α₂ β₂ ≤ tauAB G₁ α₂ β₂ + 1 at this; omega
      have htau3_drop : tauAB G 1 1 ≤ 1 + tauAB G₁ 1 1 := by
        have := tauAB_le_deleteVertexEdges_succ G v 1 1; change tauAB G 1 1 ≤ tauAB G₁ 1 1 + 1 at this; omega
      have htau4_drop : ∑ h ∈ Finset.Icc 4 D, tauAB G (αf h) (βf h) ≤
          (G.degree v - 3) + ∑ h ∈ Finset.Icc 4 D, tauAB G₁ (αf h) (βf h) := by
        have hper : ∀ h ∈ Finset.Icc 4 D,
            tauAB G (αf h) (βf h) ≤ (if h ≤ G.degree v then 1 else 0) + tauAB G₁ (αf h) (βf h) := fun h hh => by
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]
            have := tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
            change tauAB G (αf h) (βf h) ≤ tauAB G₁ (αf h) (βf h) + 1 at this; omega
          · simp only [hle, ↓reduceIte, zero_add]
            have ⟨hsum, hz⟩ := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_zeroOffset (fun u => by have := hv_max u (Finset.mem_univ u); omega) hz)
            omega
        calc ∑ h ∈ Finset.Icc 4 D, tauAB G (αf h) (βf h)
            ≤ (∑ h ∈ Finset.Icc 4 D, if h ≤ G.degree v then 1 else 0) +
                ∑ h ∈ Finset.Icc 4 D, tauAB G₁ (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
          _ ≤ (G.degree v - 3) + ∑ h ∈ Finset.Icc 4 D, tauAB G₁ (αf h) (βf h) := by
              gcongr
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc 4 D).filter (fun h => h ≤ G.degree v) ⊆ Finset.Icc 4 (G.degree v) := fun h hh => by
                rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
              have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      omega

end Erdos561
