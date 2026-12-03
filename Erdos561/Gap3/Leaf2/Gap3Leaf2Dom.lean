module

public import Erdos561.Engine.VDTutteBergeCore

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Helper: Greedy dominating-set stage inside `K_star`: starting from `S₀ ⊆ K_star`,
repeatedly add vertices `v ∈ K_star` whose closed neighborhood covers `≥ k` currently uncovered vertices
in `K_star`, returning `S ⊇ S₀` where no such vertex remains and `k * (S \ S₀).card + |U(S)| ≤ |U(S₀)|`. -/
private lemma greedy_dom_stage {N : ℕ} (H : SimpleGraph (Fin N)) (K_star : Finset (Fin N))
    (k : ℕ) (hk : 1 ≤ k) (S₀ : Finset (Fin N)) (hS₀ : S₀ ⊆ K_star) :
    ∃ S : Finset (Fin N), S₀ ⊆ S ∧ S ⊆ K_star ∧
      k * (S \ S₀).card + (K_star \ (S ∪ K_star.filter (fun v => ∃ s ∈ S, H.Adj s v))).card ≤
        (K_star \ (S₀ ∪ K_star.filter (fun v => ∃ s ∈ S₀, H.Adj s v))).card ∧
      ∀ v ∈ K_star, ((K_star \ (S ∪ K_star.filter (fun w => ∃ s ∈ S, H.Adj s w))) ∩
        insert v (H.neighborFinset v)).card < k := by
  let uncov : Finset (Fin N) → Finset (Fin N) := fun S =>
    K_star \ (S ∪ K_star.filter (fun w => ∃ s ∈ S, H.Adj s w))
  suffices hmain : ∀ m : ℕ, ∀ S : Finset (Fin N), (uncov S).card = m → S ⊆ K_star →
      ∃ S' : Finset (Fin N), S ⊆ S' ∧ S' ⊆ K_star ∧
        k * (S' \ S).card + (uncov S').card ≤ (uncov S).card ∧
        ∀ v ∈ K_star, (uncov S' ∩ insert v (H.neighborFinset v)).card < k by
    exact hmain (uncov S₀).card S₀ rfl hS₀
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hm hSK
    by_cases hex : ∃ v ∈ K_star, k ≤ (uncov S ∩ insert v (H.neighborFinset v)).card
    · obtain ⟨v, hvK, hvk⟩ := hex
      have hv_notS : v ∉ S := by
        intro hvS
        have hemp : uncov S ∩ insert v (H.neighborFinset v) = ∅ := by
          ext w; simp only [Finset.mem_inter, uncov, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_filter, Finset.mem_insert, mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hwK, hnot⟩ hor
          rcases hor with rfl | hvw
          · exact hnot (Or.inl hvS)
          · exact hnot (Or.inr ⟨hwK, v, hvS, hvw⟩)
        rw [hemp, Finset.card_empty] at hvk; omega
      set S₁ := insert v S
      have hS₁K : S₁ ⊆ K_star := Finset.insert_subset_iff.mpr ⟨hvK, hSK⟩
      have hdrop : uncov S₁ ⊆ uncov S \ (uncov S ∩ insert v (H.neighborFinset v)) := by
        intro w hw
        have hw' := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw'.1, fun h => hw'.2 ?_⟩, fun h => hw'.2 ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
          · rcases Finset.mem_filter.mp h2 with ⟨hwK, s, hs, hsw⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwK, s, Finset.mem_insert_of_mem hs, hsw⟩)
        · rcases Finset.mem_insert.mp (Finset.mem_inter.mp h).2 with rfl | hvw
          · exact Finset.mem_union_left _ (Finset.mem_insert_self w S)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw'.1, v, Finset.mem_insert_self v S,
              (mem_neighborFinset ..).mp hvw⟩)
      have hcard_drop : (uncov S₁).card + k ≤ (uncov S).card := by
        have h1 := Finset.card_le_card hdrop
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := uncov S) (s₂ := insert v (H.neighborFinset v)))
        omega
      obtain ⟨S', hS₁S', hS'K, hbd', hterm'⟩ := ih (uncov S₁).card (by omega) S₁ rfl hS₁K
      refine ⟨S', Finset.Subset.trans (Finset.subset_insert v S) hS₁S', hS'K, ?_, hterm'⟩
      have hsdiff_eq : (S' \ S).card = (S' \ S₁).card + 1 := by
        have hv_in : v ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hS₁S' (Finset.mem_insert_self v S), hv_notS⟩
        have heq : (S' \ S).erase v = S' \ S₁ := by
          ext w; simp only [Finset.mem_erase, Finset.mem_sdiff, S₁, Finset.mem_insert]; tauto
        rw [← heq, Finset.card_erase_add_one hv_in]
      rw [hsdiff_eq, mul_add, mul_one]; omega
    · push Not at hex
      exact ⟨S, le_rfl, hSK, by simp, hex⟩

/-- Helper: Bipartite edge double-counting between disjoint `A, B ⊆ K_star` in `H`. -/
private lemma bipartite_sum_deg_eq {N : ℕ} (H : SimpleGraph (Fin N)) (A B : Finset (Fin N)) :
    ∑ u ∈ A, (B ∩ H.neighborFinset u).card = ∑ w ∈ B, (A ∩ H.neighborFinset w).card := by
  simp_rw [Finset.card_eq_sum_ones]
  have h1 : ∀ u ∈ A, ∑ _x ∈ B ∩ H.neighborFinset u, 1 = ∑ w ∈ B, if H.Adj u w then 1 else 0 := fun u _ => by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [mem_neighborFinset]
  have h2 : ∀ w ∈ B, ∑ _x ∈ A ∩ H.neighborFinset w, 1 = ∑ u ∈ A, if H.Adj u w then 1 else 0 := fun w _ => by
    rw [← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨hu, hwu⟩ => ⟨hu, hwu.symm⟩, fun ⟨hu, huw⟩ => ⟨hu, huw.symm⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

set_option maxHeartbeats 400000 in
/-- **`2/5` Domination on `OddDegDComp`**:
For ANY `OddDegDComp G D K_star` with `4 ≤ D`, there exists a dominating set `S ⊆ K_star`
with `5 * S.card ≤ 2 * K_star.card + 1` and `∀ v ∈ K_star, v ∈ S ∨ ∃ s ∈ S, G.Adj s v`! -/
theorem oddDegDComp_domination_two_fifths {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) :
    ∃ S : Finset (Fin N), S ⊆ K_star ∧ 5 * S.card ≤ 2 * K_star.card + 1 ∧
      ∀ v ∈ K_star, v ∈ S ∨ ∃ s ∈ S, G.Adj s v := by
  set H := inducedOn G K_star
  set n := K_star.card
  let cov : Finset (Fin N) → Finset (Fin N) := fun S => S ∪ K_star.filter (fun w => ∃ s ∈ S, H.Adj s w)
  let uncov : Finset (Fin N) → Finset (Fin N) := fun S => K_star \ cov S
  let Wset : Finset (Fin N) → Finset (Fin N) := fun S => cov S \ S
  have hHdeg_leD : ∀ v ∈ K_star, H.degree v ≤ D := fun v hv => by
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
      (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hw).2.2
    have hc := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hK.hdeg_G v hv] at hc; exact hc
  have hHdef : ∀ A : Finset (Fin N), A ⊆ K_star →
      ∑ v ∈ A, (D - H.degree v) ≤ D - 2 := fun A hAK => by
    have hpt : ∀ v ∈ K_star, H.degree v = degIn G K_star v := fun v hv => by
      rw [← H.card_neighborFinset_eq_degree]; unfold degIn; congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨hw, hadj⟩ => ⟨hv, hw, hadj⟩⟩
    calc ∑ v ∈ A, (D - H.degree v)
        ≤ ∑ v ∈ K_star, (D - H.degree v) := Finset.sum_le_sum_of_subset hAK
      _ = ∑ v ∈ K_star, (D - degIn G K_star v) := Finset.sum_congr rfl (fun v hv => by rw [hpt v hv])
      _ = bdryDef G D K_star := rfl
      _ ≤ D - 2 := hK.hb_le
  -- Helper: for any `S ⊆ K_star`, `S.card + (Wset S).card + (uncov S).card = n` and all `H`-neighbors
  -- of `u ∈ uncov S` lie in `uncov S ∪ Wset S`!
  have hpart_S : ∀ S : Finset (Fin N), S ⊆ K_star →
      S.card + (Wset S).card + (uncov S).card = n := fun S hSK => by
    have hcov_sub : cov S ⊆ K_star := Finset.union_subset hSK (Finset.filter_subset ..)
    have h1 := Finset.card_sdiff_add_card_eq_card hcov_sub
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := S) (s₂ := K_star.filter (fun w => ∃ s ∈ S, H.Adj s w)))
    change (uncov S).card + (cov S).card = n at h1
    change (Wset S).card + S.card = (cov S).card at h2; omega
  have hnbr_split : ∀ S : Finset (Fin N), ∀ u ∈ uncov S,
      H.degree u = (uncov S ∩ H.neighborFinset u).card + (Wset S ∩ H.neighborFinset u).card := fun S u hu => by
    have hdisj : Disjoint (uncov S ∩ H.neighborFinset u) (Wset S ∩ H.neighborFinset u) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (Finset.disjoint_left.mpr (fun w hw1 hw2 => (Finset.mem_sdiff.mp hw1).2 (Finset.mem_sdiff.mp hw2).1))
    have hunion : (uncov S ∩ H.neighborFinset u) ∪ (Wset S ∩ H.neighborFinset u) = H.neighborFinset u := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, uncov, Wset, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro huw
        have hwK : w ∈ K_star := huw.2.1
        by_cases hwc : w ∈ cov S
        · right; refine ⟨⟨hwc, fun hwS => (Finset.mem_sdiff.mp hu).2
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, w, hwS, huw.symm⟩))⟩, huw⟩
        · exact Or.inl ⟨⟨hwK, hwc⟩, huw⟩
    calc H.degree u = (H.neighborFinset u).card := (H.card_neighborFinset_eq_degree u).symm
      _ = ((uncov S ∩ H.neighborFinset u) ∪ (Wset S ∩ H.neighborFinset u)).card := by rw [hunion]
      _ = (uncov S ∩ H.neighborFinset u).card + (Wset S ∩ H.neighborFinset u).card := Finset.card_union_of_disjoint hdisj
  -- Stage 1 (`k = 5`), Stage 2 (`k = 4`), Stage 3 (`k = 3`):
  obtain ⟨S₁, _, hS₁K, hbd1, hterm1⟩ := greedy_dom_stage H K_star 5 (by omega) ∅ (Finset.empty_subset _)
  obtain ⟨S₂, hS₁₂, hS₂K, hbd2, hterm2⟩ := greedy_dom_stage H K_star 4 (by omega) S₁ hS₁K
  obtain ⟨S₃, hS₂₃, hS₃K, hbd3, hterm3⟩ := greedy_dom_stage H K_star 3 (by omega) S₂ hS₂K
  have hu0_eq : (uncov ∅).card = n := by
    have heq : cov ∅ = ∅ := by ext w; simp [cov]
    simp [uncov, heq, n]
  rw [Finset.sdiff_empty] at hbd1
  set s₁ := S₁.card
  set s₂ := (S₂ \ S₁).card
  set s₃ := (S₃ \ S₂).card
  have hS₂_card : S₂.card = s₁ + s₂ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS₁₂; linarith only [h1]
  have hS₃_card : S₃.card = s₁ + s₂ + s₃ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS₂₃; linarith only [h1, hS₂_card]
  set U₁ := uncov S₁; set W₁ := Wset S₁
  set U₂ := uncov S₂; set W₂ := Wset S₂
  set U₃ := uncov S₃; set W₃ := Wset S₃
  change 5 * s₁ + U₁.card ≤ (uncov ∅).card at hbd1
  change 4 * s₂ + U₂.card ≤ U₁.card at hbd2
  change 3 * s₃ + U₃.card ≤ U₂.card at hbd3
  -- Partition `U₃` into `P_v` (deg 1 in `H[U₃]`) and `I_q` (deg 0 in `H[U₃]`).
  set P_v := U₃.filter (fun u => (U₃ ∩ H.neighborFinset u).card = 1)
  set I_q := U₃ \ P_v
  have hU₃_deg1 : ∀ u ∈ U₃, (U₃ ∩ H.neighborFinset u).card ≤ 1 := fun u hu => by
    have hlt : (U₃ ∩ insert u (H.neighborFinset u)).card < 3 := hterm3 u (Finset.mem_sdiff.mp hu).1
    have hnot : u ∉ U₃ ∩ H.neighborFinset u := fun h => H.loopless.irrefl u ((mem_neighborFinset ..).mp (Finset.mem_inter.mp h).2)
    have heq : U₃ ∩ insert u (H.neighborFinset u) = insert u (U₃ ∩ H.neighborFinset u) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨hw, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨hw, h2⟩
      · rintro (rfl | ⟨hw, h2⟩); exact ⟨hu, Or.inl rfl⟩; exact ⟨hw, Or.inr h2⟩
    rw [heq, Finset.card_insert_of_notMem hnot] at hlt; linarith only [hlt]
  have hIq_deg0 : ∀ u ∈ I_q, (U₃ ∩ H.neighborFinset u).card = 0 := fun u hu => by
    have h1 := hU₃_deg1 u (Finset.mem_sdiff.mp hu).1
    have h2 : (U₃ ∩ H.neighborFinset u).card ≠ 1 := fun h =>
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩)
    omega
  -- `H[P_v]` is 1-regular, so `P_v.card = 2 * p` and `∃ S_P ⊆ P_v` of size `p` dominating `P_v`!
  have hPv_match : ∃ S_P : Finset (Fin N), S_P ⊆ P_v ∧ 2 * S_P.card = P_v.card ∧
      ∀ u ∈ P_v, u ∈ S_P ∨ ∃ s ∈ S_P, H.Adj s u := by
    let Gp := inducedOn H P_v
    have hGp_deg1 : ∀ u ∈ P_v, Gp.degree u = 1 := fun u hu => by
      have h1 := (Finset.mem_filter.mp hu).2
      have heq : Gp.neighborFinset u = U₃ ∩ H.neighborFinset u := by
        ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, hwP, huw⟩; exact ⟨(Finset.mem_filter.mp hwP).1, huw⟩
        · rintro ⟨hwU, huw⟩
          refine ⟨hu, Finset.mem_filter.mpr ⟨hwU, ?_⟩, huw⟩
          have hle := hU₃_deg1 w hwU
          have hpos : 0 < (U₃ ∩ H.neighborFinset w).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).1, (mem_neighborFinset ..).mpr huw.symm⟩⟩
          omega
      rw [← Gp.card_neighborFinset_eq_degree, heq, h1]
    have hGp_out : ∀ u ∉ P_v, Gp.degree u = 0 := fun u hu => by
      rw [← Gp.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; exact hu ((mem_neighborFinset ..).mp hw).1
    have h2e : 2 * Gp.edgeFinset.card = P_v.card := by
      have hhand := Gp.sum_degrees_eq_twice_card_edges
      rw [← Finset.sum_subset (Finset.subset_univ P_v) (fun u _ hu => hGp_out u hu),
          Finset.sum_congr rfl hGp_deg1, Finset.sum_const, smul_eq_mul, mul_one] at hhand
      linarith only [hhand]
    -- Pick one endpoint from each edge of `Gp.edgeFinset`!
    let pick : Sym2 (Fin N) → Fin N := fun e =>
      if h : ∃ u ∈ P_v, u ∈ e then Classical.choose h else
        ⟨0, by have h1 := hK.hge; have h2 := Finset.card_le_univ K_star; rw [Fintype.card_fin] at h2; linarith only [h1, h2]⟩
    set S_P := Gp.edgeFinset.image pick
    have hpick_mem : ∀ e ∈ Gp.edgeFinset, pick e ∈ P_v ∧ pick e ∈ e := fun e he => by
      induction e using Sym2.ind with | _ x y =>
      have hxy := mem_edgeFinset.mp he
      have hex : ∃ u ∈ P_v, u ∈ s(x, y) := ⟨x, hxy.1, Sym2.mem_mk_left ..⟩
      dsimp only [pick]; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hSP_sub : S_P ⊆ P_v := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩; exact (hpick_mem e he).1
    have hSP_card : S_P.card = Gp.edgeFinset.card := by
      refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEq => ?_)
      have h1 := hpick_mem e₁ he₁; have h2 := hpick_mem e₂ he₂
      set u := pick e₁
      have hu2 : u ∈ e₂ := hEq ▸ h2.2
      have hdeg1 : (Gp.neighborFinset u).card ≤ 1 := by rw [Gp.card_neighborFinset_eq_degree, hGp_deg1 u h1.1]
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have ha1 : Gp.Adj x₁ y₁ := mem_edgeFinset.mp he₁
      have ha2 : Gp.Adj x₂ y₂ := mem_edgeFinset.mp he₂
      rcases Sym2.mem_iff.mp h1.2 with hx1 | hy1 <;> rcases Sym2.mem_iff.mp hu2 with hx2 | hy2
      · have hnb1 : y₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx1 ▸ ha1)
        have hnb2 : y₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx2 ▸ ha2)
        have hy : y₁ = y₂ := Finset.card_le_one.mp hdeg1 y₁ hnb1 y₂ hnb2
        rw [← hx1, ← hx2, hy]
      · have hnb1 : y₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx1 ▸ ha1)
        have hnb2 : x₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy2 ▸ ha2.symm)
        have hy : y₁ = x₂ := Finset.card_le_one.mp hdeg1 y₁ hnb1 x₂ hnb2
        rw [← hx1, ← hy2, hy, Sym2.eq_swap]
      · have hnb1 : x₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy1 ▸ ha1.symm)
        have hnb2 : y₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx2 ▸ ha2)
        have hy : x₁ = y₂ := Finset.card_le_one.mp hdeg1 x₁ hnb1 y₂ hnb2
        rw [← hy1, ← hx2, hy, Sym2.eq_swap]
      · have hnb1 : x₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy1 ▸ ha1.symm)
        have hnb2 : x₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy2 ▸ ha2.symm)
        have hy : x₁ = x₂ := Finset.card_le_one.mp hdeg1 x₁ hnb1 x₂ hnb2
        rw [← hy1, ← hy2, hy]
    refine ⟨S_P, hSP_sub, by linarith only [h2e, hSP_card], fun u hu => ?_⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Gp.card_neighborFinset_eq_degree, hGp_deg1 u hu]; omega : 0 < (Gp.neighborFinset u).card)
    have huw : Gp.Adj u w := (mem_neighborFinset ..).mp hw
    have he : s(u, w) ∈ Gp.edgeFinset := mem_edgeFinset.mpr huw
    have hp_mem : pick s(u, w) ∈ S_P := Finset.mem_image.mpr ⟨s(u, w), he, rfl⟩
    set z := pick s(u, w)
    rcases Sym2.mem_iff.mp (hpick_mem _ he).2 with h1 | h2
    · exact Or.inl (h1 ▸ hp_mem)
    · have h2' : z = w := h2
      exact Or.inr ⟨z, hp_mem, h2'.symm ▸ huw.2.2.symm⟩
  obtain ⟨S_P, hSP_sub, hSP_card, hSP_dom⟩ := hPv_match
  set p := S_P.card
  set q := I_q.card
  have hU₃_part : 2 * p + q = U₃.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => (U₃ ∩ H.neighborFinset u).card = 1) U₃)
    change q + P_v.card = U₃.card at h1; linarith only [h1, hSP_card]
  -- Stage 4: greedily pick `R_2 ⊆ W₃` covering `≥ 2` uncovered vertices of `I_q` each!
  have hstage4 : ∃ R₂ : Finset (Fin N), R₂ ⊆ W₃ ∧
      2 * R₂.card + (I_q.filter (fun u => ∀ w ∈ R₂, ¬ H.Adj w u)).card ≤ q ∧
      ∀ w ∈ W₃ \ R₂, ((I_q.filter (fun u => ∀ z ∈ R₂, ¬ H.Adj z u)) ∩ H.neighborFinset w).card ≤ 1 := by
    suffices hm4 : ∀ m : ℕ, ∀ R : Finset (Fin N),
        (I_q.filter (fun u => ∀ z ∈ R, ¬ H.Adj z u)).card = m → R ⊆ W₃ →
        ∃ R' : Finset (Fin N), R ⊆ R' ∧ R' ⊆ W₃ ∧
          2 * (R' \ R).card + (I_q.filter (fun u => ∀ z ∈ R', ¬ H.Adj z u)).card ≤
            (I_q.filter (fun u => ∀ z ∈ R, ¬ H.Adj z u)).card ∧
          ∀ w ∈ W₃ \ R', ((I_q.filter (fun u => ∀ z ∈ R', ¬ H.Adj z u)) ∩ H.neighborFinset w).card ≤ 1 by
      obtain ⟨R₂, _, hR₂W, hbd, hterm⟩ := hm4 q ∅ (by simp [q]) (Finset.empty_subset _)
      rw [Finset.sdiff_empty] at hbd; simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true] at hbd
      exact ⟨R₂, hR₂W, hbd, hterm⟩
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro R hm hRW
      set A_R := I_q.filter (fun u => ∀ z ∈ R, ¬ H.Adj z u)
      by_cases hex : ∃ w ∈ W₃ \ R, 2 ≤ (A_R ∩ H.neighborFinset w).card
      · obtain ⟨w, hwWR, hw2⟩ := hex
        have hwW : w ∈ W₃ := (Finset.mem_sdiff.mp hwWR).1
        have hw_notR : w ∉ R := (Finset.mem_sdiff.mp hwWR).2
        set R₁ := insert w R
        have hR₁W : R₁ ⊆ W₃ := Finset.insert_subset_iff.mpr ⟨hwW, hRW⟩
        set A_R₁ := I_q.filter (fun u => ∀ z ∈ R₁, ¬ H.Adj z u)
        have hdrop : A_R₁ = A_R \ (A_R ∩ H.neighborFinset w) := by
          ext u; simp only [A_R₁, A_R, R₁, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨huI, hall⟩
            exact ⟨⟨huI, fun z hz => hall z (Or.inr hz)⟩, fun ⟨_, hwu⟩ => hall w (Or.inl rfl) hwu⟩
          · rintro ⟨⟨huI, hall⟩, hnot⟩
            refine ⟨huI, fun z hz => ?_⟩
            rcases hz with rfl | hzR
            · exact fun hwu => hnot ⟨⟨huI, hall⟩, hwu⟩
            · exact hall z hzR
        have hcard_drop : A_R₁.card + 2 ≤ A_R.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := A_R) (s₂ := H.neighborFinset w))
          rw [← hdrop] at h1; linarith only [h1, hw2]
        obtain ⟨R', hR₁R', hR'W, hbd', hterm'⟩ := ih A_R₁.card (by linarith only [hcard_drop, hm]) R₁ rfl hR₁W
        refine ⟨R', Finset.Subset.trans (Finset.subset_insert w R) hR₁R', hR'W, ?_, hterm'⟩
        have hsdiff_eq : (R' \ R).card = (R' \ R₁).card + 1 := by
          have hw_in : w ∈ R' \ R := Finset.mem_sdiff.mpr ⟨hR₁R' (Finset.mem_insert_self w R), hw_notR⟩
          have heq : (R' \ R).erase w = R' \ R₁ := by
            ext z; simp only [Finset.mem_erase, Finset.mem_sdiff, R₁, Finset.mem_insert]; tauto
          rw [← heq, Finset.card_erase_add_one hw_in]
        change 2 * (R' \ R₁).card + _ ≤ A_R₁.card at hbd'
        change 2 * (R' \ R).card + _ ≤ A_R.card
        rw [hsdiff_eq]; linarith only [hbd', hcard_drop]
      · push Not at hex
        exact ⟨R, le_rfl, hRW, by simp [A_R], fun w hw => Nat.lt_succ_iff.mp (hex w hw)⟩
  obtain ⟨R₂, hR₂W, hR₂_bd, hR₂_term⟩ := hstage4
  set I_q' := I_q.filter (fun u => ∀ z ∈ R₂, ¬ H.Adj z u)
  set r := R₂.card
  set q' := I_q'.card
  change 2 * r + q' ≤ q at hR₂_bd
  -- Assemble final dominating set `S_final := S₃ ∪ R₂ ∪ S_P ∪ I_q'`!
  set S_final := S₃ ∪ R₂ ∪ S_P ∪ I_q'
  have hSfin_sub : S_final ⊆ K_star := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset hS₃K ?_) ?_) ?_
    · exact Finset.Subset.trans hR₂W (Finset.Subset.trans Finset.sdiff_subset (Finset.union_subset hS₃K (Finset.filter_subset ..)))
    · exact Finset.Subset.trans hSP_sub (Finset.Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset)
    · exact Finset.Subset.trans (Finset.filter_subset ..) (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
  have hSfin_dom : ∀ v ∈ K_star, v ∈ S_final ∨ ∃ s ∈ S_final, G.Adj s v := fun v hvK => by
    by_cases hvc : v ∈ cov S₃
    · rcases Finset.mem_union.mp hvc with hvS | hvN
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvS)))
      · rcases (Finset.mem_filter.mp hvN).2 with ⟨s, hs, hsv⟩
        exact Or.inr ⟨s, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)), hsv.2.2⟩
    · have hvU : v ∈ U₃ := Finset.mem_sdiff.mpr ⟨hvK, hvc⟩
      by_cases hvP : v ∈ P_v
      · rcases hSP_dom v hvP with hvSP | ⟨s, hsSP, hsv⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hvSP))
        · exact Or.inr ⟨s, Finset.mem_union_left _ (Finset.mem_union_right _ hsSP), hsv.2.2⟩
      · have hvI : v ∈ I_q := Finset.mem_sdiff.mpr ⟨hvU, hvP⟩
        by_cases hvI' : v ∈ I_q'
        · exact Or.inl (Finset.mem_union_right _ hvI')
        · have hex : ∃ z ∈ R₂, H.Adj z v := by
            by_contra hno; push Not at hno; exact hvI' (Finset.mem_filter.mpr ⟨hvI, hno⟩)
          rcases hex with ⟨z, hzR, hzv⟩
          exact Or.inr ⟨z, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzR)), hzv.2.2⟩
  have hSfin_card : S_final.card ≤ s₁ + s₂ + s₃ + r + p + q' := by
    have h1 : S_final.card ≤ (S₃ ∪ R₂ ∪ S_P).card + q' := Finset.card_union_le (S₃ ∪ R₂ ∪ S_P) I_q'
    have h2 : (S₃ ∪ R₂ ∪ S_P).card ≤ (S₃ ∪ R₂).card + p := Finset.card_union_le (S₃ ∪ R₂) S_P
    have h3 : (S₃ ∪ R₂).card ≤ S₃.card + r := Finset.card_union_le S₃ R₂
    linarith only [h1, h2, h3, hS₃_card]
  -- (I1): `5 * s₁ + 4 * s₂ + 3 * s₃ + 2 * p + 2 * r + q' ≤ n`
  have hI1 : 5 * s₁ + 4 * s₂ + 3 * s₃ + 2 * p + 2 * r + q' ≤ n := by
    linarith only [hbd1, hbd2, hbd3, hu0_eq, hU₃_part, hR₂_bd]
  -- Helper for `e(U_j, W_j)`:
  have hU₁_e_lb : (D - 3) * U₁.card ≤ (∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card) + (D - 2) := by
    rw [← bipartite_sum_deg_eq H U₁ W₁]
    have hpt : ∀ u ∈ U₁, D - 3 ≤ (W₁ ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have hsp : H.degree u = (U₁ ∩ H.neighborFinset u).card + (W₁ ∩ H.neighborFinset u).card := hnbr_split S₁ u hu
      have hlt : (U₁ ∩ insert u (H.neighborFinset u)).card < 5 := hterm1 u (Finset.mem_sdiff.mp hu).1
      have hnot : u ∉ U₁ ∩ H.neighborFinset u := fun h => H.loopless.irrefl u ((mem_neighborFinset ..).mp (Finset.mem_inter.mp h).2)
      have heq : U₁ ∩ insert u (H.neighborFinset u) = insert u (U₁ ∩ H.neighborFinset u) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hw, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨hw, h2⟩
        · rintro (rfl | ⟨hw, h2⟩); exact ⟨hu, Or.inl rfl⟩; exact ⟨hw, Or.inr h2⟩
      rw [heq, Finset.card_insert_of_notMem hnot] at hlt
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp hu).1
      have hsub := Nat.add_sub_of_le hle
      have hsub3 := Nat.add_sub_of_le (show 3 ≤ D by linarith only [hD])
      linarith only [hsp, hlt, hsub, hsub3]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
    have hd := hHdef U₁ Finset.sdiff_subset; linarith only [hs, hd]
  have hU₂_e_lb : (D - 2) * U₂.card ≤ (∑ w ∈ W₂, (U₂ ∩ H.neighborFinset w).card) + (D - 2) := by
    rw [← bipartite_sum_deg_eq H U₂ W₂]
    have hpt : ∀ u ∈ U₂, D - 2 ≤ (W₂ ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have hsp : H.degree u = (U₂ ∩ H.neighborFinset u).card + (W₂ ∩ H.neighborFinset u).card := hnbr_split S₂ u hu
      have hlt : (U₂ ∩ insert u (H.neighborFinset u)).card < 4 := hterm2 u (Finset.mem_sdiff.mp hu).1
      have hnot : u ∉ U₂ ∩ H.neighborFinset u := fun h => H.loopless.irrefl u ((mem_neighborFinset ..).mp (Finset.mem_inter.mp h).2)
      have heq : U₂ ∩ insert u (H.neighborFinset u) = insert u (U₂ ∩ H.neighborFinset u) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hw, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨hw, h2⟩
        · rintro (rfl | ⟨hw, h2⟩); exact ⟨hu, Or.inl rfl⟩; exact ⟨hw, Or.inr h2⟩
      rw [heq, Finset.card_insert_of_notMem hnot] at hlt
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp hu).1
      have hsub := Nat.add_sub_of_le hle
      have hsub2 := Nat.add_sub_of_le (show 2 ≤ D by linarith only [hD])
      linarith only [hsp, hlt, hsub, hsub2]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
    have hd := hHdef U₂ Finset.sdiff_subset; linarith only [hs, hd]
  have hU₂_e_ub : ∑ w ∈ W₂, (U₂ ∩ H.neighborFinset w).card ≤ 3 * W₂.card := by
    calc ∑ w ∈ W₂, (U₂ ∩ H.neighborFinset w).card
        ≤ ∑ _w ∈ W₂, 3 := Finset.sum_le_sum (fun w hw => by
          have hwK : w ∈ K_star := (Finset.union_subset hS₂K (Finset.filter_subset ..)) (Finset.mem_sdiff.mp hw).1
          have hlt : (U₂ ∩ insert w (H.neighborFinset w)).card < 4 := hterm2 w hwK
          have hsub : U₂ ∩ H.neighborFinset w ⊆ U₂ ∩ insert w (H.neighborFinset w) :=
            Finset.inter_subset_inter_left (Finset.subset_insert ..)
          have hc := Finset.card_le_card hsub; linarith only [hlt, hc])
      _ = 3 * W₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU₃_e_lb : (D - 1) * (2 * p) + D * q ≤ (∑ w ∈ W₃, (U₃ ∩ H.neighborFinset w).card) + (D - 2) := by
    rw [← bipartite_sum_deg_eq H U₃ W₃]
    have hpt : ∀ u ∈ U₃, (if u ∈ P_v then D - 1 else D) ≤ (W₃ ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have hsp : H.degree u = (U₃ ∩ H.neighborFinset u).card + (W₃ ∩ H.neighborFinset u).card := hnbr_split S₃ u hu
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp hu).1
      have hsub := Nat.add_sub_of_le hle
      have hsub1 := Nat.add_sub_of_le (show 1 ≤ D by linarith only [hD])
      split_ifs with huP
      · have h1 := (Finset.mem_filter.mp huP).2; linarith only [hsp, hsub, hsub1, h1]
      · have h0 := hIq_deg0 u (Finset.mem_sdiff.mpr ⟨hu, huP⟩); linarith only [hsp, hsub, h0]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hs
    have hlhs : ∑ u ∈ U₃, (if u ∈ P_v then D - 1 else D) = (D - 1) * (2 * p) + D * q := by
      have hdisj : Disjoint P_v I_q := Finset.disjoint_sdiff
      have hunion : P_v ∪ I_q = U₃ := Finset.union_sdiff_of_subset (Finset.filter_subset ..)
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ u ∈ P_v, (if u ∈ P_v then D - 1 else D) = (D - 1) * (2 * p) := by
        rw [Finset.sum_congr rfl (fun u hu => if_pos hu), Finset.sum_const, smul_eq_mul, mul_comm, hSP_card]
      have h2 : ∑ u ∈ I_q, (if u ∈ P_v then D - 1 else D) = D * q := by
        rw [Finset.sum_congr rfl (fun u hu => if_neg (Finset.mem_sdiff.mp hu).2), Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    rw [hlhs] at hs
    have hd := hHdef U₃ Finset.sdiff_subset; linarith only [hs, hd]
  have hU₃_e_ub : ∑ w ∈ W₃, (U₃ ∩ H.neighborFinset w).card ≤ 2 * W₃.card := by
    calc ∑ w ∈ W₃, (U₃ ∩ H.neighborFinset w).card
        ≤ ∑ _w ∈ W₃, 2 := Finset.sum_le_sum (fun w hw => by
          have hwK : w ∈ K_star := (Finset.union_subset hS₃K (Finset.filter_subset ..)) (Finset.mem_sdiff.mp hw).1
          have hlt : (U₃ ∩ insert w (H.neighborFinset w)).card < 3 := hterm3 w hwK
          have hsub : U₃ ∩ H.neighborFinset w ⊆ U₃ ∩ insert w (H.neighborFinset w) :=
            Finset.inter_subset_inter_left (Finset.subset_insert ..)
          have hc := Finset.card_le_card hsub; linarith only [hlt, hc])
      _ = 2 * W₃.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hIq'_e_lb : D * q' ≤ (W₃ \ R₂).card + (D - 2) := by
    have hle_sum : ∑ u ∈ I_q', ((W₃ \ R₂) ∩ H.neighborFinset u).card ≤ (W₃ \ R₂).card := by
      rw [bipartite_sum_deg_eq H I_q' (W₃ \ R₂)]
      calc ∑ w ∈ W₃ \ R₂, (I_q' ∩ H.neighborFinset w).card
          ≤ ∑ _w ∈ W₃ \ R₂, 1 := Finset.sum_le_sum (fun w hw => hR₂_term w hw)
        _ = (W₃ \ R₂).card := by simp
    have hpt : ∀ u ∈ I_q', D ≤ ((W₃ \ R₂) ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have huI : u ∈ I_q := (Finset.mem_filter.mp hu).1
      have huU : u ∈ U₃ := (Finset.mem_sdiff.mp huI).1
      have hsp : H.degree u = (U₃ ∩ H.neighborFinset u).card + (W₃ ∩ H.neighborFinset u).card := hnbr_split S₃ u huU
      have h0 := hIq_deg0 u huI
      have hEq : (W₃ \ R₂) ∩ H.neighborFinset u = W₃ ∩ H.neighborFinset u := by
        ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset]
        constructor
        · rintro ⟨⟨hw, _⟩, huw⟩; exact ⟨hw, huw⟩
        · rintro ⟨hw, huw⟩
          exact ⟨⟨hw, fun hwR => (Finset.mem_filter.mp hu).2 w hwR huw.symm⟩, huw⟩
      rw [hEq]
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp huU).1
      have hsub := Nat.add_sub_of_le hle
      linarith only [hsp, h0, hsub]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
    have hd := hHdef I_q' (Finset.Subset.trans (Finset.filter_subset ..) (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
    linarith only [hs, hle_sum, hd]
  have hW₁_eq : s₁ + W₁.card + U₁.card = n := hpart_S S₁ hS₁K
  have hW₂_eq : s₁ + s₂ + W₂.card + U₂.card = n := by have h := hpart_S S₂ hS₂K; linarith only [h, hS₂_card]
  have hW₃_eq : s₁ + s₂ + s₃ + W₃.card + (2 * p + q) = n := by have h := hpart_S S₃ hS₃K; linarith only [h, hS₃_card, hU₃_part]
  have hW₄_eq : (W₃ \ R₂).card + r = W₃.card := Finset.card_sdiff_add_card_eq_card hR₂W
  have hU₂_ge : 3 * s₃ + 2 * p + 2 * r + q' ≤ U₂.card := by linarith only [hbd3, hU₃_part, hR₂_bd]
  have hU₁_ge : 4 * s₂ + 3 * s₃ + 2 * p + 2 * r + q' ≤ U₁.card := by linarith only [hbd2, hU₂_ge]
  -- Split `D = 4` vs `D ≥ 5`!
  refine ⟨S_final, hSfin_sub, ?_, hSfin_dom⟩
  by_cases hD4 : D = 4
  · subst hD4
    -- For `D = 4`, every `w ∈ W₁` has a neighbor in `S₁`, so `(U₁ ∩ H.neighborFinset w).card ≤ 3`!
    have hU₁_e_ub4 : ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card ≤ 3 * W₁.card := by
      calc ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card
          ≤ ∑ _w ∈ W₁, 3 := Finset.sum_le_sum (fun w hw => by
            have hwc : w ∈ cov S₁ := (Finset.mem_sdiff.mp hw).1
            have hw_notS : w ∉ S₁ := (Finset.mem_sdiff.mp hw).2
            have hwN : w ∈ K_star.filter (fun z => ∃ s ∈ S₁, H.Adj s z) :=
              (Finset.mem_union.mp hwc).elim (fun h => absurd h hw_notS) id
            obtain ⟨hwK, s, hsS, hsw⟩ := Finset.mem_filter.mp hwN
            have hsub : U₁ ∩ H.neighborFinset w ⊆ (H.neighborFinset w).erase s := fun z hz => by
              rw [Finset.mem_erase, mem_neighborFinset]
              exact ⟨fun hzs => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).2 (Finset.mem_union_left _ (hzs ▸ hsS)),
                (mem_neighborFinset ..).mp (Finset.mem_inter.mp hz).2⟩
            have hs_in : s ∈ H.neighborFinset w := (mem_neighborFinset ..).mpr hsw.symm
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hs_in, H.card_neighborFinset_eq_degree] at hc
            have hle := hHdeg_leD w hwK
            exact le_trans hc (Nat.sub_le_sub_right hle 1))
        _ = 3 * W₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- The 5 inequalities for `D = 4`:
    have hE1 : 3 * s₁ + 16 * s₂ + 12 * s₃ + 8 * p + 8 * r + 4 * q' ≤ 3 * n + 2 := by
      linarith only [hU₁_e_lb, hU₁_e_ub4, hW₁_eq, hU₁_ge]
    have hE2 : 3 * s₁ + 3 * s₂ + 15 * s₃ + 10 * p + 10 * r + 5 * q' ≤ 3 * n + 2 := by
      linarith only [hU₂_e_lb, hU₂_e_ub, hW₂_eq, hU₂_ge]
    have hE3 : s₁ + s₂ + s₃ + 5 * p + 6 * r + 3 * q' ≤ n + 1 := by
      have h2 : 2 * (s₁ + s₂ + s₃ + 5 * p + 6 * r + 3 * q') ≤ 2 * (n + 1) := by
        linarith only [hU₃_e_lb, hU₃_e_ub, hW₃_eq, hR₂_bd]
      linarith only [h2]
    have hE4 : s₁ + s₂ + s₃ + 2 * p + 3 * r + 5 * q' ≤ n + 2 := by
      linarith only [hIq'_e_lb, hW₄_eq, hW₃_eq, hR₂_bd]
    -- Weighted sum `(7, 9, 85, 22, 67)` gives `559 * S_final.card ≤ 222 * n + 188`, hence `5 * S_final.card ≤ 2 * n + 1`!
    have hcomb : 559 * S_final.card ≤ 222 * n + 188 := by
      linarith only [hSfin_card, hE1, hE2, hI1, hE3, hE4]
    have h5 : 559 * (5 * S_final.card) < 559 * (2 * n + 2) := by linarith only [hcomb]
    have hlt := Nat.lt_of_mul_lt_mul_left h5
    linarith only [hlt]
  · -- `D ≥ 5`:
    have hD5 : 5 ≤ D := Nat.succ_le_of_lt (lt_of_le_of_ne hD (Ne.symm hD4))
    have hU₁_e_ub5 : ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card ≤ 4 * W₁.card := by
      calc ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card
          ≤ ∑ _w ∈ W₁, 4 := Finset.sum_le_sum (fun w hw => by
            have hwK : w ∈ K_star := (Finset.union_subset hS₁K (Finset.filter_subset ..)) (Finset.mem_sdiff.mp hw).1
            have hlt : (U₁ ∩ insert w (H.neighborFinset w)).card < 5 := hterm1 w hwK
            have hsub : U₁ ∩ H.neighborFinset w ⊆ U₁ ∩ insert w (H.neighborFinset w) :=
              Finset.inter_subset_inter_left (Finset.subset_insert ..)
            have hc := Finset.card_le_card hsub; linarith only [hlt, hc])
        _ = 4 * W₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Zero-`D`-dependence reductions for `D ≥ 5`!
    have hD5_add : ∀ a b : ℕ, a ≤ b → a + (b - a) = b := fun a b h => Nat.add_sub_of_le h
    have hD5_sub1 : (D - 3) + 1 = D - 2 := by
      have h1 := hD5_add 3 D (by linarith only [hD5])
      have h2 := hD5_add 2 D (by linarith only [hD5])
      linarith only [h1, h2]
    have hD5_sub3 : (D - 5) + 3 = D - 2 := by
      have h1 := hD5_add 5 D hD5
      have h2 := hD5_add 2 D (by linarith only [hD5])
      linarith only [h1, h2]
    have hD5_sub4 : 4 + (D - 5) = D - 1 := by
      have h1 := hD5_add 5 D hD5
      have h2 := hD5_add 1 D (by linarith only [hD5])
      linarith only [h1, h2]
    have hD5_sub5 : 5 + (D - 5) = D := hD5_add 5 D hD5
    have hD5_ge2 : 2 ≤ D - 3 := by
      have h1 := hD5_add 3 D (by linarith only [hD5]); linarith only [h1, hD5]
    have hD5_ge3 : 3 ≤ D - 2 := by
      have h1 := hD5_add 2 D (by linarith only [hD5]); linarith only [h1, hD5]
    have hD5_1 : 2 * U₁.card ≤ 4 * W₁.card + 3 := by
      by_cases h0 : U₁.card = 0
      · rw [h0]; linarith only []
      · have hpos : 1 ≤ U₁.card := Nat.pos_of_ne_zero h0
        have h1 : 2 * (U₁.card - 1) ≤ (D - 3) * (U₁.card - 1) := Nat.mul_le_mul_right _ hD5_ge2
        have h2 : (D - 3) * U₁.card = (D - 3) * (U₁.card - 1) + (D - 3) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have h4 : 2 * (U₁.card - 1) + 2 = 2 * U₁.card := by
          have := Nat.sub_add_cancel hpos; linarith only [this]
        linarith only [hU₁_e_lb, hU₁_e_ub5, h1, h2, hD5_sub1, h4]
    have hD5_2 : 3 * U₂.card ≤ 3 * W₂.card + 3 := by
      by_cases h0 : U₂.card = 0
      · rw [h0]; linarith only []
      · have hpos : 1 ≤ U₂.card := Nat.pos_of_ne_zero h0
        have h1 : 3 * (U₂.card - 1) ≤ (D - 2) * (U₂.card - 1) := Nat.mul_le_mul_right _ hD5_ge3
        have h2 : (D - 2) * U₂.card = (D - 2) * (U₂.card - 1) + (D - 2) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have h4 : 3 * (U₂.card - 1) + 3 = 3 * U₂.card := by
          have := Nat.sub_add_cancel hpos; linarith only [this]
        linarith only [hU₂_e_lb, hU₂_e_ub, h1, h2, h4]
    have hD5_3 : 8 * p + 5 * q ≤ 2 * W₃.card + 3 := by
      by_cases h0 : 2 * p + q = 0
      · have hp0 : p = 0 := by linarith only [h0]
        have hq0 : q = 0 := by linarith only [h0]
        rw [hp0, hq0]; linarith only []
      · have hpos : 1 ≤ 2 * p + q := Nat.pos_of_ne_zero h0
        have h1 : (D - 5) * 1 ≤ (D - 5) * (2 * p + q) := Nat.mul_le_mul_left _ hpos
        have h2a : (D - 1) * (2 * p) = 4 * (2 * p) + (D - 5) * (2 * p) := by
          rw [← Nat.add_mul, hD5_sub4]
        have h2b : D * q = 5 * q + (D - 5) * q := by
          rw [← Nat.add_mul, hD5_sub5]
        have h2c : (D - 5) * (2 * p + q) = (D - 5) * (2 * p) + (D - 5) * q := Nat.mul_add ..
        linarith only [hU₃_e_lb, hU₃_e_ub, h1, h2a, h2b, h2c, hD5_sub3]
    have hD5_4 : 5 * q' ≤ (W₃ \ R₂).card + 3 := by
      by_cases h0 : q' = 0
      · rw [h0]; linarith only []
      · have hpos : 1 ≤ q' := Nat.pos_of_ne_zero h0
        have h1 : (D - 5) * 1 ≤ (D - 5) * q' := Nat.mul_le_mul_left _ hpos
        have h2 : D * q' = 5 * q' + (D - 5) * q' := by
          rw [← Nat.add_mul, hD5_sub5]
        linarith only [hIq'_e_lb, h1, h2, hD5_sub3]
    have hE1 : 2 * s₁ + 12 * s₂ + 9 * s₃ + 6 * p + 6 * r + 3 * q' ≤ 2 * n + 1 := by
      have h2 : 2 * (2 * s₁ + 12 * s₂ + 9 * s₃ + 6 * p + 6 * r + 3 * q') < 2 * (2 * n + 2) := by
        linarith only [hD5_1, hW₁_eq, hU₁_ge]
      have hlt := Nat.lt_of_mul_lt_mul_left h2
      linarith only [hlt]
    have hE2 : s₁ + s₂ + 6 * s₃ + 4 * p + 4 * r + 2 * q' ≤ n + 1 := by
      have h3 : 3 * (s₁ + s₂ + 6 * s₃ + 4 * p + 4 * r + 2 * q') ≤ 3 * (n + 1) := by
        linarith only [hD5_2, hW₂_eq, hU₂_ge]
      linarith only [h3]
    have hE3 : 2 * s₁ + 2 * s₂ + 2 * s₃ + 12 * p + 14 * r + 7 * q' ≤ 2 * n + 3 := by
      linarith only [hD5_3, hW₃_eq, hR₂_bd]
    have hE4 : s₁ + s₂ + s₃ + 2 * p + 3 * r + 6 * q' ≤ n + 3 := by
      linarith only [hD5_4, hW₄_eq, hW₃_eq, hR₂_bd]
    -- Weighted sum `(1, 1, 9, 1, 5)` gives `49 * S_final.card ≤ 19 * n + 20`, hence `5 * S_final.card ≤ 2 * n + 1`!
    have hcomb : 49 * S_final.card ≤ 19 * n + 20 := by
      linarith only [hSfin_card, hE1, hE2, hI1, hE3, hE4]
    have hn1 : 1 ≤ n := by have h := hK.hge; linarith only [h]
    have h5 : 49 * (5 * S_final.card) < 49 * (2 * n + 2) := by linarith only [hcomb, hn1]
    have hlt := Nat.lt_of_mul_lt_mul_left h5
    linarith only [hlt]

/-- **Partial-Coverage Corollary of `oddDegDComp_domination_two_fifths`**:
For ANY `OddDegDComp G D K_star` (`4 ≤ D`) and ANY `m : ℕ`, there exists a subgraph
`R ≤ inducedOn G K_star` with `matchingNum R ≤ m` such that `A := K_star.filter (fun v => R.degree v = 0)`
satisfies:
1. If `2 * K_star.card + 1 ≤ 5 * m`, then `A = ∅` (so EVERY `v ∈ K_star` has `R.degree v ≥ 1`!).
2. In general, `2 * A.card + 5 * m ≤ 2 * K_star.card + 1`! -/
theorem oddDegDComp_partial_cover_bound {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) (m : ℕ) :
    ∃ R : SimpleGraph (Fin N), R ≤ inducedOn G K_star ∧ matchingNum R ≤ m ∧
      (2 * K_star.card + 1 ≤ 5 * m → ∀ v ∈ K_star, 1 ≤ R.degree v) ∧
      2 * (K_star.filter (fun v => R.degree v = 0)).card ≤ 2 * K_star.card + 1 - 5 * m := by
  obtain ⟨S, hSK, hS_card, hS_dom⟩ := oddDegDComp_domination_two_fifths hD hK
  set H := inducedOn G K_star
  -- Every `v ∈ K_star` has `H.degree v ≥ 2 ≥ 1` (since `bdryDef ≤ D - 2`).
  have hHdeg_pos : ∀ v ∈ K_star, 1 ≤ H.degree v := fun v hv => by
    have hpt : H.degree v = degIn G K_star v := by
      rw [← H.card_neighborFinset_eq_degree]; unfold degIn; congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨hw, hadj⟩ => ⟨hv, hw, hadj⟩⟩
    have hdef : D - degIn G K_star v ≤ bdryDef G D K_star :=
      Finset.single_le_sum (f := fun u => D - degIn G K_star u) (fun _ _ => Nat.zero_le _) hv
    have := hK.hb_le; omega
  -- Helper: given any `S' ⊆ S`, `R(S')` = all edges of `H` touching `S'` has `ν(R(S')) ≤ S'.card`
  -- and covers every `v ∈ S'` and every `v ∈ K_star` adjacent to `S'`.
  let mkR : Finset (Fin N) → SimpleGraph (Fin N) := fun S' =>
    { Adj := fun x y => H.Adj x y ∧ (x ∈ S' ∨ y ∈ S')
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  have hmkR_le : ∀ S', mkR S' ≤ H := fun _ _ _ h => h.1
  have hmkR_nu : ∀ S', matchingNum (mkR S') ≤ S'.card := fun S' => by
    obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (mkR S')
    have hsub : M.edgeFinset ⊆ S'.biUnion (fun s => (M.neighborFinset s).image (fun w => s(s, w))) := by
      intro e he; induction e using Sym2.ind with | _ x y =>
      have hMxy := mem_edgeFinset.mp he
      rcases (hMle hMxy).2 with hx | hy
      · exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩⟩
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_biUnion_le.trans (by
      calc ∑ s ∈ S', ((M.neighborFinset s).image (fun w => s(s, w))).card
          ≤ ∑ s ∈ S', (M.neighborFinset s).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ ≤ ∑ _s ∈ S', 1 := Finset.sum_le_sum (fun s _ => by rw [M.card_neighborFinset_eq_degree]; exact hMdeg s)
        _ = S'.card := by simp))
    have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hmkR_deg : ∀ S' : Finset (Fin N), S' ⊆ K_star → ∀ v ∈ K_star,
      (v ∈ S' ∨ ∃ s ∈ S', G.Adj s v) → 1 ≤ @SimpleGraph.degree _ (mkR S') v _ := fun S' hS'K v hvK hcov => by
    rw [← (mkR S').card_neighborFinset_eq_degree]
    rcases hcov with hvS' | ⟨s, hsS', hsv⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; exact hHdeg_pos v hvK : 0 < (H.neighborFinset v).card)
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset ..).mpr ⟨(mem_neighborFinset ..).mp hw, Or.inl hvS'⟩⟩
    · exact Finset.card_pos.mpr ⟨s, (mem_neighborFinset ..).mpr ⟨⟨hvK, hS'K hsS', hsv.symm⟩, Or.inr hsS'⟩⟩
  by_cases hm_ge : S.card ≤ m
  · refine ⟨mkR S, hmkR_le S, le_trans (hmkR_nu S) hm_ge,
      fun _ v hvK => by convert hmkR_deg S hSK v hvK (hS_dom v hvK), ?_⟩
    have hemp : K_star.filter (fun v => (mkR S).degree v = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      have hpos : 1 ≤ (mkR S).degree v := by convert hmkR_deg S hSK v (Finset.mem_filter.mp hv).1 (hS_dom v (Finset.mem_filter.mp hv).1)
      have h0 := (Finset.mem_filter.mp hv).2; omega
    have hzero : 2 * (K_star.filter (fun v => (mkR S).degree v = 0)).card ≤ 2 * K_star.card + 1 - 5 * m := by
      rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    convert hzero
  · -- `m < S.card`: partition `K_star` by `assign : K_star → S` and pick the `m` largest fibers!
    push Not at hm_ge
    let assign : Fin N → Fin N := fun v =>
      if hv : v ∈ S then v
      else if h : ∃ s ∈ S, G.Adj s v then Classical.choose h
      else v
    let fiber : Fin N → Finset (Fin N) := fun s => K_star.filter (fun v => assign v = s)
    have hassign_in : ∀ v ∈ K_star, assign v ∈ S := fun v hv => by
      dsimp only [assign]
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS]; exact hvS
      · rw [dif_neg hvS]
        have hex : ∃ s ∈ S, G.Adj s v := (hS_dom v hv).elim (fun h => absurd h hvS) id
        rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hsum_fib : ∑ s ∈ S, (fiber s).card = K_star.card := by
      rw [← Finset.card_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr (fun v hv1 hv2 =>
        hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)))]
      congr 1; ext v; simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨assign v, hassign_in v hv, hv, rfl⟩⟩
    -- Pick `S' ⊆ S` of size `m` maximizing `∑ s ∈ S', (fiber s).card` → `S.card * ∑_{S'} ≥ m * ∑_S`!
    have hex_S' : ∃ S' : Finset (Fin N), S' ⊆ S ∧ S'.card = m ∧
        m * K_star.card ≤ S.card * ∑ s ∈ S', (fiber s).card := by
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
      · have hne_P : (S.powersetCard m).Nonempty := by
          obtain ⟨S₀, hS₀sub, hS₀c⟩ := Finset.exists_subset_card_eq (le_of_lt hm_ge)
          exact ⟨S₀, Finset.mem_powersetCard.mpr ⟨hS₀sub, hS₀c⟩⟩
        obtain ⟨S', hS'P, hS'max⟩ := Finset.exists_max_image (S.powersetCard m) (fun T => ∑ s ∈ T, (fiber s).card) hne_P
        rcases Finset.mem_powersetCard.mp hS'P with ⟨hS'sub, hS'card⟩
        refine ⟨S', hS'sub, hS'card, ?_⟩
        have htot_eq : ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card =
            Nat.choose (S.card - 1) (m - 1) * K_star.card := by
          rw [← hsum_fib]
          have hswap : ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card =
              ∑ s ∈ S, ((S.powersetCard m).filter (fun T => s ∈ T)).card * (fiber s).card := by
            trans ∑ T ∈ S.powersetCard m, ∑ s ∈ S, (if s ∈ T then (fiber s).card else 0)
            · refine Finset.sum_congr rfl (fun T hT => ?_)
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          congr 1
          have hbij : (S.powersetCard m).filter (fun T => s ∈ T) =
              ((S.erase s).powersetCard (m - 1)).image (insert s) := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
            constructor
            · rintro ⟨⟨hTS, hTc⟩, hsT⟩
              refine ⟨T.erase s, ⟨Finset.erase_subset_erase s hTS, by rw [Finset.card_erase_of_mem hsT, hTc]⟩,
                Finset.insert_erase hsT⟩
            · rintro ⟨T', ⟨hT'S, hT'c⟩, rfl⟩
              have hs_not : s ∉ T' := fun h => (Finset.mem_erase.mp (hT'S h)).1 rfl
              exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hs, Finset.Subset.trans hT'S (Finset.erase_subset s S)⟩,
                by rw [Finset.card_insert_of_notMem hs_not, hT'c]; omega⟩, Finset.mem_insert_self s T'⟩
          rw [hbij, Finset.card_image_of_injOn (fun T₁ hT₁ T₂ hT₂ hEq => by
            have h1 : s ∉ T₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
            have h2 : s ∉ T₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
            have := congrArg (fun X => X.erase s) hEq
            rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this),
            Finset.card_powersetCard, Finset.card_erase_of_mem hs]
        have hle_max : ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card ≤
            (S.powersetCard m).card * ∑ s ∈ S', (fiber s).card := by
          calc ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card
              ≤ ∑ _T ∈ S.powersetCard m, ∑ s ∈ S', (fiber s).card := Finset.sum_le_sum hS'max
            _ = (S.powersetCard m).card * ∑ s ∈ S', (fiber s).card := by rw [Finset.sum_const, smul_eq_mul]
        rw [htot_eq, Finset.card_powersetCard] at hle_max
        have hch_id : m * Nat.choose S.card m = S.card * Nat.choose (S.card - 1) (m - 1) := by
          have h1 := Nat.add_one_mul_choose_eq (S.card - 1) (m - 1)
          rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h1
          linarith only [h1]
        have hch_pos : 0 < Nat.choose S.card m := Nat.choose_pos (le_of_lt hm_ge)
        have hmul : Nat.choose S.card m * (m * K_star.card) ≤
            Nat.choose S.card m * (S.card * ∑ s ∈ S', (fiber s).card) := by
          calc Nat.choose S.card m * (m * K_star.card)
              = (m * Nat.choose S.card m) * K_star.card := by ring
            _ = S.card * (Nat.choose (S.card - 1) (m - 1) * K_star.card) := by rw [hch_id]; ring
            _ ≤ S.card * (Nat.choose S.card m * ∑ s ∈ S', (fiber s).card) := Nat.mul_le_mul_left _ hle_max
            _ = Nat.choose S.card m * (S.card * ∑ s ∈ S', (fiber s).card) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hch_pos
    obtain ⟨S', hS'sub, hS'card, hS'avg⟩ := hex_S'
    have hS'K : S' ⊆ K_star := Finset.Subset.trans hS'sub hSK
    refine ⟨mkR S', hmkR_le S', le_trans (hmkR_nu S') (le_of_eq hS'card),
      fun h5m => absurd h5m (by omega), ?_⟩
    set A := K_star.filter (fun v => (mkR S').degree v = 0)
    have hcov_sub : S'.biUnion fiber ⊆ K_star \ A := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨s, hsS', hvf⟩
      rcases Finset.mem_filter.mp hvf with ⟨hvK, hassign⟩
      refine Finset.mem_sdiff.mpr ⟨hvK, fun h0 => ?_⟩
      have hdeg0 := (Finset.mem_filter.mp h0).2
      have hcov_v : v ∈ S' ∨ ∃ s' ∈ S', G.Adj s' v := by
        dsimp only [assign] at hassign
        by_cases hvS : v ∈ S
        · rw [dif_pos hvS] at hassign; exact Or.inl (hassign ▸ hsS')
        · rw [dif_neg hvS] at hassign
          have hex : ∃ s' ∈ S, G.Adj s' v := (hS_dom v hvK).elim (fun h => absurd h hvS) id
          rw [dif_pos hex] at hassign
          exact Or.inr ⟨s, hsS', hassign ▸ (Classical.choose_spec hex).2⟩
      have hpos : 1 ≤ (mkR S').degree v := by convert hmkR_deg S' hS'K v hvK hcov_v
      exact absurd hdeg0 (Nat.ne_of_gt hpos)
    have hcov_card : ∑ s ∈ S', (fiber s).card = (S'.biUnion fiber).card := by
      rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr (fun v hv1 hv2 =>
        hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)))]
    have hA_le : (∑ s ∈ S', (fiber s).card) + A.card ≤ K_star.card := by
      have h1 := Finset.card_le_card hcov_sub
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => (mkR S').degree v = 0) K_star)
      change (K_star \ A).card + A.card = K_star.card at h2
      linarith only [h1, h2, hcov_card]
    have hKpos : 0 < K_star.card := by have h := hK.hge; linarith only [h]
    have h5step : 5 * m * K_star.card ≤ (2 * K_star.card + 1) * (K_star.card - A.card) := by
      calc 5 * m * K_star.card = 5 * (m * K_star.card) := by ring
        _ ≤ 5 * (S.card * ∑ s ∈ S', (fiber s).card) := Nat.mul_le_mul_left 5 hS'avg
        _ = (5 * S.card) * ∑ s ∈ S', (fiber s).card := by ring
        _ ≤ (2 * K_star.card + 1) * (K_star.card - A.card) :=
          Nat.mul_le_mul hS_card (Nat.le_sub_of_add_le hA_le)
    have hA_leK : A.card ≤ K_star.card := Finset.card_le_card (Finset.filter_subset ..)
    have hmul_sub : (2 * K_star.card + 1) * (K_star.card - A.card) + (2 * K_star.card + 1) * A.card =
        (2 * K_star.card + 1) * K_star.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hA_leK]
    have hmul_A : K_star.card * (2 * A.card + 5 * m) ≤ K_star.card * (2 * K_star.card + 1) := by
      nlinarith only [h5step, hmul_sub]
    have hres := Nat.le_of_mul_le_mul_left hmul_A hKpos
    have hres' : 2 * A.card ≤ 2 * K_star.card + 1 - 5 * m := Nat.le_sub_of_add_le hres
    convert hres'

end Erdos561
