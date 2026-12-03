module

public import Erdos561.Gap3.Core.Gap3CaseITools
public import Erdos561.Gap2.Core.Gap2LPDual
public import Erdos561.Gap2.Core.Gap2Tools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Exact `k = 0` Layer Classification Relative to `(a_top, b_top)` -/

/-- Exact `k = 0` `shiftFam` layer classification relative to `(a_top, b_top) ∈ F`
with `a_top[0] = a₁ ≥ 3`, `b_top[0] = b₁ ≥ 3`, `a₁ + b₁ = D + 2`. -/
theorem shiftFam_k0_layer_cases {D a₁ b₁ : ℕ} (_ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁)
    (hab : a₁ + b₁ = D + 2)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁) :
    let F := shiftFam n m d S 0
    layerW F 1 = a_top.length + b_top.length - 1 ∧
    ∀ h ∈ Finset.Icc 1 D,
      (∃ u v, 1 ≤ u ∧ u ≤ a₁ ∧ 1 ≤ v ∧ v ≤ b₁ ∧ u + v = h + 1 ∧
        layerW F h = countGe a_top u + countGe b_top v - 1) ∨
      (∃ x ∈ S, ∃ u v,
        let ax := n.drop x
        let bx := m.drop (d - x)
        (ax, bx) ∈ F ∧ b₁ < h ∧ 1 ≤ u ∧ 1 ≤ v ∧ b₁ < v ∧ u + v = h + 1 ∧
        1 ≤ countGe ax u ∧ 1 ≤ countGe bx v ∧
        layerW F h = countGe ax u + countGe bx v - 1 ∧
        layerW F h ≤ countGe a_top u - 1 ∧
        layerW F h ≤ a_top.length - 1) ∨
      (∃ x ∈ S, ∃ u v,
        let ax := n.drop x
        let bx := m.drop (d - x)
        (ax, bx) ∈ F ∧ a₁ < h ∧ 1 ≤ u ∧ 1 ≤ v ∧ a₁ < u ∧ u + v = h + 1 ∧
        1 ≤ countGe ax u ∧ 1 ≤ countGe bx v ∧
        layerW F h = countGe ax u + countGe bx v - 1 ∧
        layerW F h ≤ countGe b_top v - 1 ∧
        layerW F h ≤ b_top.length - 1) := by
  intro F
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a hx0_b
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hx0_b
  have hx0_le : x0 ≤ d := hS x0 hx0S
  have hx0_lt_n : x0 < n.length := by
    have := isValidSeq_length_pos ha_val; rw [hx0_a, List.length_drop] at this; omega
  have hdx0_lt_m : d - x0 < m.length := by
    have := isValidSeq_length_pos hb_val; rw [hx0_b, List.length_drop] at this; omega
  have ha_len : a_top.length = n.length - x0 := by rw [hx0_a, List.length_drop]
  have hb_len : b_top.length = m.length - (d - x0) := by rw [hx0_b, List.length_drop]
  have hcg_a_eq : ∀ u, countGe a_top u = countGe n u - x0 := fun u => by
    rw [hx0_a]; exact ns_countGe_drop_antitone hn.2.2 x0 u
  have hcg_b_eq : ∀ v, countGe b_top v = countGe m v - (d - x0) := fun v => by
    rw [hx0_b]; exact ns_countGe_drop_antitone hm.2.2 (d - x0) v
  have hcg_n_gt : ∀ u, u ≤ a₁ → x0 < countGe n u := fun u hu => by
    have h1 : 0 < countGe a_top u := (getElem_ge_iff_lt_countGe ha_val.2.2
      (isValidSeq_length_pos ha_val) u).mp (by omega)
    have h2 := hcg_a_eq u; omega
  have hcg_m_gt : ∀ v, v ≤ b₁ → d - x0 < countGe m v := fun v hv => by
    have h1 : 0 < countGe b_top v := (getElem_ge_iff_lt_countGe hb_val.2.2
      (isValidSeq_length_pos hb_val) v).mp (by omega)
    have h2 := hcg_b_eq v; omega
  have hcg_n_le : ∀ u, a₁ < u → countGe n u ≤ x0 := fun u hu => by
    have h0 : countGe a_top u = 0 := by
      by_contra hne
      have := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) u).mpr (by omega)
      omega
    have h2 := hcg_a_eq u; omega
  have hcg_m_le : ∀ v, b₁ < v → countGe m v ≤ d - x0 := fun v hv => by
    have h0 : countGe b_top v = 0 := by
      by_contra hne
      have := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) v).mpr (by omega)
      omega
    have h2 := hcg_b_eq v; omega
  have hF_ne : F.Nonempty := ⟨(a_top, b_top), hmem⟩
  have hW1 : layerW F 1 = a_top.length + b_top.length - 1 := by
    have hlen_const : ∀ p ∈ F, p.1.length + p.2.length = a_top.length + b_top.length := fun p hp => by
      obtain ⟨_, x, hxS, c, hc, hpx, hpy⟩ := mem_shiftFam_iff.mp hp
      have hcz : c = 0 := by omega
      subst hcz
      rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hpx
      rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hpy
      have hxle := hS x hxS
      have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
      have hl1 : p.1.length = n.length - x := by rw [hpx, List.length_drop]
      have hl2 : p.2.length = m.length - (d - x) := by rw [hpy, List.length_drop]
      omega
    have hlenF : lenFam F = a_top.length + b_top.length - 1 := by
      unfold lenFam
      apply le_antisymm
      · exact Finset.sup_le (fun p hp => by have := hlen_const p hp; omega)
      · exact Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hmem
    unfold layerW
    have hall : (Finset.Icc 2 (lenFam F + 1)).filter (fun j => 1 ≤ ellFam F j) = Finset.Icc 2 (lenFam F + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      intro ⟨hj2, hj_hi⟩
      have h1 : 1 ≤ ellPair a_top b_top j := by
        set i0 := min (a_top.length - 1) (j - 2)
        set k0 := j - 2 - i0
        have ha_pos := isValidSeq_length_pos ha_val; have hb_pos := isValidSeq_length_pos hb_val
        have hi0 : i0 < a_top.length := by omega
        have hk0 : k0 < b_top.length := by omega
        have hpos1 := isValidSeq_pos ha_val ⟨i0, hi0⟩
        have hpos2 := isValidSeq_pos hb_val ⟨k0, hk0⟩
        have hle := le_ell_of_add (n := fun r => a_top[r]) (m := fun r => b_top[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
        change a_top[i0]'hi0 + b_top[k0]'hk0 - 1 ≤ ellPair a_top b_top j at hle
        have h1' : 1 ≤ a_top[i0]'hi0 := hpos1
        have h2' : 1 ≤ b_top[k0]'hk0 := hpos2
        omega
      exact le_trans h1 (Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 j) hmem)
    rw [hall, Nat.card_Icc, hlenF]
    have ha_pos := isValidSeq_length_pos ha_val; have hb_pos := isValidSeq_length_pos hb_val
    omega
  refine ⟨hW1, fun h hh => ?_⟩
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hhD : h ≤ D := (Finset.mem_Icc.mp hh).2
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hF_ne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  have hWh_eq : layerW F h = layerW ({p} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF_val h (by omega), hpmax]
  have hWh_pos : 1 ≤ layerW ({p} : Finset (List ℕ × List ℕ)) h := by
    rw [← hWh_eq]
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem
    have hge_top : 1 ≤ layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) h := by
      have ha1_pos := isValidSeq_length_pos ha_val
      have hb1_pos := isValidSeq_length_pos hb_val
      have hell2 : D + 1 ≤ ellPair a_top b_top 2 := by
        have h0 := le_ell_of_add (n := fun i => a_top[i]) (m := fun j => b_top[j]) ⟨0, ha1_pos⟩ ⟨0, hb1_pos⟩ rfl
        change a_top[0]'ha1_pos + b_top[0]'hb1_pos - 1 ≤ ellPair a_top b_top 2 at h0
        omega
      unfold layerW
      have hlen : 1 ≤ lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) := by
        have := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1)
          (Finset.mem_singleton_self (a_top, b_top))
        change a_top.length + b_top.length - 1 ≤ lenFam {(a_top, b_top)} at this
        omega
      exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
        unfold ellFam; simp only [Finset.sup_singleton]; omega⟩⟩
    rw [layerW_eq_sup_singleton hF_val h (by omega)]
    exact le_trans hge_top hle
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hF_val p hp).1 (hF_val p hp).2 (by omega) hWh_pos
  obtain ⟨_, x, hxS, c, hc, hpx, hpy⟩ := mem_shiftFam_iff.mp hp
  have hcz : c = 0 := by omega
  subst hcz
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hpx
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hpy
  have hxle := hS x hxS
  have hcg_px : countGe p.1 u = countGe n u - x := by rw [hpx]; exact ns_countGe_drop_antitone hn.2.2 x u
  have hcg_py : countGe p.2 v = countGe m v - (d - x) := by rw [hpy]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hsum_eq : countGe p.1 u + countGe p.2 v - 1 = countGe n u + countGe m v - d - 1 := by omega
  by_cases huv_in : u ≤ a₁ ∧ v ≤ b₁
  · left
    have h1 := hcg_n_gt u huv_in.1
    have h2 := hcg_m_gt v huv_in.2
    have h3 := hcg_a_eq u
    have h4 := hcg_b_eq v
    refine ⟨u, v, hu1, huv_in.1, hv1, huv_in.2, huv, ?_⟩
    rw [hWh_eq, hWeq, hsum_eq]; omega
  · by_cases hv_gt : b₁ < v
    · right; left
      have hm_le := hcg_m_le v hv_gt
      have h_a_ge : countGe a_top u ≤ a_top.length := by
        rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a_top.length => u ≤ a_top[i]))
      have h_ax_eq : p.1 = n.drop x := hpx
      have h_bx_eq : p.2 = m.drop (d - x) := hpy
      have hmem_x : (n.drop x, m.drop (d - x)) ∈ F := by rw [← h_ax_eq, ← h_bx_eq]; exact hp
      have h_le_a : countGe n u + countGe m v - d - 1 ≤ countGe a_top u - 1 := by
        have := hcg_a_eq u; omega
      refine ⟨x, hxS, u, v, hmem_x, by omega, hu1, hv1, hv_gt, huv,
        by rw [← h_ax_eq]; exact hAu, by rw [← h_bx_eq]; exact hBv,
        by rw [← h_ax_eq, ← h_bx_eq, hWh_eq, hWeq],
        by rw [hWh_eq, hWeq, hsum_eq]; exact h_le_a,
        by rw [hWh_eq, hWeq, hsum_eq]; omega⟩
    · right; right
      have hu_gt : a₁ < u := by omega
      have hn_le := hcg_n_le u hu_gt
      have h_b_ge : countGe b_top v ≤ b_top.length := by
        rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b_top.length => v ≤ b_top[i]))
      have h_ax_eq : p.1 = n.drop x := hpx
      have h_bx_eq : p.2 = m.drop (d - x) := hpy
      have hmem_x : (n.drop x, m.drop (d - x)) ∈ F := by rw [← h_ax_eq, ← h_bx_eq]; exact hp
      have h_le_b : countGe n u + countGe m v - d - 1 ≤ countGe b_top v - 1 := by
        have := hcg_b_eq v; omega
      refine ⟨x, hxS, u, v, hmem_x, by omega, hu1, hv1, hu_gt, huv,
        by rw [← h_ax_eq]; exact hAu, by rw [← h_bx_eq]; exact hBv,
        by rw [← h_ax_eq, ← h_bx_eq, hWh_eq, hWeq],
        by rw [hWh_eq, hWeq, hsum_eq]; exact h_le_b,
        by rw [hWh_eq, hWeq, hsum_eq]; omega⟩

/-! ### 2. Universal `D`-Star Count Bound (`R = ⊥`) & Layer-`D` `C_b` Bound -/

/-- If `G → (a_x, b_x)` (`a_x` valid), `Ks` are pairwise disjoint odd `D`-components, and
`Δ(H) ≤ D - 1`, then `countGe b_x D ≤ X.card + ∑_{K ∈ Ks.toFinset} gap2Q (K.card / 2) (bdryDef G D K) D`. -/
theorem countGe_D_le_sum_qD {N D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (_hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    countGe bx D ≤ X.card + ∑ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D := by
  have hblue : (starForestL bx).IsContained G := by
    rcases hArr ⊥ bot_le with hred | hb
    · exfalso
      obtain ⟨c⟩ := hred
      have h0 : 0 < ax.length := isValidSeq_length_pos hax
      have hpos : 0 < ax[0]'h0 := isValidSeq_pos hax ⟨0, h0⟩
      exact c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) ⟨0, h0⟩ ⟨0, hpos⟩)
    · simpa using hb
  obtain ⟨c⟩ := hblue
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Big := (Finset.univ : Finset (Fin bx.length)).filter (fun i => D ≤ bx[i])
  set I_X := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X)
  have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
  set J := Big \ I_X
  have hJ_ctr : ∀ i ∈ J, ∃ K ∈ Ks.toFinset, c ⟨i, 0⟩ ∈ K := by
    intro i hi
    have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotX : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X := fun l hl =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
        H.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hGadj : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
      refine ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hGadj, fun K hK ⟨hc0, _⟩ =>
        hno K (List.mem_toFinset.mpr hK) hc0⟩, hnotX 0, hnotX l.succ⟩
    have hc := Finset.card_le_card hsub
    have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H.card_neighborFinset_eq_degree] at hc
    have := hH_deg (c ⟨i, 0⟩); omega
  -- Partition `J` by which `K ∈ Ks.toFinset` contains `c ⟨i, 0⟩`.
  let J_K : Finset (Fin N) → Finset (Fin bx.length) := fun K => J.filter (fun i => c ⟨i, 0⟩ ∈ K)
  have hJ_sub : J ⊆ Ks.toFinset.biUnion J_K := fun i hi => by
    obtain ⟨K, hK, hmem⟩ := hJ_ctr i hi
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, hmem⟩⟩
  have hJK_le : ∀ K ∈ Ks.toFinset, (J_K K).card ≤ gap2Q (K.card / 2) (bdryDef G D K) D := by
    intro K hK
    have hKlist : K ∈ Ks := List.mem_toFinset.mp hK
    have hKc := hcomp K hKlist
    have hKcard_eq : K.card = 2 * (K.card / 2) + 1 := by have := oddDegDComp_card_eq hKc; omega
    let V_in : Fin bx.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin bx.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image (fun l => c ⟨i, l.succ⟩)
    have hinj_leaf : ∀ i, Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun i _ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    have hVin_sub : (J_K K).biUnion V_in ⊆ K := by
      intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
      rcases Finset.mem_insert.mp hvi with rfl | h2
      · exact (Finset.mem_filter.mp hi).2
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
    have hVin_disj : ((J_K K : Finset (Fin bx.length)) : Set (Fin bx.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]
      intro v h1 h2
      have hg : ∀ i, v ∈ V_in i → ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ = v := fun i hv => by
        rcases Finset.mem_insert.mp hv with rfl | h'
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
      exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
    have hEout_le : ∀ i ∈ J_K K, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
      intro i hi
      rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset, delIntEdgesList_adj_iff]
      refine ⟨c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l),
        fun C hC ⟨hc0, hcl⟩ => ?_⟩
      have hc0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
      have hnotK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
      have hneKC : K ≠ C := fun hEq => hnotK (hEq ▸ hcl)
      have hpd : Disjoint K C := by
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons A' L' ihL =>
            intro hP A hA B hB hne'
            rw [List.pairwise_cons] at hP
            rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
            · exact absurd rfl hne'
            · exact hP.1 B hB'
            · exact (hP.1 A hA').symm
            · exact ihL hP.2 A hA' B hB' hne'
        exact haux Ks hdisj K hKlist C hC hneKC
      exact Finset.disjoint_left.mp hpd hc0K hc0
    have hsum_in : ∑ i ∈ J_K K, (V_in i).card ≤ K.card := by
      rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
    have hsum_out : ∑ i ∈ J_K K, (E_out i).card ≤ bdryDef G D K := by
      calc ∑ i ∈ J_K K, (E_out i).card
          ≤ ∑ i ∈ J_K K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
        _ = ∑ v ∈ (J_K K).image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v) (g := fun i : Fin bx.length => c ⟨i, 0⟩)
              (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ ∑ v ∈ K, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
        _ ≤ bdryDef G D K := hbdry K hKlist
    have hper : ∀ i ∈ J_K K, D + 1 ≤ (V_in i).card + (E_out i).card := by
      intro i hi
      have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      have hVc : (V_in i).card = 1 + ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).card := by
        dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (hinj_leaf i)]; omega
      have hEc : (E_out i).card = ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).card := by
        dsimp only [E_out]; rw [Finset.card_image_of_injective _ (hinj_leaf i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin bx[i])))
        (p := fun l => c ⟨i, l.succ⟩ ∈ K)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hmul : (D + 1) * (J_K K).card ≤ K.card + bdryDef G D K := by
      calc (D + 1) * (J_K K).card = ∑ _i ∈ J_K K, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ J_K K, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
        _ = (∑ i ∈ J_K K, (V_in i).card) + ∑ i ∈ J_K K, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K.card + bdryDef G D K := Nat.add_le_add hsum_in hsum_out
    unfold gap2Q
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
    have hcomm : (J_K K).card * (D + 1) = (D + 1) * (J_K K).card := mul_comm _ _
    omega
  have hJ_le : J.card ≤ ∑ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D :=
    le_trans (Finset.card_le_card hJ_sub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hJK_le))
  have hBig_sub : Big ⊆ J ∪ I_X := fun i hi => by
    by_cases h : i ∈ I_X; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have hBig_eq : Big.card = countGe bx D := (countGe_eq_card_fin bx D).symm
  have hle := le_trans (Finset.card_le_card hBig_sub) (Finset.card_union_le _ _)
  omega

/-- **Layer-`D` `C_b` Bound (`k = 0`)**:
When `D` is achieved in `C_b` by `(ax, bx) ∈ F` at `(1, D)` (`bx[0] = D`), if `5 ≤ D`,
`D + 1 ≤ w*`, `1 ≤ countGe a' 2`, and `∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1`, then:
`layerW F D ≤ Δ' + (a'.length - countGe a' 2) + (w* - 2) / 3`! -/
theorem shiftFam_k0_D_Cb_1D_bound {N D w : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (_hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hWD1 : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum)
    {a_top b_top : List ℕ} (hmem0 : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hx2_pos : 1 ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
    {x : ℕ} (_hxS : x ∈ S)
    (hmem_x : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hbxD : 1 ≤ countGe (m.drop (d - x)) D)
    (hWD_eq : layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    let a' := a_top.drop W₁
    layerW (shiftFam n m d S 0) D ≤ Δ' + (a'.length - countGe a' 2) + (w - 2) / 3 := by
  intro W₁ W₂ Δ' a'
  set F := shiftFam n m d S 0
  set ax := n.drop x
  set bx := m.drop (d - x)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha0_val : IsValidSeq a_top := (hF_val _ hmem0).1
  have hax_val : IsValidSeq ax := (hF_val _ hmem_x).1
  have hbx_val : IsValidSeq bx := (hF_val _ hmem_x).2
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, _⟩ := mem_shiftFam_iff.mp hmem0
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
  have hcg_a'2 : countGe a' 2 = countGe a_top 2 - W₁ := ns_countGe_drop_antitone ha0_val.2.2 W₁ 2
  have ha'_len : a'.length = a_top.length - W₁ := List.length_drop ..
  have hcg_a0_2 : countGe a_top 2 = countGe n 2 - x0 := by rw [hx0_a]; exact ns_countGe_drop_antitone hn.2.2 x0 2
  have ha0_len : a_top.length = n.length - x0 := by rw [hx0_a, List.length_drop]
  have hax_len : ax.length = n.length - x := List.length_drop ..
  have hcg_ax_2 : countGe ax 2 = countGe n 2 - x := ns_countGe_drop_antitone hn.2.2 x 2
  have hW1_W2 : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := by
    dsimp only [W₁, W₂]; rw [add_comm, Finset.sum_sdiff hKs₁]
  have hK_mem_fin : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  -- Helper: `gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2` and `max 1 (bdryDef G D K) ≤ K.card / 2` for all `K ∈ Ks`.
  have hqD_le_wK : ∀ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2 := fun K hKm => by
    have hKl := List.mem_toFinset.mp hKm
    have hKc := hcomp K hKl; have hKb := hbdry_le K hKl
    have hwK : D ≤ 2 * (K.card / 2) := by have := hKc.hge; have := oddDegDComp_card_eq hKc; omega
    unfold gap2Q
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D + 1)]
    have hmul : 6 * (K.card / 2) ≤ (D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmax_le_wK : ∀ K ∈ Ks.toFinset, max 1 (bdryDef G D K) ≤ K.card / 2 := fun K hKm => by
    have hKl := List.mem_toFinset.mp hKm
    have hKc := hcomp K hKl; have hKb := hbdry_le K hKl
    have hwK : D ≤ 2 * (K.card / 2) := by have := hKc.hge; have := oddDegDComp_card_eq hKc; omega
    omega
  have hK_b := hbdry_le K_star hK
  have hqD_Kstar : gap2Q w (bdryDef G D K_star) D - 1 ≤ (w - 2) / 3 := by
    unfold gap2Q
    have h1 : (2 * w + 1 + bdryDef G D K_star) / (D + 1) ≤ (w - 2) / 3 + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D + 1)]
      have h3 : w - 1 ≤ 3 * ((w - 2) / 3 + 1) := by omega
      have hmul1 : (D + 1) * (w - 1) ≤ (D + 1) * (3 * ((w - 2) / 3 + 1)) := Nat.mul_le_mul_left _ h3
      have hmul2 : 6 * (w - 1) ≤ (D + 1) * (w - 1) := Nat.mul_le_mul_right _ (by omega)
      have hcomm : (D + 1) * (3 * ((w - 2) / 3 + 1)) = 3 * ((D + 1) * ((w - 2) / 3 + 1)) := by ring
      omega
    omega
  have hmax_Kstar : max 1 (bdryDef G D K_star) ≤ (w - 2) / 3 := by omega
  have hx2_p : 1 ≤ countGe a' 2 := hx2_pos
  by_cases hax2 : countGe ax 2 = 0
  · have hax_le : ax.length ≤ a'.length - countGe a' 2 := by
      clear hG hcomp hbdry_le hbdry_deg hH_deg hWD1 hqD_le_wK hmax_le_wK hqD_Kstar hmax_Kstar hK_b hW1_W2
      omega
    have hbx_le := countGe_D_le_sum_qD (by omega) hax_val hbx_val (hG _ hmem_x) hdisj hcomp hbdry_deg hH_deg
    have hsum_split : ∑ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D =
        gap2Q w (bdryDef G D K_star) D + ∑ K ∈ Ks.toFinset.erase K_star, gap2Q (K.card / 2) (bdryDef G D K) D := by
      rw [← hw_eq, ← Finset.add_sum_erase _ (fun K => gap2Q (K.card / 2) (bdryDef G D K) D) hK_mem_fin]
    have herase_le : ∑ K ∈ Ks.toFinset.erase K_star, gap2Q (K.card / 2) (bdryDef G D K) D ≤ W₁ + W₂ := by
      rw [hW1_W2]; exact Finset.sum_le_sum (fun K hKe => hqD_le_wK K (Finset.mem_of_mem_erase hKe))
    clear hG hcomp hbdry_le hbdry_deg hH_deg hWD1 hqD_le_wK hmax_le_wK hmax_Kstar hK_b hW1_W2 hF_val ha0_val hax_val hbx_val
    omega
  · -- Case 2: `1 ≤ countGe ax 2` ⇒ `ax.length - countGe ax 2 = a'.length - countGe a' 2`,
    -- and `countGe ax 2 + countGe bx D - 1 ≤ layerW F (D + 1) ≤ W₁ + W₂ + max 1 (bdryDef G D K*)`!
    have hdiff_eq : ax.length - countGe ax 2 = a'.length - countGe a' 2 := by omega
    have hWD1_ge : countGe ax 2 + countGe bx D - 1 ≤ layerW F (D + 1) := by
      have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1)) hmem_x
      rw [layerW_eq_sup_singleton hF_val (D + 1) (by omega)]
      have hge1 : countGe ax 2 + countGe bx D - 1 ≤ layerW ({(ax, bx)} : Finset (List ℕ × List ℕ)) (D + 1) := by
        have hpos_sum : 1 ≤ countGe ax 2 + countGe bx D - 1 := by omega
        -- For every `j ∈ Icc 2 (countGe ax 2 + countGe bx D)`, `D + 1 ≤ ellPair ax bx j`!
        unfold layerW
        have hsub : Finset.Icc 2 (countGe ax 2 + countGe bx D) ⊆
            (Finset.Icc 2 (lenFam ({(ax, bx)} : Finset (List ℕ × List ℕ)) + 1)).filter
              (fun j => D + 1 ≤ ellFam ({(ax, bx)} : Finset (List ℕ × List ℕ)) j) := by
          intro j hj
          have hj2 := (Finset.mem_Icc.mp hj).1; have hj_hi := (Finset.mem_Icc.mp hj).2
          have hax_ge : countGe ax 2 ≤ ax.length := by
            rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin ax.length => 2 ≤ ax[i]))
          have hbx_ge : countGe bx D ≤ bx.length := by
            rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin bx.length => D ≤ bx[i]))
          have hlen_eq : lenFam ({(ax, bx)} : Finset (List ℕ × List ℕ)) = ax.length + bx.length - 1 := by
            unfold lenFam; simp
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, ?_⟩
          unfold ellFam; simp only [Finset.sup_singleton]
          -- Pick `i < countGe ax 2` and `k < countGe bx D` with `(i + 1) + (k + 1) = j`!
          set i0 := min (countGe ax 2 - 1) (j - 2)
          set k0 := j - 2 - i0
          have hi0 : i0 < ax.length := by omega
          have hk0 : k0 < bx.length := by omega
          have ha_i0 : 2 ≤ ax[i0]'hi0 := (getElem_ge_iff_lt_countGe hax_val.2.2 hi0 2).mpr (by omega)
          have hb_k0 : D ≤ bx[k0]'hk0 := (getElem_ge_iff_lt_countGe hbx_val.2.2 hk0 D).mpr (by omega)
          have hle_ell := le_ell_of_add (n := fun r => ax[r]) (m := fun r => bx[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
          change ax[i0]'hi0 + bx[k0]'hk0 - 1 ≤ ellPair ax bx j at hle_ell
          omega
        calc countGe ax 2 + countGe bx D - 1 = (Finset.Icc 2 (countGe ax 2 + countGe bx D)).card := by rw [Nat.card_Icc]; omega
          _ ≤ _ := Finset.card_le_card hsub
      exact le_trans hge1 hle
    have hsum_fin : (Ks.map (fun K => max 1 (bdryDef G D K))).sum =
        ∑ K ∈ Ks.toFinset, max 1 (bdryDef G D K) := (List.sum_toFinset _ hnd).symm
    have hsum_split : ∑ K ∈ Ks.toFinset, max 1 (bdryDef G D K) =
        max 1 (bdryDef G D K_star) + ∑ K ∈ Ks.toFinset.erase K_star, max 1 (bdryDef G D K) :=
      (Finset.add_sum_erase _ _ hK_mem_fin).symm
    have herase_le : ∑ K ∈ Ks.toFinset.erase K_star, max 1 (bdryDef G D K) ≤ W₁ + W₂ := by
      rw [hW1_W2]; exact Finset.sum_le_sum (fun K hKe => hmax_le_wK K (Finset.mem_of_mem_erase hKe))
    clear hG hcomp hbdry_le hbdry_deg hH_deg hqD_le_wK hmax_le_wK hqD_Kstar hK_b hW1_W2 hF_val ha0_val hax_val hbx_val
    omega

/-! ### 3. Parity-Sharpened Super-Isolation (`p = 2 * z`, `z = 0 ⇒ S_{b'} ≤ e(H)`) -/

/-- **Matching + Star-Forest Excess Bound**:
Given any family of edge-disjoint (in particular vertex-disjoint) stars `S_H` in `H`
with centers `ctr i` and `deg i` distinct leaves `lf i l`, every matching `M ≤ H` uses
at most 1 edge from each star, hence `matchingNum H + ∑ i ∈ S_H, (deg i - 1) ≤ H.edgeSet.ncard`. -/
lemma matchingNum_add_star_excess_le {N : ℕ} {H : SimpleGraph (Fin N)}
    {ι : Type*} [DecidableEq ι] (S_H : Finset ι)
    (ctr : ι → Fin N) (deg : ι → ℕ) (lf : (i : ι) → Fin (deg i) → Fin N)
    (hE : ∀ i ∈ S_H, ∀ l : Fin (deg i), H.Adj (ctr i) (lf i l))
    (hlf_inj : ∀ i ∈ S_H, Function.Injective (lf i))
    (hdisj : ∀ i₁ ∈ S_H, ∀ i₂ ∈ S_H, i₁ ≠ i₂ →
      ∀ l₁ : Fin (deg i₁), ∀ l₂ : Fin (deg i₂),
        s(ctr i₁, lf i₁ l₁) ≠ s(ctr i₂, lf i₂ l₂)) :
    matchingNum H + ∑ i ∈ S_H, (deg i - 1) ≤ H.edgeSet.ncard := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  let E : ι → Finset (Sym2 (Fin N)) := fun i =>
    (Finset.univ : Finset (Fin (deg i))).image (fun l => s(ctr i, lf i l))
  have hE_card : ∀ i ∈ S_H, (E i).card = deg i := fun i hi => by
    have hinj : Function.Injective (fun l : Fin (deg i) => s(ctr i, lf i l)) := fun l₁ l₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hlf_inj i hi h2
      · exact absurd h1 (H.ne_of_adj (hE i hi l₂))
    dsimp only [E]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE_sub : ∀ i ∈ S_H, E i ⊆ H.edgeFinset := fun i hi e he => by
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]; exact hE i hi l
  have hE_disj : (S_H : Set ι).PairwiseDisjoint E := by
    intro i₁ hi₁ i₂ hi₂ hne; change Disjoint (E i₁) (E i₂); rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
    exact hdisj i₁ hi₁ i₂ hi₂ hne l₁ l₂ hEq.symm
  have hEM_le1 : ∀ i ∈ S_H, (E i ∩ M.edgeFinset).card ≤ 1 := fun i hi => by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_image.mp (Finset.mem_inter.mp he₁).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp he₂).1 with ⟨l₂, _, rfl⟩
    have hm₁ : M.Adj (ctr i) (lf i l₁) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he₁).2
    have hm₂ : M.Adj (ctr i) (lf i l₂) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he₂).2
    have hdeg1 := hMdeg (ctr i)
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg1
    have hlfEq : lf i l₁ = lf i l₂ :=
      hdeg1 _ ((mem_neighborFinset ..).mpr hm₁) _ ((mem_neighborFinset ..).mpr hm₂)
    rw [hlfEq]
  let E' : ι → Finset (Sym2 (Fin N)) := fun i => E i \ M.edgeFinset
  have hE'_ge : ∀ i ∈ S_H, deg i - 1 ≤ (E' i).card := fun i hi => by
    have h1 := Finset.card_sdiff_add_card_inter (E i) M.edgeFinset
    have h2 := hE_card i hi
    have h3 := hEM_le1 i hi
    dsimp only [E']; omega
  have hE'_disj : (S_H : Set ι).PairwiseDisjoint E' := fun i₁ hi₁ i₂ hi₂ hne =>
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hE_disj hi₁ hi₂ hne)
  have hM_disj : Disjoint M.edgeFinset (S_H.biUnion E') := by
    rw [Finset.disjoint_left]; intro e heM heU
    rcases Finset.mem_biUnion.mp heU with ⟨i, _, hei⟩
    exact (Finset.mem_sdiff.mp hei).2 heM
  have hunion_sub : M.edgeFinset ∪ S_H.biUnion E' ⊆ H.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with hM | hU
    · rw [SimpleGraph.mem_edgeFinset] at hM ⊢; exact SimpleGraph.edgeSet_mono hMle hM
    · rcases Finset.mem_biUnion.mp hU with ⟨i, hi, hei⟩
      exact hE_sub i hi (Finset.mem_sdiff.mp hei).1
  have hM_eq : M.edgeFinset.card = matchingNum H := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset, hMcard]
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  calc matchingNum H + ∑ i ∈ S_H, (deg i - 1)
      ≤ M.edgeFinset.card + ∑ i ∈ S_H, (E' i).card := by rw [hM_eq]; exact Nat.add_le_add_left (Finset.sum_le_sum hE'_ge) _
    _ = M.edgeFinset.card + (S_H.biUnion E').card := by rw [Finset.card_biUnion hE'_disj]
    _ = (M.edgeFinset ∪ S_H.biUnion E').card := (Finset.card_union_of_disjoint hM_disj).symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card hunion_sub

/-- **Parity-Sharpened Super-Isolation for `k = 0`**:
then deleting `2 * z` vertices from `K*` kills `a_top` in `E(Ks₁) ∪ E(K* \ U_K)` (even when `a'` is all `1`'s!),
forcing both `excessSum (b'.drop (2 * z)) + (b'.drop (2 * z)).length ≤ H.edgeSet.ncard`
and `matchingNum H + excessSum (b'.drop (2 * z)) ≤ H.edgeSet.ncard`. -/
theorem super_isolation_k0_p2z {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha3 : 3 ≤ a[0]'(isValidSeq_length_pos ha))
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * (K_star.card / 2) + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1)
    {X : Finset (Fin N)} {z : ℕ}
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hs_eq : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length = K_star.card / 2 - z)
    (hz_le : z ≤ K_star.card / 2) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    excessSum (b'.drop (2 * z)) + (b'.drop (2 * z)).length ≤ H.edgeSet.ncard ∧
    matchingNum H + excessSum (b'.drop (2 * z)) ≤ H.edgeSet.ncard ∧
    (0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) := by
  intro W₂ b' H
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set w := K_star.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  by_cases hdrop0 : (b'.drop (2 * z)).length = 0
  · have hnil : b'.drop (2 * z) = [] := List.eq_nil_of_length_eq_zero hdrop0
    rw [hnil]
    have hnu_e : matchingNum H ≤ H.edgeSet.ncard := by
      obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
      rw [← hMcard, ← M.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact Finset.card_le_card (fun e he => by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hMle he)
    exact ⟨by simp [excessSum], by simp [excessSum]; exact hnu_e, fun h => by simp at h⟩
  have h2z_le : 2 * z ≤ K_star.card := by omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq h2z_le
  set K' := K_star \ U
  have hK'_card : K'.card = 2 * (w - z) + 1 := by
    rw [Finset.card_sdiff_of_subset hU_sub, hU_card]; omega
  have hpw_disj : ∀ A ∈ Ks, ∀ B ∈ Ks, A ≠ B → Disjoint A B := by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons A' L' ihL =>
        intro hP A hA B hB hne'
        rw [List.pairwise_cons] at hP
        rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
        · exact absurd rfl hne'
        · exact hP.1 B hB'
        · exact (hP.1 A hA').symm
        · exact ihL hP.2 A hA' B hB' hne'
    exact haux Ks hdisj
  have hK'_disj : ∀ K ∈ Ks₁, Disjoint K' K := fun K hK1 => by
    have hK_mem : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1))
    have hK_ne : K_star ≠ K := (Finset.ne_of_mem_erase (hKs₁ hK1)).symm
    exact Finset.disjoint_of_subset_left Finset.sdiff_subset (hpw_disj K_star hK K hK_mem hK_ne)
  have hK'_not : K' ∉ Ks₁ := fun hmem => by
    have hd := hK'_disj K' hmem
    have hne : K'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hd hv hv
  -- Color `E(Ks₁) ∪ E(K')` Red, everything else Blue.
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · exfalso
    obtain ⟨c⟩ := hred
    set Comps : Finset (Finset (Fin N)) := insert K' Ks₁
    have hComps_odd : ∀ C ∈ Comps, C.card = 2 * (C.card / 2) + 1 := fun C hC => by
      rcases Finset.mem_insert.mp hC with rfl | hC1
      · omega
      · exact hKs₁_odd C hC1
    have hComps_disj : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ h1 C₂ h2 hne
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact hK'_disj C₂ h2'
      · exact (hK'_disj C₁ h1').symm
      · exact hpw_disj C₁ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ h1')))
          C₂ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ h2'))) hne
    let inComp : Finset (Fin N) → Finset (Fin a.length) := fun C =>
      Finset.univ.filter (fun i => ∀ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ C)
    have hcover : ∀ i : Fin a.length, ∃ C ∈ Comps, i ∈ inComp C := by
      intro i
      have hpos : 0 < a[i] := isValidSeq_pos ha i
      have h0 := (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, hpos⟩)).2
      have hmemC : ∃ C ∈ Comps, c ⟨i, 0⟩ ∈ C := by
        rcases h0 with ⟨K, hK1, hc0, _⟩ | ⟨hc0, _⟩
        · exact ⟨K, Finset.mem_insert_of_mem hK1, hc0⟩
        · exact ⟨K', Finset.mem_insert_self .., hc0⟩
      obtain ⟨C, hC, hc0C⟩ := hmemC
      refine ⟨C, hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_⟩⟩
      by_cases hl0 : l = 0
      · subst hl0; exact hc0C
      · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin a[i]).succ := Fin.ext (by simp; omega)
        rw [hl']
        have hadj := (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨l.val - 1, by have := l.isLt; omega⟩)).2
        rcases hadj with ⟨K, hK1, hc0K, hclK⟩ | ⟨hc0K', hclK'⟩
        · have hEq : C = K := by
            by_contra hne
            exact Finset.disjoint_left.mp (hComps_disj C hC K (Finset.mem_insert_of_mem hK1) hne) hc0C hc0K
          exact hEq ▸ hclK
        · have hEq : C = K' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hComps_disj C hC K' (Finset.mem_insert_self ..) hne) hc0C hc0K'
          exact hEq ▸ hclK'
    have hverts_le : ∀ C ∈ Comps, ∑ i ∈ inComp C, (a[i] + 1) ≤ C.card := by
      intro C _
      let V : Fin a.length → Finset (Fin N) := fun i => Finset.univ.image (fun l : Fin (a[i] + 1) => c ⟨i, l⟩)
      have hVsub : (inComp C).biUnion V ⊆ C := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l, _, rfl⟩
        exact (Finset.mem_filter.mp hi).2 l
      have hVdisj : ((inComp C : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint V := by
        intro i₁ _ i₂ _ hne; change Disjoint (V i₁) (V i₂); rw [Finset.disjoint_left]
        intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
        exact hne (congrArg Sigma.fst (c.injective hEq.symm))
      have hVcard : ∀ i, (V i).card = a[i] + 1 := fun i => by
        have hinj : Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun _ _ h =>
          eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      calc ∑ i ∈ inComp C, (a[i] + 1) = ∑ i ∈ inComp C, (V i).card := Finset.sum_congr rfl (fun i _ => (hVcard i).symm)
        _ = ((inComp C).biUnion V).card := (Finset.card_biUnion hVdisj).symm
        _ ≤ C.card := Finset.card_le_card hVsub
    have hcard_le : ∀ C ∈ Comps, (inComp C).card ≤ C.card / 2 := fun C hC => by
      have h1 : 2 * (inComp C).card ≤ ∑ i ∈ inComp C, (a[i] + 1) := by
        calc 2 * (inComp C).card = ∑ _i ∈ inComp C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ inComp C, (a[i] + 1) := Finset.sum_le_sum (fun i _ => by have := isValidSeq_pos ha i; omega)
      have h2 := hverts_le C hC
      have h3 := hComps_odd C hC
      omega
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    obtain ⟨C0, hC0, hi0C0⟩ := hcover i0
    have hC0_strict : (inComp C0).card + 1 ≤ C0.card / 2 := by
      have h1 : 2 * (inComp C0).card + 2 ≤ ∑ i ∈ inComp C0, (a[i] + 1) := by
        rw [← Finset.add_sum_erase _ _ hi0C0]
        have hrest : 2 * ((inComp C0).erase i0).card ≤ ∑ i ∈ (inComp C0).erase i0, (a[i] + 1) := by
          calc 2 * ((inComp C0).erase i0).card = ∑ _i ∈ (inComp C0).erase i0, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ (inComp C0).erase i0, (a[i] + 1) := Finset.sum_le_sum (fun i _ => by have := isValidSeq_pos ha i; omega)
        have her := Finset.card_erase_of_mem hi0C0
        have hpos_card : 1 ≤ (inComp C0).card := Finset.card_pos.mpr ⟨i0, hi0C0⟩
        have ha0 : 3 ≤ a[i0] := ha3
        omega
      have h2 := hverts_le C0 hC0
      have h3 := hComps_odd C0 hC0
      omega
    have htot_le : a.length + 1 ≤ ∑ C ∈ Comps, C.card / 2 := by
      have huniv : (Finset.univ : Finset (Fin a.length)) ⊆ Comps.biUnion inComp := fun i _ => by
        obtain ⟨C, hC, hiC⟩ := hcover i; exact Finset.mem_biUnion.mpr ⟨C, hC, hiC⟩
      have h1 : a.length ≤ ∑ C ∈ Comps, (inComp C).card := by
        calc a.length = (Finset.univ : Finset (Fin a.length)).card := by simp
          _ ≤ (Comps.biUnion inComp).card := Finset.card_le_card huniv
          _ ≤ ∑ C ∈ Comps, (inComp C).card := Finset.card_biUnion_le
      have h2 : (∑ C ∈ Comps, (inComp C).card) + 1 ≤ ∑ C ∈ Comps, C.card / 2 := by
        rw [← Finset.add_sum_erase _ (fun C => (inComp C).card) hC0,
            ← Finset.add_sum_erase _ (fun C => C.card / 2) hC0]
        have hrest : ∑ C ∈ Comps.erase C0, (inComp C).card ≤ ∑ C ∈ Comps.erase C0, C.card / 2 :=
          Finset.sum_le_sum (fun C hCe => hcard_le C (Finset.mem_of_mem_erase hCe))
        omega
      omega
    have hComps_sum : ∑ C ∈ Comps, C.card / 2 = (w - z) + W₁ := by
      dsimp only [Comps]; rw [Finset.sum_insert hK'_not]; omega
    have hlen_a : a.length - W₁ = w - z := by simpa [W₁, w, List.length_drop] using hs_eq
    have hpos_a' : 1 ≤ a.length - W₁ := by simpa [W₁, List.length_drop] using hs_pos
    omega
  · obtain ⟨c⟩ := hblue
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XU := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXU_le : I_XU.card ≤ X.card + 2 * z :=
      le_trans (stars_touching_le_card c (X ∪ U)) (le_trans (Finset.card_union_le X U) (by omega))
    let J := Finset.univ \ (I_K₂ ∪ I_XU)
    have hJ_card : (b.drop (W₂ + X.card + 2 * z)).length ≤ J.card := by
      have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + 2 * z := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
        simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
      rw [List.length_drop]; omega
    have hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotXU : i ∉ I_XU := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · have h0notU : c ⟨i, 0⟩ ∉ U := fun hm =>
          hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hm⟩)
        have hlnotU : c ⟨i, l.succ⟩ ∉ U := fun hm =>
          hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hm⟩)
        exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, h0notU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hlnotU⟩⟩⟩ hBadj.2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXU
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXU
      · exact h5
    have hdrop_eq : b'.drop (2 * z) = b.drop (W₂ + X.card + 2 * z) := by
      dsimp only [b']; rw [List.drop_drop]
    have hval : IsValidSeq (b.drop (W₂ + X.card + 2 * z)) := isValidSeq_drop hb _ (by
      rw [hdrop_eq, List.length_drop] at hdrop0; omega)
    obtain ⟨cb⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card + 2 * z) J hJ_card hJ_in_H
    rw [hdrop_eq]
    have hcnt := starForestL_edgeCount hval
    have hmono : (starForestL (b.drop (W₂ + X.card + 2 * z))).edgeSet.ncard ≤ H.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      let mapE : Sym2 _ → Sym2 (Fin N) := Sym2.map cb
      have hinj : Function.Injective mapE := Sym2.map.injective cb.injective
      have hsub : (starForestL (b.drop (W₂ + X.card + 2 * z))).edgeFinset.image mapE ⊆ H.edgeFinset := by
        intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ u v => rw [SimpleGraph.mem_edgeFinset] at he' ⊢; exact cb.toHom.map_rel he'
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj] at hc
    set bd := b.drop (W₂ + X.card + 2 * z)
    have hnu_ex : matchingNum H + excessSum bd ≤ H.edgeSet.ncard := by
      unfold excessSum
      exact matchingNum_add_star_excess_le (H := H) (Finset.univ : Finset (Fin bd.length))
        (fun i => cb ⟨i, 0⟩) (fun i => bd[i]) (fun i l => cb ⟨i, l.succ⟩)
        (fun i _ l => cb.toHom.map_rel (starForest_adj_center_leaf (s := bd.length) (n := fun r => bd[r]) i l))
        (fun i _ l₁ l₂ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cb.injective h)).2))
        (fun i₁ _ i₂ _ hne l₁ l₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩
          · exact hne (congrArg Sigma.fst (cb.injective hc))
          · exact hne (congrArg Sigma.fst (cb.injective hc)))
    exact ⟨by omega, hnu_ex, fun _ => ⟨cb⟩⟩

end Erdos561
