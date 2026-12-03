module

public import Erdos561.Step3.Step3NonShift
public import Erdos561.Step3.NonShiftTools
public import Erdos561.Gap3.Core.ShiftFamK0

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- For an antitone list `a`, `u ≤ a[i] ↔ i < countGe a u`. -/
lemma getElem_ge_iff_lt_countGe {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) {i : ℕ} (hi : i < a.length) (u : ℕ) :
    u ≤ a[i]'hi ↔ i < countGe a u := by
  rw [countGe_eq_card_fin]
  have hanti : ∀ (j k : Fin a.length), j.val ≤ k.val → a[k] ≤ a[j] := fun j k hjk => by
    rcases Nat.eq_or_lt_of_le hjk with hEq | hlt
    · have : j = k := Fin.ext hEq; rw [this]
    · exact List.pairwise_iff_getElem.mp ha j.val k.val j.isLt k.isLt hlt
  constructor
  · intro hui
    have hsub : (Finset.univ : Finset (Fin a.length)).filter (fun j => j.val ≤ i) ⊆
        (Finset.univ : Finset (Fin a.length)).filter (fun j => u ≤ a[j]) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hui (hanti j ⟨i, hi⟩ hj)
    have hcard : ((Finset.univ : Finset (Fin a.length)).filter (fun j => j.val ≤ i)).card = i + 1 := by
      let f : Fin (i + 1) → Fin a.length := fun k => ⟨k.val, by omega⟩
      have hfinj : Function.Injective f := fun k1 k2 h => Fin.ext (congrArg (Fin.val : Fin a.length → ℕ) h)
      have heq : (Finset.univ : Finset (Fin a.length)).filter (fun j => j.val ≤ i) = Finset.univ.image f := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, by omega⟩, rfl⟩, fun ⟨k, hk⟩ => by have hval := congrArg Fin.val hk; dsimp only [f] at hval; omega⟩
      rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub; omega
  · intro hlt
    by_contra hnot; push Not at hnot
    have hsub : (Finset.univ : Finset (Fin a.length)).filter (fun j => u ≤ a[j]) ⊆
        (Finset.univ : Finset (Fin a.length)).filter (fun j => j.val < i) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge
      have h1 : a[j] ≤ a[i]'hi := hanti ⟨i, hi⟩ j hge; omega
    have hcard : ((Finset.univ : Finset (Fin a.length)).filter (fun j => j.val < i)).card = i := by
      let f : Fin i → Fin a.length := fun k => ⟨k.val, by omega⟩
      have hfinj : Function.Injective f := fun k1 k2 h => Fin.ext (congrArg (Fin.val : Fin a.length → ℕ) h)
      have heq : (Finset.univ : Finset (Fin a.length)).filter (fun j => j.val < i) = Finset.univ.image f := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ => by have hval := congrArg Fin.val hk; dsimp only [f] at hval; omega⟩
      rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub; omega

/-- Sum of `countGe a h` for `h ∈ Icc 1 D` equals `excessSum a + a.length` whenever all entries are `≤ D`. -/
lemma sum_countGe_eq_excessSum_add_len {a : List ℕ} (ha : IsValidSeq a) {D : ℕ}
    (hD_ge : ∀ i : Fin a.length, a[i] ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, countGe a h = excessSum a + a.length := by
  simp_rw [countGe_eq_card_fin, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin a.length, ∑ h ∈ Finset.Icc 1 D, (if h ≤ a[i] then 1 else 0) = a[i] := fun i => by
    rw [← Finset.card_filter]
    have heq : (Finset.Icc 1 D).filter (fun h => h ≤ a[i]) = Finset.Icc 1 a[i] := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hD_ge i; omega
    rw [heq, Nat.card_Icc]; have := isValidSeq_pos ha i; omega
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  unfold excessSum
  calc ∑ i : Fin a.length, a[i] = ∑ i : Fin a.length, ((a[i] - 1) + 1) :=
        Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    _ = (∑ i : Fin a.length, (a[i] - 1)) + ∑ _i : Fin a.length, 1 := Finset.sum_add_distrib
    _ = excessSum a + a.length := by simp [excessSum]

/-- Exact `shiftFam` layer bounds for `k = 0` relative to a top-layer achiever `(a_top, b_top)`
with `a_top[0] = D` and `b_top[0] = 2` (`3 ≤ D`). -/
theorem shiftFam_layerW_upper_k0 {D : ℕ} (hD : 3 ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2) :
    let F := shiftFam n m d S 0
    layerW F 1 = a_top.length + b_top.length - 1 ∧
    layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) ∧
    (∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a_top h + b_top.length - 1)
                            (countGe a_top (h - 1) + countGe b_top 2 - 1))
                       (a_top.length - 1)) ∧
    countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := by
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
  have hcg_n_gt : ∀ u, u ≤ D → x0 < countGe n u := fun u hu => by
    have h1 : 0 < countGe a_top u := (getElem_ge_iff_lt_countGe ha_val.2.2
      (isValidSeq_length_pos ha_val) u).mp (by omega)
    have h2 := hcg_a_eq u; omega
  have hcg_m2_gt : d - x0 < countGe m 2 := by
    have h1 : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2
      (isValidSeq_length_pos hb_val) 2).mp (by omega)
    have h2 := hcg_b_eq 2; omega
  have hcg_m3_le : countGe m 3 ≤ d - x0 := by
    have h0 : countGe b_top 3 = 0 := by
      by_contra hne
      have h3 := (getElem_ge_iff_lt_countGe hb_val.2.2
        (isValidSeq_length_pos hb_val) 3).mpr (by omega)
      omega
    have h2 := hcg_b_eq 3; omega
  have hlen_const : ∀ p ∈ F, p.1.length + p.2.length = a_top.length + b_top.length := fun p hp => by
    obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
    have hcz : c = 0 := by omega
    subst hcz
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hxa
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hxb
    have hx_le := hS x hxS
    have h1 := isValidSeq_length_pos (hF_val p hp).1
    have h2 := isValidSeq_length_pos (hF_val p hp).2
    have hl1 : p.1.length = n.length - x := by rw [hxa, List.length_drop]
    have hl2 : p.2.length = m.length - (d - x) := by rw [hxb, List.length_drop]
    omega
  have hlayer_char : ∀ h, 1 ≤ h →
      ∀ B : ℕ, (∀ p ∈ F, ∀ (i : Fin p.1.length) (j : Fin p.2.length),
        h + 1 ≤ p.1[i] + p.2[j] → i.val + j.val + 1 ≤ B) → layerW F h ≤ B := by
    intro h hh B hB
    unfold layerW
    have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) ⊆ Finset.Icc 2 (B + 1) := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1.1, ?_⟩
      have hne : F.Nonempty := ⟨(a_top, b_top), hmem⟩
      obtain ⟨p, hpF, hp_eq⟩ := Finset.exists_mem_eq_sup F hne (fun q => ellPair q.1 q.2 k)
      have hell_p : h ≤ ellPair p.1 p.2 k := by
        have : ellFam F k = ellPair p.1 p.2 k := hp_eq
        omega
      unfold ellPair ell at hell_p; dsimp only at hell_p
      set S_k := (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
        (fun q => q.1.val + 1 + (q.2.val + 1) = k)
      have hSk_ne : S_k.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : S_k.sup (fun q => p.1[q.1] + p.2[q.2] - 1) = 0 := by simp [hemp]
        change h ≤ S_k.sup (fun q => p.1[q.1] + p.2[q.2] - 1) at hell_p
        omega
      obtain ⟨⟨i, j⟩, hij, hij_eq⟩ := Finset.exists_mem_eq_sup S_k hSk_ne (fun q => p.1[q.1] + p.2[q.2] - 1)
      have hk_eq : i.val + 1 + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
      have hval : h ≤ p.1[i] + p.2[j] - 1 := by
        change h ≤ S_k.sup (fun q => p.1[q.1] + p.2[q.2] - 1) at hell_p
        dsimp only at hij_eq; omega
      have hbd := hB p hpF i j (by omega)
      omega
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle; omega
  have hlayer_ge_of_pair : ∀ h, 1 ≤ h → ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v → h + 1 ≤ u + v →
      1 ≤ countGe a_top u → 1 ≤ countGe b_top v →
      countGe a_top u + countGe b_top v - 1 ≤ layerW F h := by
    intro h hh u v hu hv huv hcu hcv
    unfold layerW
    have hsub : Finset.Icc 2 (countGe a_top u + countGe b_top v) ⊆
        (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      have hlen_le : a_top.length + b_top.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
      have hcu_le : countGe a_top u ≤ a_top.length := List.length_filter_le ..
      have hcv_le : countGe b_top v ≤ b_top.length := List.length_filter_le ..
      refine ⟨⟨hk.1, by omega⟩, ?_⟩
      have hle_ell : ellPair a_top b_top k ≤ ellFam F k :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) hmem
      let i_val := min (k - 2) (countGe a_top u - 1)
      let j_val := k - 2 - i_val
      have hi_lt : i_val < countGe a_top u := by omega
      have hj_lt : j_val < countGe b_top v := by omega
      have hi_a : i_val < a_top.length := by omega
      have hj_b : j_val < b_top.length := by omega
      have ha_i : u ≤ a_top[i_val]'hi_a :=
        (getElem_ge_iff_lt_countGe (hF_val _ hmem).1.2.2 hi_a u).mpr hi_lt
      have hb_j : v ≤ b_top[j_val]'hj_b :=
        (getElem_ge_iff_lt_countGe (hF_val _ hmem).2.2.2 hj_b v).mpr hj_lt
      have hmem_k : ((⟨i_val, hi_a⟩ : Fin a_top.length), (⟨j_val, hj_b⟩ : Fin b_top.length)) ∈
          (Finset.univ : Finset (Fin a_top.length × Fin b_top.length)).filter
            (fun q => q.1.val + 1 + (q.2.val + 1) = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      have hsup := Finset.le_sup (f := fun q : Fin a_top.length × Fin b_top.length =>
        a_top[q.1] + b_top[q.2] - 1) hmem_k
      change a_top[i_val]'hi_a + b_top[j_val]'hj_b - 1 ≤ ellPair a_top b_top k at hsup
      omega
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle; omega
  have hij_bound : ∀ p ∈ F, ∀ (i : Fin p.1.length) (j : Fin p.2.length) (u v : ℕ),
      u ≤ p.1[i] → v ≤ p.2[j] →
      i.val + j.val + 1 ≤ countGe n u + countGe m v - d - 1 ∧
      (3 ≤ v → i.val + j.val + 1 ≤ a_top.length - 1) := by
    intro p hp i j u v hu hv
    obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
    have hcz : c = 0 := by omega
    subst hcz
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hxa
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hxb
    have hx_le := hS x hxS
    have hlt_a : i.val < countGe p.1 u := (getElem_ge_iff_lt_countGe (hF_val p hp).1.2.2 i.isLt u).mp hu
    have hlt_b : j.val < countGe p.2 v := (getElem_ge_iff_lt_countGe (hF_val p hp).2.2.2 j.isLt v).mp hv
    have hca : countGe p.1 u = countGe n u - x := by rw [hxa]; exact ns_countGe_drop_antitone hn.2.2 x u
    have hcb : countGe p.2 v = countGe m v - (d - x) := by rw [hxb]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
    have hcn_le : countGe n u ≤ n.length := List.length_filter_le ..
    constructor
    · omega
    · intro hv3
      have hcm_le : countGe m v ≤ countGe m 3 := ns_countGe_antitone m hv3
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine hlayer_char 1 le_rfl _ (fun p hp i j _ => ?_)
      have hlc := hlen_const p hp; have := i.isLt; have := j.isLt; omega
    · have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length (hF_val _ hmem).1
      have hc2 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length (hF_val _ hmem).2
      have hge := hlayer_ge_of_pair 1 le_rfl 1 1 le_rfl le_rfl (by omega) (by omega) (by omega)
      rw [hc1, hc2] at hge; exact hge
  · apply le_antisymm
    · refine hlayer_char 2 (by omega) _ (fun p hp i j hsum => ?_)
      by_cases hp1 : 2 ≤ p.1[i]
      · have hb1 := (hij_bound p hp i j 2 1 hp1 (isValidSeq_pos (hF_val p hp).2 j)).1
        have hcm1 : countGe m 1 = m.length := ns_countGe_one_eq_length hm
        have hcg2 := hcg_n_gt 2 (by omega)
        have hca2 := hcg_a_eq 2; omega
      · have hp2 : 2 ≤ p.2[j] := by omega
        have hb1 := (hij_bound p hp i j 1 2 (isValidSeq_pos (hF_val p hp).1 i) hp2).1
        have hcn1 : countGe n 1 = n.length := ns_countGe_one_eq_length hn
        have hcb2 := hcg_b_eq 2; omega
    · apply max_le
      · have hc1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length (hF_val _ hmem).2
        have hge := hlayer_ge_of_pair 2 (by omega) 2 1 (by omega) le_rfl (by omega)
          (by rw [hcg_a_eq 2]; have := hcg_n_gt 2 (by omega); omega)
          (by rw [hc1]; exact isValidSeq_length_pos (hF_val _ hmem).2)
        rw [hc1] at hge; exact hge
      · have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length (hF_val _ hmem).1
        have hge := hlayer_ge_of_pair 2 (by omega) 1 2 le_rfl (by omega) (by omega)
          (by rw [hc1]; exact isValidSeq_length_pos (hF_val _ hmem).1)
          (by rw [hcg_b_eq 2]; omega)
        rw [hc1] at hge; exact hge
  · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨hh3, hhD⟩
    refine hlayer_char h (by omega) _ (fun p hp i j hsum => ?_)
    by_cases hv3 : 3 ≤ p.2[j]
    · have hb := (hij_bound p hp i j 1 3 (isValidSeq_pos (hF_val p hp).1 i) hv3).2 le_rfl
      exact le_trans hb (le_max_right _ _)
    · by_cases hv2 : p.2[j] = 2
      · have hu : h - 1 ≤ p.1[i] := by omega
        have hb := (hij_bound p hp i j (h - 1) 2 hu (by omega)).1
        have hcg_u := hcg_n_gt (h - 1) (by omega)
        have hca := hcg_a_eq (h - 1); have hcb := hcg_b_eq 2
        exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
      · have hv1 : p.2[j] = 1 := by have := isValidSeq_pos (hF_val p hp).2 j; omega
        have hu : h ≤ p.1[i] := by omega
        have hb := (hij_bound p hp i j h 1 hu (by omega)).1
        have hcg_u := hcg_n_gt h hhD
        have hca := hcg_a_eq h; have hcm1 : countGe m 1 = m.length := ns_countGe_one_eq_length hm
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact hlayer_ge_of_pair (D + 1) (by omega) D 2 (by omega) (by omega) (by omega)
      (by rw [hcg_a_eq D]; have := hcg_n_gt D le_rfl; omega)
      (by rw [hcg_b_eq 2]; omega)

/-- A selective extraction closes when its edge credit pays the loss in the entire target. -/
theorem selective_drop_IH_close_of_target {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {Ks Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup) (hdisj_sub : Ks_sub.Pairwise Disjoint)
    (hsub_mem : ∀ K ∈ Ks_sub, K ∈ Ks)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (area : targetLFam (shiftFam n m d S k) ≤
      D * ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) k))
    (hL_lt : targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) k) < targetLFam (shiftFam n m d S k)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set e_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ_sub := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k
  set G_sub := deleteVertsEdges (delIntEdgesList G Ks_sub) X
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by
      have := oddDegDComp_card_eq (hcomp K (hsub_mem K hK)); omega)
  have hArr_sub : ArrowsFam G_sub F_sub := by
    have h := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks_sub hnd_sub hdisj_sub X
    dsimp only at h; rw [hw_eq] at h; exact h
  have hS_sub : ∀ z ∈ finsetAdd S (achievableSet Ks_sub X), z ≤ d + Δ_sub := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd_sub hw; rw [hw_eq] at this; omega
  have hIH_lb : targetLFam F_sub ≤ G_sub.edgeSet.ncard := hIH le_rfl hn hm hS_sub hArr_sub hL_lt
  have hGsub_edges : D * Δ_sub + e_sub + G_sub.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hdel_sub := delIntEdgesList_edges_sum G Ks_sub hdisj_sub
    have hsum_ind : (Ks_sub.map (fun K => (inducedOn G K).edgeSet.ncard)).sum = D * w_sub + e_sub := by
      have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, OddDegDComp G D K) →
          (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
            D * (L.map (fun K => (K.card - 1) / 2)).sum +
            (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons K L' ih =>
          intro hL; simp only [List.map_cons, List.sum_cons]
          have hK := oddDegDComp_edges (hL K (List.mem_cons_self ..))
          have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
          have hmul : D * ((K.card - 1) / 2 + (L'.map (fun C => (C.card - 1) / 2)).sum) =
              D * ((K.card - 1) / 2) + D * (L'.map (fun C => (C.card - 1) / 2)).sum := Nat.mul_add ..
          omega
      exact haux Ks_sub (fun K hK => hcomp K (hsub_mem K hK))
    have hX_sub : D * X.card + G_sub.edgeSet.ncard ≤ (delIntEdgesList G Ks_sub).edgeSet.ncard := by
      have hle_g : delIntEdgesList G Ks ≤ delIntEdgesList G Ks_sub := fun x y hxy => by
        by_contra hn
        obtain ⟨K, hK, hx, hy⟩ := (adj_sdiff_delIntEdgesList (Ks := Ks_sub) ⟨delIntEdgesList_le G Ks hxy, hn⟩).2
        exact ((delIntEdges_adj ..).mp (delIntEdgesList_le_delIntEdges_mem G Ks (hsub_mem K hK) hxy)).2 ⟨hx, hy⟩
      let E1 := (delIntEdgesList G Ks).edgeFinset \ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset
      let E2 := (delIntEdgesList G Ks_sub).edgeFinset \ G_sub.edgeFinset
      have hsub12 : E1 ⊆ E2 := fun e he => by
        rcases Finset.mem_sdiff.mp he with ⟨he1, hnot1⟩
        refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle_g (mem_edgeFinset.mp he1)), fun h2 => hnot1 ?_⟩
        induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset] at he1 h2 ⊢; exact ⟨he1, h2.2.1, h2.2.2⟩
      have hcard_le := Finset.card_le_card hsub12
      have hsub_a : (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset ⊆ (delIntEdgesList G Ks).edgeFinset :=
        fun e he => mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteVertsEdges_le _ _) (mem_edgeFinset.mp he))
      have hsub_b : G_sub.edgeFinset ⊆ (delIntEdgesList G Ks_sub).edgeFinset :=
        fun e he => mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteVertsEdges_le _ _) (mem_edgeFinset.mp he))
      have hc1 : E1.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset.card =
          (delIntEdgesList G Ks).edgeFinset.card := Finset.card_sdiff_add_card_eq_card hsub_a
      have hc2 : E2.card + G_sub.edgeFinset.card = (delIntEdgesList G Ks_sub).edgeFinset.card :=
        Finset.card_sdiff_add_card_eq_card hsub_b
      have hnc1 : (delIntEdgesList G Ks).edgeFinset.card = (delIntEdgesList G Ks).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (delIntEdgesList G Ks).coe_edgeFinset]
      have hnc2 : (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset.card =
          (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (deleteVertsEdges (delIntEdgesList G Ks) X).coe_edgeFinset]
      have hnc3 : (delIntEdgesList G Ks_sub).edgeFinset.card = (delIntEdgesList G Ks_sub).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (delIntEdgesList G Ks_sub).coe_edgeFinset]
      have hnc4 : G_sub.edgeFinset.card = G_sub.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, G_sub.coe_edgeFinset]
      omega
    have hmul : D * Δ_sub = D * w_sub + D * X.card := Nat.mul_add D w_sub X.card
    omega
  exact area.trans (by omega)

/-- **Reusable Selective-Dropping IH Closure**:
Given any sublist `Ks_sub` of `Ks` (`Nodup`, `Pairwise Disjoint`) with `W_{D+1}(F) ≤ e_const(Ks_sub)`,
`1 ≤ Δ_sub := w_tot(Ks_sub) + X.card`, and `∀ h ∈ Icc 1 D, layerW F h ≤ Δ_sub + layerW F_sub h`,
closes `targetLFam F ≤ G.edgeSet.ncard` via `hIH`! -/
theorem selective_drop_IH_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {Ks Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup) (hdisj_sub : Ks_sub.Pairwise Disjoint)
    (hsub_mem : ∀ K ∈ Ks_sub, K ∈ Ks)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_drop : ∀ h ∈ Finset.Icc 1 D,
      layerW (shiftFam n m d S k) h ≤
        ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks_sub X)) k) h)
    (hL_lt : targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) k) < targetLFam (shiftFam n m d S k)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set e_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ_sub := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k
  apply selective_drop_IH_close_of_target hn hm hS hG hIH hnd_sub hdisj_sub
    hsub_mem hcomp he_X _ hL_lt
  change targetLFam F ≤ D*Δ_sub+e_sub+targetLFam F_sub
  have hLF_eq : targetLFam F = ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h :=
    targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S k) hell
  have hsum_F : ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h =
      (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hsum_sub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub := by
    have hFsub_val := isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k
    by_cases hne : F_sub.Nonempty
    · have hell_pos : 1 ≤ ellFam F_sub 2 := by
        obtain ⟨p, hp⟩ := hne
        have h1 := isValidSeq_length_pos (hFsub_val p hp).1; have h2 := isValidSeq_length_pos (hFsub_val p hp).2
        have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hp
        have hm0 : ((⟨0, h1⟩ : Fin p.1.length), (⟨0, h2⟩ : Fin p.2.length)) ∈
            (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
              (fun q => q.1.val + 1 + (q.2.val + 1) = 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hs := Finset.le_sup (f := fun q : Fin p.1.length × Fin p.2.length => p.1[q.1] + p.2[q.2] - 1) hm0
        have hp1 := isValidSeq_pos (hFsub_val p hp).1 ⟨0, h1⟩
        have hp2 := isValidSeq_pos (hFsub_val p hp).2 ⟨0, h2⟩
        change p.1[(⟨0, h1⟩ : Fin p.1.length)] + p.2[(⟨0, h2⟩ : Fin p.2.length)] - 1 ≤ ellPair p.1 p.2 2 at hs
        change ellPair p.1 p.2 2 ≤ ellFam F_sub 2 at hle; omega
      have hsum_all := targetLFam_eq_sum_layerW_D hFsub_val (D := ellFam F_sub 2 - 1) (by
        change ellFam F_sub 2 = ellFam F_sub 2 - 1 + 1; omega)
      have hzero : ∀ h, ellFam F_sub 2 < h → layerW F_sub h = 0 := fun h hh => by
        unfold layerW; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjI, hj_ell⟩
        have hanti : ellFam F_sub j ≤ ellFam F_sub 2 := ellFam_antitone hFsub_val le_rfl (Finset.mem_Icc.mp hjI).1
        omega
      have hle_sum : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤
          ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h := by
        by_cases hle : D ≤ ellFam F_sub 2
        · exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by
            have := (Finset.mem_Icc.mp hx).2; omega⟩)
        · rw [show Finset.Icc 1 D = Finset.Icc 1 (ellFam F_sub 2) ∪ Finset.Icc (ellFam F_sub 2 + 1) D by
            ext x; simp; omega,
            Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
          have hz : ∑ h ∈ Finset.Icc (ellFam F_sub 2 + 1) D, layerW F_sub h = 0 :=
            Finset.sum_eq_zero (fun h hh => hzero h (by have := (Finset.mem_Icc.mp hh).1; omega))
          omega
      have hsum_all' : targetLFam F_sub = ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h := by
        have heq : ellFam F_sub 2 - 1 + 1 = ellFam F_sub 2 := by omega
        change targetLFam F_sub = ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2 - 1 + 1), layerW F_sub h at hsum_all
        rw [heq] at hsum_all; exact hsum_all
      rw [hsum_all']; exact hle_sum
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ∀ h, layerW F_sub h = 0 := fun h => by unfold layerW; simp [hne, lenFam]
      rw [Finset.sum_eq_zero (fun h _ => h0 h)]; exact Nat.zero_le _
  have hsum_drop : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
    calc ∑ h ∈ Finset.Icc 1 D, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 D, (Δ_sub + layerW F_sub h) := Finset.sum_le_sum (fun h hh => hW_drop h hh)
      _ = (∑ _h ∈ Finset.Icc 1 D, Δ_sub) + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := Finset.sum_add_distrib
      _ = D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  omega

end Erdos561
