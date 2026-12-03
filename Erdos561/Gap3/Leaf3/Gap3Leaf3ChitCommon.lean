module

public import Mathlib.Algebra.BigOperators.Intervals
public import Erdos561.Gap3.Leaf3.Gap3Leaf3
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common
public import Erdos561.Gap3.Leaf2.Gap3Leaf2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Helper: `countGe a u + countGe b v - 1 ≤ layerW F h` for any `(a, b) ∈ F` and `u + v ≥ h + 1`. -/
lemma layerW_ge_countGe_add_of_mem {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {a b : List ℕ} (hmem : (a, b) ∈ F) {h u v : ℕ} (huv : h + 1 ≤ u + v)
    (hcu : 1 ≤ countGe a u) (hcv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ layerW F h := by
  have ha_v : IsValidSeq a := (hF _ hmem).1
  have hb_v : IsValidSeq b := (hF _ hmem).2
  have hcu_le : countGe a u ≤ a.length := List.length_filter_le ..
  have hcv_le : countGe b v ≤ b.length := List.length_filter_le ..
  let i₀ : Fin a.length := ⟨countGe a u - 1, by omega⟩
  let j₀ : Fin b.length := ⟨countGe b v - 1, by omega⟩
  have hi₀ : u ≤ a[i₀] := (getElem_ge_iff_lt_countGe ha_v.2.2 i₀.isLt u).mpr (by dsimp only [i₀]; omega)
  have hj₀ : v ≤ b[j₀] := (getElem_ge_iff_lt_countGe hb_v.2.2 j₀.isLt v).mpr (by dsimp only [j₀]; omega)
  have hsub : Finset.Icc 2 (countGe a u + countGe b v) ⊆
      (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have hlen : a.length + b.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkI.1, by omega⟩, ?_⟩
    have hell_ge : a[i₀] + b[j₀] - 1 ≤ ellPair a b k :=
      ell_ge_of_le_add (isValidSeq_antitone ha_v) (isValidSeq_antitone hb_v) hkI.1 i₀ j₀
        (by dsimp only [i₀, j₀]; omega)
    have hfam_ge : ellPair a b k ≤ ellFam F k :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => ellPair p.1 p.2 k) hmem
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  change countGe a u + countGe b v + 1 - 2 ≤ layerW F h at hc
  omega

/-- For any `h ∈ Icc 3 D` strictly exceeding `max (countGe a_top h + b_top.length - 1)
(countGe a_top (h - 1) + countGe b_top 2 - 1)`, any achiever `(x, u, v)` of `layerW F h`
must satisfy `3 ≤ v`, `x₀ < x`, `countGe b_x v ≤ x - x₀ = a_top.length - a_x.length`,
`countGe a_x u + (x - x₀) = countGe a_top u`, `layerW F h ≤ countGe a_top u - 1`,
`b_x.length = b_top.length + (x - x₀)`, and `countGe b_x 2 = (x - x₀) + countGe b_top 2`. -/
theorem chit_achiever_props {D : ℕ} (_hD : 3 ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {h : ℕ} (hh : h ∈ Finset.Icc 3 D)
    (hChit : max (countGe a_top h + b_top.length - 1)
      (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h) :
    ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) ∧
    ∃ x ∈ S, ∃ u v : ℕ,
      x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW (shiftFam n m d S 0) h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ∧
      countGe (m.drop (d - x)) v ≤ x - x₀ ∧
      (n.drop x).length + (x - x₀) = a_top.length ∧
      countGe (n.drop x) u + (x - x₀) = countGe a_top u ∧
      layerW (shiftFam n m d S 0) h ≤ countGe a_top u - 1 ∧
      (m.drop (d - x)).length = b_top.length + (x - x₀) ∧
      countGe (m.drop (d - x)) 2 = (x - x₀) + countGe b_top 2 := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c0, hc0, ha_eq0, hb_eq0⟩
  have hc0z : c0 = 0 := by omega
  subst hc0z
  have ha_eq : a_top = n.drop x₀ := by
    rwa [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ha_eq0
  have hb_eq : b_top = m.drop (d - x₀) := by
    rwa [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hb_eq0
  have hx₀_le := hS x₀ hx₀S
  have hhI := Finset.mem_Icc.mp hh
  have hWh_pos : 1 ≤ layerW (shiftFam n m d S 0) h := by omega
  obtain ⟨x, hxS, u, v, hpx_mem, hu1, hv1, huv, hcu, hcv, hWh_le⟩ :=
    layerW_achieved_pair_k0 (d := d) (S := S) hn hm (by omega : 1 ≤ h) hWh_pos
  have hx_le := hS x hxS
  have hax_v : IsValidSeq (n.drop x) := (hF_val _ hpx_mem).1
  have hbx_v : IsValidSeq (m.drop (d - x)) := (hF_val _ hpx_mem).2
  have hca_h_pos : 1 ≤ countGe a_top h :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) h).mp (by omega))
  have hca_hm1_pos : 1 ≤ countGe a_top (h - 1) :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) (h - 1)).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hv3 : 3 ≤ v := by
    by_contra hv_lt; push Not at hv_lt
    have hv12 : v = 1 ∨ v = 2 := by omega
    rcases hv12 with rfl | rfl
    · have hu_eq : u = h := by omega
      subst u
      have h1 : countGe (n.drop x) h = countGe n h - x := ns_countGe_drop_antitone hn.2.2 x h
      have h2 : countGe a_top h = countGe n h - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ h
      have h3 : countGe (m.drop (d - x)) 1 = m.length - (d - x) := by
        rw [ns_countGe_one_eq_length hbx_v, List.length_drop]
      have h4 : b_top.length = m.length - (d - x₀) := by rw [hb_eq, List.length_drop]
      have h5 : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
      have h6 : 1 ≤ (m.drop (d - x)).length := isValidSeq_length_pos hbx_v
      rw [List.length_drop] at h6
      have : countGe (n.drop x) h + countGe (m.drop (d - x)) 1 = countGe a_top h + b_top.length := by omega
      omega
    · have hu_eq : u = h - 1 := by omega
      subst u
      have h1 : countGe (n.drop x) (h - 1) = countGe n (h - 1) - x := ns_countGe_drop_antitone hn.2.2 x (h - 1)
      have h2 : countGe a_top (h - 1) = countGe n (h - 1) - x₀ := by
        rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ (h - 1)
      have h3 : countGe (m.drop (d - x)) 2 = countGe m 2 - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) 2
      have h4 : countGe b_top 2 = countGe m 2 - (d - x₀) := by
        rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
      have : countGe (n.drop x) (h - 1) + countGe (m.drop (d - x)) 2 =
          countGe a_top (h - 1) + countGe b_top 2 := by omega
      omega
  have hcb_top_v0 : countGe b_top v = 0 := by
    by_contra hpos
    have h0 := isValidSeq_length_pos hb_v
    have : v ≤ b_top[0]'h0 := (getElem_ge_iff_lt_countGe hb_v.2.2 h0 v).mpr (by omega)
    omega
  have hcm_v_le : countGe m v ≤ d - x₀ := by
    have h1 : countGe b_top v = countGe m v - (d - x₀) := by
      rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) v
    omega
  have hcv_eq : countGe (m.drop (d - x)) v = countGe m v - (d - x) :=
    ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hx₀_lt_x : x₀ < x := by omega
  have hcv_le_dx : countGe (m.drop (d - x)) v ≤ x - x₀ := by omega
  have hax_len_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos hax_v
  have ha_len_eq : (n.drop x).length + (x - x₀) = a_top.length := by
    rw [ha_eq, List.length_drop, List.length_drop]
    rw [List.length_drop] at hax_len_pos; omega
  have hcu_eq : countGe (n.drop x) u + (x - x₀) = countGe a_top u := by
    have h1 : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
    have h2 : countGe a_top u = countGe n u - x₀ := by
      rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
    omega
  have hWh_le_ca : layerW (shiftFam n m d S 0) h ≤ countGe a_top u - 1 := by omega
  have hb_len_eq : (m.drop (d - x)).length = b_top.length + (x - x₀) := by
    have hbt_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
    rw [hb_eq, List.length_drop, List.length_drop]
    rw [hb_eq, List.length_drop] at hbt_pos; omega
  have hcb2_eq : countGe (m.drop (d - x)) 2 = (x - x₀) + countGe b_top 2 := by
    have h1 : countGe (m.drop (d - x)) 2 = countGe m 2 - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) 2
    have h2 : countGe b_top 2 = countGe m 2 - (d - x₀) := by
      rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
    omega
  exact ⟨x₀, hx₀S, ha_eq, hb_eq, x, hxS, u, v, hx₀_lt_x, hpx_mem, hu1, hv3, huv, hcu, hcv,
    hWh_le, hcv_le_dx, ha_len_eq, hcu_eq, hWh_le_ca, hb_len_eq, hcb2_eq⟩

/-- For any `K_star ∈ Ks` (`2 ≤ Ks.length`), `hEr K_star` ALWAYS fires (since every
`OddDegDComp` has `(D - bdryDef G D K) / 2 ≥ 1`) and yields:
`b_top.length ≤ layerW F D ≤ w_er + w_max' - 1 ≤ 2 * w_er - 1`. -/
theorem hEr_WD_ub {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks) :
    let Ks_er := Ks.erase K_star
    let w_er := (Ks_er.map (fun K' => (K'.card - 1) / 2)).sum
    b_top.length ≤ layerW (shiftFam n m d S 0) D ∧
    (∃ K'' ∈ Ks_er, layerW (shiftFam n m d S 0) D ≤ w_er + K''.card / 2 - 1) ∧
    layerW (shiftFam n m d S 0) D ≤ 2 * w_er - 1 := by
  intro Ks_er w_er
  set F := shiftFam n m d S 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hW_pos : 1 ≤ W := by omega
  have ht_le_WD : b_top.length ≤ layerW F D := by
    have hcb1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_v
    have hle := layerW_ge_countGe_add_of_mem hF_val hmem (h := D) (u := D) (v := 1)
      (by omega) hcaD_pos (by rw [hcb1]; exact isValidSeq_length_pos hb_v)
    rw [hcb1] at hle
    change countGe a_top D + b_top.length - 1 ≤ layerW F D at hle
    omega
  have hnd_er : Ks_er.Nodup := hnd.erase K_star
  have hmem_er : ∀ K ∈ Ks_er, K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
  have hW_le_ecer : W ≤ (Ks_er.map (fun K' => (D - bdryDef G D K') / 2)).sum := by
    by_cases hW1 : W = 1
    · have hlen_er : 1 ≤ Ks_er.length := by rw [List.length_erase_of_mem hK_mem]; omega
      cases hL : Ks_er with
      | nil => simp [hL] at hlen_er
      | cons K' rest =>
        have hK' : K' ∈ Ks := hmem_er K' (by simp [hL])
        have hb' := (hcomp K' hK').hb_le
        simp only [List.map_cons, List.sum_cons]; omega
    · have hperm : Ks.Perm (K_star :: Ks_er) := List.perm_cons_erase hK_mem
      have hsum := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      rw [List.map_cons, List.sum_cons] at hsum
      have h4 : 4 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right _ hD
      have hsplit : D * W = D * (W - 1) + D := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hW_pos]
      change D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum at hWtop_2e
      omega
  obtain ⟨h', hh'I, hh'_lt⟩ := hEr K_star hK_mem hW_le_ecer
  have hh'I' := Finset.mem_Icc.mp hh'I
  have hWD_le_Wh' : layerW F D ≤ layerW F h' := layerW_antitone_h F hh'I'.2
  have hKs_er_ne : Ks_er ≠ [] := by
    intro hemp
    have hlen : Ks_er.length = Ks.length - 1 := List.length_erase_of_mem hK_mem
    rw [hemp] at hlen; simp at hlen; omega
  have htoF_ne : Ks_er.toFinset.Nonempty := by
    cases hL : Ks_er with
    | nil => exact absurd hL hKs_er_ne
    | cons K' _ => exact ⟨K', List.mem_toFinset.mpr (by simp)⟩
  obtain ⟨K'', hK''_memF, hK''_max⟩ := Finset.exists_max_image Ks_er.toFinset (fun K => K.card / 2) htoF_ne
  have hK''_mem : K'' ∈ Ks_er := List.mem_toFinset.mp hK''_memF
  have hw_max : ∀ C ∈ Ks_er, C.card / 2 ≤ K''.card / 2 :=
    fun C hC => hK''_max C (List.mem_toFinset.mpr hC)
  have hw_er_eq : (Ks_er.map (fun K => K.card / 2)).sum = w_er := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_er K hK)); omega)
  have hK''_le_wer : K''.card / 2 ≤ w_er := by
    rw [← hw_er_eq]
    exact List.le_sum_of_mem (xs := Ks_er.map (fun K => K.card / 2)) (List.mem_map.mpr ⟨K'', hK''_mem, rfl⟩)
  have hWh'_pos : 1 ≤ layerW F h' := by
    change w_er + X.card + _ < layerW F h' at hh'_lt; omega
  have hWh'_sharp : layerW F h' ≤ w_er + K''.card / 2 - 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨x, _, u, v, hpx, _, _, huv, hcu, hcv, hWh_le⟩ :=
      layerW_achieved_pair_k0 (d := d) (S := S) hn hm hh'I'.1 hWh'_pos
    change layerW F h' ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 at hWh_le
    have htrap : ∀ y ∈ achievableSet Ks_er X, y < countGe (n.drop x) u →
        ((Ks_er.map (fun K => K.card / 2)).sum + X.card) - y < countGe (m.drop (d - x)) v → False := by
      intro y hyA hya hyb
      have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_er
        (fun K hK => (hcomp K (hmem_er K hK)).hodd) hyA (h := h') (u := u) (v := v) hh'I'.1
        (by omega) hya (by change w_er + X.card - y < countGe (m.drop (d - x)) v; rw [← hw_er_eq]; exact hyb)
      have hh'_lt' : w_er + X.card + layerW (shiftFam n m (d + (w_er + X.card))
          (finsetAdd S (achievableSet Ks_er X)) 0) h' < layerW F h' := hh'_lt
      change countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ≤
        w_er + X.card + layerW (shiftFam n m (d + (w_er + X.card))
          (finsetAdd S (achievableSet Ks_er X)) 0) h' at hd
      omega
    have hsum_gt : (Ks_er.map (fun K => K.card / 2)).sum + X.card <
        countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 := by
      have hh'_lt' : w_er + X.card + layerW (shiftFam n m (d + (w_er + X.card))
          (finsetAdd S (achievableSet Ks_er X)) 0) h' < layerW F h' := hh'_lt
      omega
    have hΔ'_mem : (Ks_er.map (fun K => K.card / 2)).sum + X.card ∈ achievableSet Ks_er X :=
      mem_achievableSet_iff.mpr ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl,
        by rw [List.sum_toFinset _ hnd_er]⟩
    have hnot_trap : ∃ y₀ ∈ achievableSet Ks_er X,
        y₀ < ((Ks_er.map (fun K => K.card / 2)).sum + X.card) + 1 ∧
        ((Ks_er.map (fun K => K.card / 2)).sum + X.card) - y₀ < countGe (m.drop (d - x)) v :=
      ⟨(Ks_er.map (fun K => K.card / 2)).sum + X.card, hΔ'_mem, by omega, by omega⟩
    obtain ⟨K_g, hKg_mem, Ks₁_g, hKs₁_g, _, _, hca_le, _, _, hcb_le⟩ :=
      exists_gap_partition_tight_upper hnd_er hcu hcv hsum_gt htrap hnot_trap
    have hKg_le : K_g.card / 2 ≤ K''.card / 2 := hw_max K_g hKg_mem
    have hsplit_er : (∑ K ∈ Ks₁_g, K.card / 2) +
        (∑ K ∈ (Ks_er.toFinset.erase K_g) \ Ks₁_g, K.card / 2) + K_g.card / 2 = w_er := by
      have h1 : (∑ K ∈ (Ks_er.toFinset.erase K_g) \ Ks₁_g, K.card / 2) +
          (∑ K ∈ Ks₁_g, K.card / 2) = ∑ K ∈ Ks_er.toFinset.erase K_g, K.card / 2 :=
        Finset.sum_sdiff hKs₁_g
      have h2 : K_g.card / 2 + ∑ K ∈ Ks_er.toFinset.erase K_g, K.card / 2 =
          ∑ K ∈ Ks_er.toFinset, K.card / 2 :=
        Finset.add_sum_erase Ks_er.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hKg_mem)
      rw [List.sum_toFinset _ hnd_er, hw_er_eq] at h2; omega
    omega
  exact ⟨ht_le_WD, ⟨K'', hK''_mem, le_trans hWD_le_Wh' hWh'_sharp⟩, by omega⟩

/-- **Unconditional `V_in` Star-Forest Bounds (`uncond_Vin_vertex_edge_bounds`)**:
For ANY subset `K_in` of pairwise disjoint odd components with `V_in = K_in.biUnion id`
and `R` whose every edge is either inside some `K ∈ K_in` or in `H_R`, any copy
`c : (starForestL a).Copy R` satisfies:
1. Un-dropped forest edge bound: `a.length + excessSum a ≤ 2 * (∑ K ∈ K_in, K.card / 2) + H_R.edgeSet.ncard`.
2. Unconditional vertex bound: `2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard`.
3. Sharp `Δ(H_R) ≤ 1` bound:
   `(∀ v, H_R.degree v ≤ 1) → countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard`. -/
theorem uncond_Vin_vertex_edge_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_in : Finset (Finset (Fin N))}
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd : ∀ K ∈ K_in, Odd K.card)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_in := K_in.biUnion id
    (a.length + excessSum a ≤ 2 * (∑ K ∈ K_in, K.card / 2) + H_R.edgeSet.ncard) ∧
    (2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard) := by
  intro V_in
  let S_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l : Fin a[i] => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let H_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l : Fin a[i] => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hpart_i : ∀ i : Fin a.length, (S_i i).card + (H_i i).card = a[i] := fun i => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change (H_i i).card + (S_i i).card = a[i] at h1; omega
  have hsum_ai : ∑ i : Fin a.length, a[i] = a.length + excessSum a := by
    have h1 : ∀ i : Fin a.length, a[i] = 1 + (a[i] - 1) := fun i => by
      have := isValidSeq_pos ha i; omega
    calc ∑ i : Fin a.length, a[i]
        = ∑ i : Fin a.length, (1 + (a[i] - 1)) := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = (∑ _i : Fin a.length, 1) + ∑ i : Fin a.length, (a[i] - 1) := Finset.sum_add_distrib
      _ = a.length + excessSum a := by simp [excessSum]
  have hH_le : ∑ i : Fin a.length, (H_i i).card ≤ H_R.edgeSet.ncard := by
    let P : Finset (Σ i : Fin a.length, Fin a[i]) :=
      Finset.univ.filter (fun p => H_R.Adj (c ⟨p.1, 0⟩) (c ⟨p.1, p.2.succ⟩))
    have hP_card : P.card = ∑ i : Fin a.length, (H_i i).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => p)
        (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun _ _ _ _ h => h)
        (fun p hp => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)
    rw [← hP_card, ← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn
      (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, p.2.succ⟩))
      (fun p hp => by
        rw [Finset.mem_coe, H_R.mem_edgeFinset]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := c.injective h1; have h2' := c.injective h2
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'
          subst hi
          have hl : l₁.succ = l₂.succ := eq_of_heq (Sigma.mk.inj h2').2
          exact congrArg (Sigma.mk i₁) (Fin.succ_injective _ hl)
        · have h1' := c.injective h1
          have hi : p₁.1 = p₂.1 := congrArg (fun q : Σ i : Fin a.length, Fin (a[i] + 1) => q.1) h1'
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          dsimp only at hi; subst hi
          have h0 : (0 : Fin (a[i₁] + 1)) = l₂.succ := eq_of_heq (Sigma.mk.inj h1').2
          exact absurd h0.symm (Fin.succ_ne_zero _))
  have hS_in_K : ∀ (i : Fin a.length) (l : Fin a[i]), l ∈ S_i i →
      ∃ K ∈ K_in, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun i l hl => by
    have hnotH : ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := (Finset.mem_filter.mp hl).2
    have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
        simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
    rcases hR_cov _ _ hRadj with hK | hH
    · exact hK
    · exact absurd hH hnotH
  let V_i (i : Fin a.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ V_in)
  have hVi_disj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint V_i := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1 with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Vi : ∑ i : Fin a.length, (V_i i).card ≤ V_in.card := by
    rw [← Finset.card_biUnion hVi_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ v hv => (Finset.mem_filter.mp hv).2))
  have hSi_le_Vi : ∀ i : Fin a.length, (S_i i).Nonempty → (S_i i).card + 1 ≤ (V_i i).card := fun i hne => by
    obtain ⟨l₀, hl₀⟩ := hne
    obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K i l₀ hl₀
    have h0V : c ⟨i, 0⟩ ∈ V_i i := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩⟩
    have hsub : insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ V_i i := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact h0V
      · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
        obtain ⟨K, hK, _, hlK⟩ := hS_in_K i l hl
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩⟩
    have hnotmem : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l, _, heq⟩
      have h0 : l.succ = (0 : Fin (a[i] + 1)) := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
      exact Fin.succ_ne_zero _ h0
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj] at hcard
    exact hcard
  have hbound1 : a.length + excessSum a ≤ 2 * (∑ K ∈ K_in, K.card / 2) + H_R.edgeSet.ncard := by
    have hS_tot : ∑ i : Fin a.length, (S_i i).card ≤ 2 * (∑ K ∈ K_in, K.card / 2) := by
      let S_K (K : Finset (Fin N)) : Finset (Fin a.length) :=
        Finset.univ.filter (fun i => (S_i i).Nonempty ∧ c ⟨i, 0⟩ ∈ K)
      have hK_bd : ∀ K ∈ K_in, ∑ i ∈ S_K K, (S_i i).card ≤ 2 * (K.card / 2) := fun K hK => by
        by_cases hSK_e : (S_K K).Nonempty
        · have hV_sub : ∀ i ∈ S_K K, insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ K := by
            intro i hi v hv
            have hi' := Finset.mem_filter.mp hi
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hi'.2.2
            · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
              obtain ⟨K', hK', h0K', hlK'⟩ := hS_in_K i l hl
              have hEq : K' = K := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj hK' hK hne) h0K' hi'.2.2
              exact hEq ▸ hlK'
          have hsum_le : ∑ i ∈ S_K K, ((S_i i).card + 1) ≤ K.card := by
            let f (i : Fin a.length) : Finset (Fin N) :=
              insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩))
            have hf_card : ∀ i ∈ S_K K, (f i).card = (S_i i).card + 1 := fun i _ => by
              have hnotmem : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := by
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, _, heq⟩
                exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
              have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ heq =>
                Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
              rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
            have hf_disj : (S_K K : Set (Fin a.length)).PairwiseDisjoint f := fun i₁ _ i₂ _ hne => by
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
              have hmem_star : ∀ i v, v ∈ f i → ∃ j : Fin (a[i] + 1), c ⟨i, j⟩ = v := fun i v hv => by
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact ⟨0, rfl⟩
                · rcases Finset.mem_image.mp hv' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
              obtain ⟨j₁, hj₁⟩ := hmem_star i₁ v hv₁
              obtain ⟨j₂, hj₂⟩ := hmem_star i₂ v hv₂
              exact hne (congrArg Sigma.fst (c.injective (hj₁.trans hj₂.symm)))
            calc ∑ i ∈ S_K K, ((S_i i).card + 1)
                = ∑ i ∈ S_K K, (f i).card := Finset.sum_congr rfl (fun i hi => (hf_card i hi).symm)
              _ = ((S_K K).biUnion f).card := (Finset.card_biUnion hf_disj).symm
              _ ≤ K.card := Finset.card_le_card (Finset.biUnion_subset.mpr hV_sub)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
          have h1 : 1 ≤ (S_K K).card := Finset.card_pos.mpr hSK_e
          rcases hodd K hK with ⟨m, hm⟩; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hSK_e; rw [hSK_e]; simp
      have htot_eq : ∑ i : Fin a.length, (S_i i).card = ∑ K ∈ K_in, ∑ i ∈ S_K K, (S_i i).card := by
        rw [← Finset.sum_biUnion]
        · refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)).symm
          by_contra hne
          have hpos : (S_i i).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨l₀, hl₀⟩ := hpos
          obtain ⟨K, hK, h0K, _⟩ := hS_in_K i l₀ hl₀
          exact hnot (Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l₀, hl₀⟩, h0K⟩⟩)
        · intro K₁ hK₁ K₂ hK₂ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
          exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hne) (Finset.mem_filter.mp hi₁).2.2 (Finset.mem_filter.mp hi₂).2.2
      rw [htot_eq, Finset.mul_sum]
      exact Finset.sum_le_sum hK_bd
    have hsplit_a : ∑ i : Fin a.length, (S_i i).card + ∑ i : Fin a.length, (H_i i).card = a.length + excessSum a := by
      rw [← Finset.sum_add_distrib, ← hsum_ai]
      exact Finset.sum_congr rfl (fun i _ => hpart_i i)
    omega
  have hbound2 : 2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard := by
    have hper_i : ∀ i : Fin a.length, 2 * (S_i i).card ≤ (V_i i).card + (a[i] - 1) := fun i => by
      by_cases hne : (S_i i).Nonempty
      · have hv := hSi_le_Vi i hne
        have hs : (S_i i).card ≤ a[i] := by have := hpart_i i; omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    have hsum_2S : 2 * ∑ i : Fin a.length, (S_i i).card ≤ V_in.card + excessSum a := by
      rw [Finset.mul_sum]
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
      rw [Finset.sum_add_distrib] at h1
      change ∑ i : Fin a.length, 2 * (S_i i).card ≤ (∑ i : Fin a.length, (V_i i).card) + excessSum a at h1
      omega
    have hsplit_a : ∑ i : Fin a.length, (S_i i).card + ∑ i : Fin a.length, (H_i i).card = a.length + excessSum a := by
      rw [← Finset.sum_add_distrib, ← hsum_ai]
      exact Finset.sum_congr rfl (fun i _ => hpart_i i)
    omega
  have hbound3 : (∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard := fun hHR_deg => by
    have hper_i : ∀ i : Fin a.length,
        (S_i i).card + (if 2 ≤ a[i] then 1 else 0) ≤ (V_i i).card := fun i => by
      by_cases h2 : 2 ≤ a[i]
      · simp only [h2, ↓reduceIte]
        have hHi_le1 : (H_i i).card ≤ 1 := by
          have hsub : (H_i i).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
            exact (H_R.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (H_i i) := fun l₁ _ l₂ _ heq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg _)
        have hSi_pos : 1 ≤ (S_i i).card := by have := hpart_i i; omega
        exact hSi_le_Vi i (Finset.card_pos.mp hSi_pos)
      · simp only [h2, ↓reduceIte, add_zero]
        by_cases hne : (S_i i).Nonempty
        · have := hSi_le_Vi i hne; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    have hsum_ge2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 1 else 0) = countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter]
    have hsum_all := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    rw [Finset.sum_add_distrib, hsum_ge2] at hsum_all
    have hsplit_a : ∑ i : Fin a.length, (S_i i).card + ∑ i : Fin a.length, (H_i i).card = a.length + excessSum a := by
      rw [← Finset.sum_add_distrib, ← hsum_ai]
      exact Finset.sum_congr rfl (fun i _ => hpart_i i)
    omega
  exact ⟨hbound1, hbound2, hbound3⟩

lemma star_pack_selected_sum_le {N D v : ℕ} (hv : 2 ≤ v) {G R H_R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_in : Finset (Finset (Fin N))} (hKin_sub : K_in ⊆ Ks.toFinset)
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hHR_le : H_R ≤ delIntEdgesList G Ks)
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    ∑ i ∈ (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])), (b[i] + 1) ≤
      ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
  let I_v : Finset (Fin b.length) := Finset.univ.filter (fun i => v ≤ b[i])
  have hcenter_in : ∀ i ∈ I_v, ∃ K ∈ K_in, c ⟨i, 0⟩ ∈ K := fun i hi => by
    have hvi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
    by_contra hnot; push Not at hnot
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (show (starForestL b).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
      rcases hR_cov _ _ hRadj with ⟨K, hK, h0K, _⟩ | hH
      · exact absurd h0K (hnot K hK)
      · exact (H_R.mem_neighborFinset ..).mpr hH
    have hinj : Set.InjOn (fun l : Fin b[i] => c ⟨i, l.succ⟩) (Finset.univ : Finset (Fin b[i])) :=
      fun l₁ _ l₂ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin, H_R.card_neighborFinset_eq_degree] at hc
    have := hHR_deg (c ⟨i, 0⟩); omega
  let I_K (K : Finset (Fin N)) : Finset (Fin b.length) := I_v.filter (fun i => c ⟨i, 0⟩ ∈ K)
  have hsum_Iv : ∑ i ∈ I_v, (b[i] + 1) = ∑ K ∈ K_in, ∑ i ∈ I_K K, (b[i] + 1) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp only [Finset.mem_biUnion, I_K, Finset.mem_filter]
      exact ⟨fun hi => by obtain ⟨K, hK, h0K⟩ := hcenter_in i hi; exact ⟨K, hK, hi, h0K⟩,
        fun ⟨_, _, hi, _⟩ => hi⟩
    · intro K₁ hK₁ K₂ hK₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
      exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hne) (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  rw [show (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])) = I_v from rfl, hsum_Iv]
  refine Finset.sum_le_sum (fun K hK => ?_)
  have hK_Ks : K ∈ Ks := List.mem_toFinset.mp (hKin_sub hK)
  let In_v (i : Fin b.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ K)
  let Out_e (i : Fin b.length) : Finset (Sym2 (Fin N)) :=
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hper_i : ∀ i ∈ I_K K, b[i] + 1 ≤ (In_v i).card + (Out_e i).card := fun i hi => by
    have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
    let Lin := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)
    let Lout := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)
    have hLsum : Lin.card + Lout.card = b[i] := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
        (p := fun l => c ⟨i, l.succ⟩ ∈ K)
      simp only [Finset.card_univ, Fintype.card_fin] at h1; exact h1
    have hIn_ge : Lin.card + 1 ≤ (In_v i).card := by
      have hsub : insert (c ⟨i, 0⟩) (Lin.image (fun l => c ⟨i, l.succ⟩)) ⊆ In_v i := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0K⟩
        · rcases Finset.mem_image.mp hw' with ⟨l, hl, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
      have hnot0 : c ⟨i, 0⟩ ∉ Lin.image (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
      have hinj : Set.InjOn (fun l : Fin b[i] => c ⟨i, l.succ⟩) Lin := fun l₁ _ l₂ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn hinj] at hc; exact hc
    have hOut_ge : Lout.card ≤ (Out_e i).card := by
      have hinj : Set.InjOn (fun l : Fin b[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) Lout := fun l₁ _ l₂ _ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective h2)).2)
        · exact absurd (eq_of_heq (Sigma.mk.inj (c.injective h1)).2).symm (Fin.succ_ne_zero _)
      rw [Finset.card_image_of_injOn hinj]
    omega
  have hsum_In : ∑ i ∈ I_K K, (In_v i).card ≤ K.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ w hw => (Finset.mem_filter.mp hw).2))
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hw₁).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hw₂).1 with ⟨j₂, _, heq⟩
      exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Out : ∑ i ∈ I_K K, (Out_e i).card ≤ bdryDef G D K := by
    have hbdry_eq := bdryEdgeCount_le_sum_bdryDef hHR_le hcomp (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hK_Ks))
    simp only [Finset.sum_singleton] at hbdry_eq
    refine le_trans ?_ hbdry_eq
    unfold bdryEdgeCount
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (Finset.biUnion_subset.mpr (fun i hi e he => ?_))
      have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      have hl_notK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (show (starForestL b).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
      have hHadj : H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        rcases hR_cov _ _ hRadj with ⟨K', hK', h0K', hlK'⟩ | hH
        · have hEq : K' = K := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj hK' hK hne) h0K' h0K
          exact absurd (hEq ▸ hlK') hl_notK
        · exact hH
      exact Finset.mem_filter.mpr ⟨H_R.mem_edgeFinset.mpr hHadj, c ⟨i, 0⟩,
        Finset.mem_biUnion.mpr ⟨K, Finset.mem_singleton_self K, h0K⟩, Sym2.mem_mk_left ..⟩
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨l₂, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Sigma.fst (c.injective h1)).symm
      · exact hne (congrArg Sigma.fst (c.injective h1)).symm
  have hsum := Finset.sum_le_sum hper_i
  have hsumR : ∑ i ∈ I_K K, ((In_v i).card + (Out_e i).card) =
      (∑ i ∈ I_K K, (In_v i).card) + ∑ i ∈ I_K K, (Out_e i).card := Finset.sum_add_distrib
  omega

/-- **Degree-`v` Star-Packing Sum Bound (`deg_v_star_pack_sum_bound`)**:
If `R ≤ G` has every edge either inside some `K ∈ K_in` or in `H_R`, and `H_R ≤ delIntEdgesList G Ks`
with `∀ w, H_R.degree w ≤ v - 1` (`2 ≤ v`), then EVERY star of degree `≥ v` in `c : (starForestL b).Copy R`
must be centered inside some `K ∈ K_in`, yielding the sharp excess-preserving packing bound:
`v * countGe b v + ∑ h ∈ Finset.Icc v D, countGe b h ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K)`. -/
theorem deg_v_star_pack_sum_bound {N D v : ℕ} (hv : 2 ≤ v) {G R H_R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_in : Finset (Finset (Fin N))} (hKin_sub : K_in ⊆ Ks.toFinset)
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hHR_le : H_R ≤ delIntEdgesList G Ks)
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {b : List ℕ} (hb_leD : ∀ i : Fin b.length, b[i] ≤ D) (c : (starForestL b).Copy R) :
    v * countGe b v + ∑ h ∈ Finset.Icc v D, countGe b h ≤
      ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
  let I_v : Finset (Fin b.length) := Finset.univ.filter (fun i => v ≤ b[i])
  have hlhs_eq : v * countGe b v + ∑ h ∈ Finset.Icc v D, countGe b h = ∑ i ∈ I_v, (b[i] + 1) := by
    have hsum_cnt : ∑ h ∈ Finset.Icc v D, countGe b h = ∑ i ∈ I_v, (b[i] + 1 - v) := by
      have h1 : ∀ h ∈ Finset.Icc v D, countGe b h =
          ∑ i ∈ I_v, if h ≤ b[i] then 1 else 0 := fun h hh => by
        rw [countGe_eq_card_fin, Finset.card_filter]
        refine (Finset.sum_subset (Finset.filter_subset ..) (fun i _ hnot => ?_)).symm
        have hlt : b[i] < v := by
          by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        have hv_le : v ≤ h := (Finset.mem_Icc.mp hh).1
        rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hbiD : b[i] ≤ D := hb_leD i
      rw [← Finset.card_filter]
      have hEq : (Finset.Icc v D).filter (fun h => h ≤ b[i]) = Finset.Icc v b[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hEq, Nat.card_Icc]
    have hIv_card : I_v.card = countGe b v := (countGe_eq_card_fin b v).symm
    rw [hsum_cnt, ← hIv_card]
    have hmul : v * I_v.card = ∑ _i ∈ I_v, v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hvi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
    omega
  rw [hlhs_eq]
  exact star_pack_selected_sum_le hv hcomp hKin_sub hdisj hHR_le hHR_deg hR_cov c

/-- **Degree-`v` Star-Packing Bound (`deg_v_star_pack_bound`)**:
If `R ≤ G` has every edge either inside some `K ∈ K_in` or in `H_R`, and `H_R ≤ delIntEdgesList G Ks`
with `∀ w, H_R.degree w ≤ v - 1` (`2 ≤ v`), then EVERY star of degree `≥ v` in `c : (starForestL b).Copy R`
must be centered inside some `K ∈ K_in`, yielding:
`(v + 1) * countGe b v ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K)`. -/
theorem deg_v_star_pack_bound {N D v : ℕ} (hv : 2 ≤ v) {G R H_R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_in : Finset (Finset (Fin N))} (hKin_sub : K_in ⊆ Ks.toFinset)
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hHR_le : H_R ≤ delIntEdgesList G Ks)
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    (v + 1) * countGe b v ≤ ∑ K ∈ K_in, (K.card + bdryDef G D K) := by
  let I_v : Finset (Fin b.length) := Finset.univ.filter (fun i => v ≤ b[i])
  have hIv_card : I_v.card = countGe b v := (countGe_eq_card_fin b v).symm
  rw [← hIv_card]
  have hcount : (v + 1) * I_v.card = ∑ _i ∈ I_v, (v + 1) := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcount]
  exact (Finset.sum_le_sum (fun i hi => Nat.add_le_add_right (Finset.mem_filter.mp hi).2 1)).trans
    (star_pack_selected_sum_le hv hcomp hKin_sub hdisj hHR_le hHR_deg hR_cov c)

theorem capped_greedy_peel_all_cutoffs {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  suffices ∀ k : ℕ, ∀ hm : ℕ, 2 ≤ hm → hm + k = d_hi + 1 →
      ∃ Us : ℕ → Finset (Fin N),
        Us (d_hi + 1) = ∅ ∧
        (Us hm).card ≤ M ∧
        (∀ h ∈ Finset.Icc hm d_hi, Us (h + 1) ⊆ Us h) ∧
        (∀ h ∈ Finset.Icc hm (d_hi + 1),
          (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
        (∀ h₀ ∈ Finset.Icc hm (d_hi + 1), (h₀ - 1) * (Us h₀).card +
          (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) + (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) by
    exact this (d_hi + 1 - h_min) h_min h1 (by omega)
  intro k
  induction k with
  | zero =>
    intro hm _ heq
    have hhm : hm = d_hi + 1 := by omega
    subst hhm
    refine ⟨fun _ => ∅, rfl, Nat.zero_le _, fun _ _ => Finset.Subset.rfl, fun h hh => Or.inr (fun v => ?_), ?_⟩
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; rw [deleteVertsEdges_empty]; have := hHdeg v; omega
    · intro h₀ hh₀
      have hh₀_eq : h₀ = d_hi + 1 := by have := Finset.mem_Icc.mp hh₀; omega
      subst hh₀_eq
      rw [Finset.Icc_eq_empty (by omega : ¬ d_hi + 1 ≤ d_hi)]; simp [deleteVertsEdges_empty]
  | succ k ih =>
    intro hm h1 heq
    obtain ⟨Us', hUtop, hUleM, hUmono, hUdeg, hUe⟩ := ih (hm + 1) (by omega) (by omega)
    set H_cur := deleteVertsEdges H (Us' (hm + 1))
    obtain ⟨U_step, hstep_le, hstep_pos, hstep_e, hstep_end⟩ :=
      greedy_peel_deg_ge H_cur (d_min := hm) (by omega) (M - (Us' (hm + 1)).card)
    have hdisj_step : Disjoint U_step (Us' (hm + 1)) := by
      refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
      have hpos := hstep_pos v hv1
      have h0 : H_cur.degree v = 0 := by
        rw [← H_cur.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 hv2
      omega
    let Us : ℕ → Finset (Fin N) := fun h => if h = hm then U_step ∪ Us' (hm + 1) else Us' h
    have hdel_eq : deleteVertsEdges H (U_step ∪ Us' (hm + 1)) = deleteVertsEdges H_cur U_step := by
      ext x y; simp only [H_cur, deleteVertsEdges, Finset.mem_union, not_or]; tauto
    have hcard_hm : (Us hm).card = U_step.card + (Us' (hm + 1)).card := by
      simp only [Us, ↓reduceIte, Finset.card_union_of_disjoint hdisj_step]
    refine ⟨Us, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Us]; rw [if_neg (by omega)]; exact hUtop
    · omega
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = hm
      · subst hheq; dsimp only [Us]; rw [if_pos rfl, if_neg (by omega)]; exact Finset.subset_union_right
      · dsimp only [Us]; rw [if_neg hheq, if_neg (by omega)]
        exact hUmono h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = hm
      · subst hheq
        rcases hstep_end with hcard | hdeg
        · exact Or.inl (by omega)
        · refine Or.inr (fun v => ?_)
          have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H_cur U_step := by
            simp only [Us, ↓reduceIte]; exact hdel_eq
          exact hEqG ▸ hdeg v
      · have hEqU : Us h = Us' h := by simp only [Us, hheq, ↓reduceIte]
        rw [hEqU]
        exact hUdeg h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h₀ hh₀; have hh₀I := Finset.mem_Icc.mp hh₀
      by_cases hheq : h₀ = hm
      · subst hheq
        have hUe1 := hUe (h₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hsum_split : ∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card =
            (Us h₀).card + ∑ v ∈ Finset.Icc (h₀ + 1) d_hi, (Us' v).card := by
          rw [show Finset.Icc h₀ d_hi = insert h₀ (Finset.Icc (h₀ + 1) d_hi) by ext v; simp; omega,
              Finset.sum_insert (by simp)]
          congr 1; exact Finset.sum_congr rfl fun v hv => by
            have := (Finset.mem_Icc.mp hv).1; simp only [Us, show v ≠ h₀ by omega, ↓reduceIte]
        have hEqG : deleteVertsEdges H (Us h₀) = deleteVertsEdges H_cur U_step := by
          simp only [Us, ↓reduceIte]; exact hdel_eq
        rw [hsum_split, hEqG, hcard_hm]
        have hmul1 : (h₀ - 1) * (U_step.card + (Us' (h₀ + 1)).card) + (U_step.card + (Us' (h₀ + 1)).card) =
            h₀ * U_step.card + h₀ * (Us' (h₀ + 1)).card := by
          rw [← Nat.add_one_mul, show h₀ - 1 + 1 = h₀ by omega, Nat.mul_add]
        rw [show h₀ + 1 - 1 = h₀ by omega] at hUe1
        linarith only [hUe1, hstep_e, hmul1]
      · have hsum_eq : ∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card = ∑ v ∈ Finset.Icc h₀ d_hi, (Us' v).card :=
          Finset.sum_congr rfl fun v hv => by
            have := (Finset.mem_Icc.mp hv).1; simp only [Us, show v ≠ hm by omega, ↓reduceIte]
        simpa only [Us, hheq, ↓reduceIte, hsum_eq] using hUe h₀ (Finset.mem_Icc.mpr ⟨by omega, hh₀I.2⟩)

/-- **Capped Downward Greedy Peeling (`capped_greedy_peel_downwards`)**:
Peels `H` downwards from `d_hi` down to `h_min` (with `2 ≤ h_min ≤ d_hi + 1`), stopping
once `M` vertices have been peeled in total. Produces `Us : ℕ → Finset (Fin N)` such that:
- `Us (d_hi + 1) = ∅`, `Us (h + 1) ⊆ Us h`, `(Us h_min).card ≤ M`,
- For every `h ∈ Icc h_min (d_hi + 1)`: `(Us h).card = M ∨ ∀ v, (deleteVertsEdges H (Us h)).degree v ≤ h - 1`,
- `(h_min - 1) * (Us h_min).card + (∑ h ∈ Icc h_min d_hi, (Us h).card) + (deleteVertsEdges H (Us h_min)).edgeSet.ncard ≤ H.edgeSet.ncard`. -/
theorem capped_greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (h_min - 1) * (Us h_min).card + (∑ h ∈ Finset.Icc h_min d_hi, (Us h).card) +
        (deleteVertsEdges H (Us h_min)).edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨Us, top, cap, mono, deg, bound⟩ := capped_greedy_peel_all_cutoffs H h1 hle hHdeg M
  exact ⟨Us, top, cap, mono, deg, bound h_min (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)⟩

/-- **Red-Cover Degree-`≥ 2` Bound (`red_cover_a_x_deg2_bound`)**:
If every edge of `R` is either inside some `K ∈ Ks` or incident to `S_red`, then any
`c : (starForestL a).Copy R` satisfies
`2 * a.length + countGe a 2 ≤ (∑ K ∈ Ks.toFinset, K.card) + 3 * S_red.card`. -/
theorem red_cover_a_x_deg2_bound {N : ℕ} {R : SimpleGraph (Fin N)}
    {Ks : Finset (Finset (Fin N))} (hdisj : (Ks : Set (Finset (Fin N))).PairwiseDisjoint id)
    {S_red : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ Ks, x ∈ K ∧ y ∈ K) ∨ x ∈ S_red ∨ y ∈ S_red)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    2 * a.length + countGe a 2 ≤ (∑ K ∈ Ks, K.card) + 3 * S_red.card := by
  let V_K : Finset (Fin N) := Ks.biUnion id
  have hVK_card : V_K.card = ∑ K ∈ Ks, K.card := Finset.card_biUnion hdisj
  let starV (i : Fin a.length) : Finset (Fin N) :=
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)
  have hstar_disj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint starV := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hstar_card : ∀ i : Fin a.length, (starV i).card = a[i] + 1 := fun i => by
    dsimp only [starV]
    have hinj : Set.InjOn (fun j : Fin (a[i] + 1) => c ⟨i, j⟩) (Finset.univ : Finset (Fin (a[i] + 1))) :=
      fun j₁ _ j₂ _ heq => eq_of_heq (Sigma.mk.inj (c.injective heq)).2
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  let I_hit : Finset (Fin a.length) := Finset.univ.filter (fun i => ¬ Disjoint (starV i) S_red)
  let I_in : Finset (Fin a.length) := Finset.univ.filter (fun i => Disjoint (starV i) S_red)
  have hIhit_le : I_hit.card ≤ S_red.card := by
    have h1 : ∀ i ∈ I_hit, 1 ≤ (starV i ∩ S_red).card := fun i hi =>
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hi).2)
    have h2 : I_hit.card ≤ ∑ i ∈ I_hit, (starV i ∩ S_red).card := by
      have := Finset.sum_le_sum h1; rwa [Finset.sum_const, smul_eq_mul, mul_one] at this
    have h3 : ∑ i ∈ I_hit, (starV i ∩ S_red).card = (I_hit.biUnion (fun i => starV i ∩ S_red)).card := by
      refine (Finset.card_biUnion (fun i₁ _ i₂ _ hne => ?_)).symm
      dsimp only [Function.onFun]
      exact (hstar_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne).mono Finset.inter_subset_left Finset.inter_subset_left
    exact le_trans h2 (h3 ▸ Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)))
  have hIin_sub : ∀ i ∈ I_in, starV i ⊆ V_K := fun i hi v hv => by
    have hdisj_i : Disjoint (starV i) S_red := (Finset.mem_filter.mp hi).2
    have hpos : 1 ≤ a[i] := isValidSeq_pos ha i
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    by_cases hj : j = 0
    · subst hj
      let l₀ : Fin a[i] := ⟨0, by omega⟩
      have hadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l₀.succ⟩) :=
        c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l₀.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l₀).symm])
      rcases hR_cov _ _ hadj with ⟨K, hK, h0K, _⟩ | h0S | hlS
      · exact Finset.mem_biUnion.mpr ⟨K, hK, h0K⟩
      · exact absurd h0S (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
      · exact absurd hlS (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨l₀.succ, Finset.mem_univ _, rfl⟩))
    · have hadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, j⟩) :=
        c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, j⟩ by simp [starForestL, starForest, Ne.symm hj])
      rcases hR_cov _ _ hadj with ⟨K, hK, _, hjK⟩ | h0S | hjS
      · exact Finset.mem_biUnion.mpr ⟨K, hK, hjK⟩
      · exact absurd h0S (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
      · exact absurd hjS (Finset.disjoint_left.mp hdisj_i (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hsum_in : ∑ i ∈ I_in, (2 + if 2 ≤ a[i] then 1 else 0) ≤ V_K.card := by
    calc ∑ i ∈ I_in, (2 + if 2 ≤ a[i] then 1 else 0)
        ≤ ∑ i ∈ I_in, (starV i).card := Finset.sum_le_sum (fun i _ => by
          rw [hstar_card i]; have := isValidSeq_pos ha i; split_ifs <;> omega)
      _ = (I_in.biUnion starV).card := (Finset.card_biUnion (fun i₁ _ i₂ _ hne =>
          hstar_disj (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne)).symm
      _ ≤ V_K.card := Finset.card_le_card (Finset.biUnion_subset.mpr hIin_sub)
  have hsum_hit : ∑ i ∈ I_hit, (2 + if 2 ≤ a[i] then 1 else 0) ≤ 3 * S_red.card := by
    calc ∑ i ∈ I_hit, (2 + if 2 ≤ a[i] then 1 else 0)
        ≤ ∑ _i ∈ I_hit, 3 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      _ = 3 * I_hit.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * S_red.card := Nat.mul_le_mul_left 3 hIhit_le
  have htot : ∑ i : Fin a.length, (2 + if 2 ≤ a[i] then 1 else 0) = 2 * a.length + countGe a 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm, countGe_eq_card_fin, Finset.card_filter]
  have hpart : (∑ i ∈ I_in, (2 + if 2 ≤ a[i] then 1 else 0)) +
      (∑ i ∈ I_hit, (2 + if 2 ≤ a[i] then 1 else 0)) =
      ∑ i : Fin a.length, (2 + if 2 ≤ a[i] then 1 else 0) := by
    have hdisj_ih : Disjoint I_in I_hit :=
      Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    rw [← Finset.sum_union hdisj_ih]
    congr 1; ext i; simp only [I_in, I_hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  omega

/-- **Unconditional `W_D` Bound from `K_max` (`hEr_WD_ub_Kmax`)**:
Applying `hEr_WD_ub` to `K_max = argmax_{K ∈ Ks} (K.card / 2)` yields
`w_1st` (`= K_max.card / 2`) and `w_2nd` (`≤ w_1st`, weight of some `K'' ∈ Ks.erase K_max`)
with `layerW F D ≤ (w_tot - w_1st) + w_2nd - 1` and `∀ K ∈ Ks, K.card / 2 ≤ w_1st`. -/
theorem hEr_WD_ub_Kmax {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    ∃ K_max ∈ Ks, (∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2) ∧
      ∃ K₂ ∈ Ks.erase K_max,
        b_top.length ≤ layerW (shiftFam n m d S 0) D ∧
        layerW (shiftFam n m d S 0) D ≤
          ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1 := by
  have hne : Ks ≠ [] := by intro h; rw [h] at hK2; simp at hK2
  obtain ⟨K_max, hKm, hKmax⟩ := exists_max_mem Ks hne (fun K => K.card / 2)
  obtain ⟨ht_le, ⟨K₂, hK₂, hWD_le⟩, _⟩ := hEr_WD_ub hD hn hm hS hmem haD hb2 hnd hK2 hcomp hWtop_2e hEr hKm
  exact ⟨K_max, hKm, hKmax, K₂, hK₂, ht_le, hWD_le⟩

end Erdos561
