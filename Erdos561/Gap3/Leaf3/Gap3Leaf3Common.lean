module

public import Erdos561.Gap3.Core.Gap3CaseIHelpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Symmetry of `Arrows G (starForestL a) (starForestL b)`. -/
lemma arrows_symm_ab {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    Arrows G (starForestL b) (starForestL a) := by
  intro R hRG
  have hcompl : G \ R ≤ G := fun _ _ h => h.1
  rcases hArr (G \ R) hcompl with h1 | h2
  · right; exact h1
  · left
    have heq : G \ (G \ R) = R := by
      ext x y; simp only [SimpleGraph.sdiff_adj]
      exact ⟨fun ⟨_, hnot⟩ => by by_contra hR; exact hnot ⟨‹_›, hR⟩,
        fun hR => ⟨hRG hR, fun h => h.2 hR⟩⟩
    rwa [heq] at h2

/-- Greedy prefix subset-sum step: if `L : List (Finset (Fin N))` is nodup and every `C ∈ L` has
`C.card / 2 ≤ M`, and `target < (L.map (fun C => C.card / 2)).sum`, then there exists a subset
`S ⊆ L.toFinset` with `target < ∑ C ∈ S, C.card / 2` and `∑ C ∈ S, C.card / 2 ≤ target + M`. -/
lemma exists_sublist_sum_in_gap {N : ℕ} :
    ∀ (L : List (Finset (Fin N))), L.Nodup →
    ∀ {M target : ℕ}, (∀ C ∈ L, C.card / 2 ≤ M) →
    target < (L.map (fun C => C.card / 2)).sum →
    ∃ S ⊆ L.toFinset, target < ∑ C ∈ S, C.card / 2 ∧ ∑ C ∈ S, C.card / 2 ≤ target + M := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hlt; simp at hlt
  | cons K rest ih =>
    intro hnd M target hM hlt
    rw [List.nodup_cons] at hnd
    have hK_le : K.card / 2 ≤ M := hM K (List.mem_cons_self ..)
    have hrest_le : ∀ C ∈ rest, C.card / 2 ≤ M := fun C hC => hM C (List.mem_cons_of_mem _ hC)
    by_cases hgt : target < K.card / 2
    · refine ⟨{K}, Finset.singleton_subset_iff.mpr (by simp), ?_, ?_⟩
      · simpa using hgt
      · simp; omega
    · push Not at hgt
      simp only [List.map_cons, List.sum_cons] at hlt
      have hlt' : target - K.card / 2 < (rest.map (fun C => C.card / 2)).sum := by omega
      obtain ⟨S, hS_sub, hS_gt, hS_le⟩ := ih hnd.2 hrest_le hlt'
      have hK_notS : K ∉ S := fun h => hnd.1 (List.mem_toFinset.mp (hS_sub h))
      refine ⟨insert K S, ?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hCS
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hS_sub hCS)))
      · rw [Finset.sum_insert hK_notS]; omega
      · rw [Finset.sum_insert hK_notS]; omega

/-- **Generalized Max-Gap Drop Lemma (`subset_max_gap_drop`)**:
For any nodup `Ks_sub` whose elements all have weight `C.card / 2 ≤ w_rem`, letting
`Δ_sub := (Ks_sub.map (fun C => C.card / 2)).sum + X.card`, for ANY `u_a, u_b ≥ 1` with
`Δ_sub + w_rem + 2 ≤ u_a + u_b`, there exists `y ∈ achievableSet Ks_sub X` with
`y < u_a` and `Δ_sub - y < u_b`! -/
theorem subset_max_gap_drop {N : ℕ} {Ks_sub : List (Finset (Fin N))} (hnd : Ks_sub.Nodup)
    {X : Finset (Fin N)} {w_rem u_a u_b : ℕ}
    (hw_max : ∀ C ∈ Ks_sub, C.card / 2 ≤ w_rem)
    (hua : 1 ≤ u_a) (hub : 1 ≤ u_b)
    (hgap : ((Ks_sub.map (fun C => C.card / 2)).sum + X.card) + w_rem + 2 ≤ u_a + u_b) :
    ∃ y ∈ achievableSet Ks_sub X,
      y < u_a ∧ ((Ks_sub.map (fun C => C.card / 2)).sum + X.card) - y < u_b := by
  set w_sub := (Ks_sub.map (fun C => C.card / 2)).sum
  set Δ_sub := w_sub + X.card
  by_cases h0 : Δ_sub < u_b
  · refine ⟨0, mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩,
      by omega, by omega⟩
  · by_cases htop : Δ_sub < u_a
    · refine ⟨Δ_sub, mem_achievableSet_iff.mpr ⟨Ks_sub.toFinset, Finset.Subset.rfl, X.card, le_rfl,
        by rw [List.sum_toFinset _ hnd]⟩, htop, by omega⟩
    · push Not at h0 htop
      set L := Δ_sub - u_b
      by_cases hL_lt : L < w_sub
      · obtain ⟨S, hS_sub, hS_gt, hS_le⟩ := exists_sublist_sum_in_gap Ks_sub hnd hw_max hL_lt
        refine ⟨∑ C ∈ S, C.card / 2,
          mem_achievableSet_iff.mpr ⟨S, hS_sub, 0, Nat.zero_le _, by simp⟩, ?_, ?_⟩
        · omega
        · omega
      · push Not at hL_lt
        set r₁ := L + 1 - w_sub
        have hr₁_le : r₁ ≤ X.card := by omega
        refine ⟨w_sub + r₁,
          mem_achievableSet_iff.mpr ⟨Ks_sub.toFinset, Finset.Subset.rfl, r₁, hr₁_le,
            by rw [List.sum_toFinset _ hnd]⟩, ?_, ?_⟩
        · omega
        · omega

/-- Helper: every nonempty list `L` has an element achieving the maximum of `f : α → ℕ`. -/
lemma exists_max_mem {α : Type*} :
    ∀ (L : List α), L ≠ [] → ∀ (f : α → ℕ), ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ f
    cases rest with
    | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact le_rfl⟩
    | cons b rest' =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (List.cons_ne_nil b rest') f
      by_cases hle : f m ≤ f a
      · exact ⟨a, List.mem_cons_self .., fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact le_trans (hm_max y hy') hle⟩
      · push Not at hle
        exact ⟨m, List.mem_cons_of_mem _ hm_mem, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_of_lt hle
          · exact hm_max y hy'⟩

/-- **Top-`p` Weight Erasure (`exists_top_p_erase`)**:
For any nodup pairwise-disjoint `Ks` and `p < Ks.length`, recursively erasing a maximum-weight
element `p` times yields `(Ks_sub, Ks_drop)` with:
- `Ks_sub.Nodup`, `Ks_sub.Pairwise Disjoint`, `Ks_sub.length = Ks.length - p`, `Ks_drop.length = p`,
- `∀ K ∈ Ks_sub, K ∈ Ks` and `∀ K ∈ Ks_drop, K ∈ Ks`,
- `∀ K ∈ Ks_drop, ∀ C ∈ Ks_sub, C.card / 2 ≤ K.card / 2`,
- exact additive split of `f`-sums for EVERY `f : Finset (Fin N) → ℕ`! -/
theorem exists_top_p_erase {N : ℕ} :
    ∀ (p : ℕ) (Ks : List (Finset (Fin N))), Ks.Nodup → Ks.Pairwise Disjoint → p < Ks.length →
    ∃ (Ks_sub Ks_drop : List (Finset (Fin N))),
      Ks_sub.Nodup ∧ Ks_sub.Pairwise Disjoint ∧
      Ks_sub.length = Ks.length - p ∧ Ks_drop.length = p ∧
      (∀ K ∈ Ks_sub, K ∈ Ks) ∧ (∀ K ∈ Ks_drop, K ∈ Ks) ∧
      (∀ K ∈ Ks_drop, ∀ C ∈ Ks_sub, C.card / 2 ≤ K.card / 2) ∧
      (∀ (f : Finset (Fin N) → ℕ), (Ks.map f).sum = (Ks_sub.map f).sum + (Ks_drop.map f).sum) ∧
      (∀ K ∈ Ks, K ∈ Ks_sub ∨ K ∈ Ks_drop) := by
  intro p
  induction p with
  | zero =>
    intro Ks hnd hdisj _
    exact ⟨Ks, [], hnd, hdisj, by simp, rfl, fun _ h => h, by simp, by simp, fun _ => by simp,
      fun _ h => Or.inl h⟩
  | succ p ih =>
    intro Ks hnd hdisj hplt
    have hne : Ks ≠ [] := by intro h; subst h; simp at hplt
    obtain ⟨K_max, hK_mem, hK_max⟩ := exists_max_mem Ks hne (fun K => K.card / 2)
    set Ks1 := Ks.erase K_max
    have hnd1 : Ks1.Nodup := hnd.erase K_max
    have hdisj1 : Ks1.Pairwise Disjoint := hdisj.sublist List.erase_sublist
    have hlen1 : Ks1.length = Ks.length - 1 := List.length_erase_of_mem hK_mem
    have hp1 : p < Ks1.length := by omega
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub1, hdrop1, hge1, hsum1, hcov1⟩ :=
      ih Ks1 hnd1 hdisj1 hp1
    refine ⟨Ks_sub, K_max :: Ks_drop, hnd_s, hdisj_s, by omega, by simp [hlen_d],
      fun K hK => List.mem_of_mem_erase (hsub1 K hK),
      fun K hK => by
        rcases List.mem_cons.mp hK with rfl | hK'
        · exact hK_mem
        · exact List.mem_of_mem_erase (hdrop1 K hK'),
      fun K hK C hC => by
        rcases List.mem_cons.mp hK with rfl | hK'
        · exact hK_max C (List.mem_of_mem_erase (hsub1 C hC))
        · exact hge1 K hK' C hC,
      fun f => by
        have hperm := List.perm_cons_erase hK_mem
        have h1 : (Ks.map f).sum = f K_max + (Ks1.map f).sum := by
          have := (hperm.map f).sum_eq
          simp only [List.map_cons, List.sum_cons] at this
          exact this
        have h2 := hsum1 f
        simp only [List.map_cons, List.sum_cons]; omega,
      fun K hK => by
        by_cases hEq : K = K_max
        · exact Or.inr (hEq ▸ List.mem_cons_self ..)
        · have hK1 : K ∈ Ks1 := (hnd.mem_erase_iff).mpr ⟨hEq, hK⟩
          rcases hcov1 K hK1 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)⟩

/-- Telescoping sum bound: for any antitone `f : ℕ → ℕ` (meaning `a ≤ b → f b ≤ f a`) and any
subset `B ⊆ Finset.Icc 3 D` with `B.Nonempty`, letting `h_min := B.min' hBne`,
`∑ h ∈ B, (f (h - 1) - f h) ≤ f (h_min - 1) - f D`. -/
lemma telescoping_antitone_sub_le {f : ℕ → ℕ} (hanti : ∀ {a b}, a ≤ b → f b ≤ f a)
    {D : ℕ} {B : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hBne : B.Nonempty) :
    ∑ h ∈ B, (f (h - 1) - f h) ≤ f (B.min' hBne - 1) - f D := by
  set h0 := B.min' hBne
  have hh0_mem : h0 ∈ B := Finset.min'_mem B hBne
  have hh0_I : h0 ∈ Finset.Icc 3 D := hB_sub hh0_mem
  have hB_sub2 : B ⊆ Finset.Icc h0 D := fun h hh =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le B h hh, (Finset.mem_Icc.mp (hB_sub hh)).2⟩
  have hle_full : ∑ h ∈ B, (f (h - 1) - f h) ≤ ∑ h ∈ Finset.Icc h0 D, (f (h - 1) - f h) :=
    Finset.sum_le_sum_of_subset hB_sub2
  have htel : ∀ k, 1 ≤ h0 → ∑ h ∈ Finset.Icc h0 (h0 + k), (f (h - 1) - f h) = f (h0 - 1) - f (h0 + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hh0_1
      have hsplit : Finset.Icc h0 (h0 + (k + 1)) = insert (h0 + (k + 1)) (Finset.Icc h0 (h0 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih hh0_1]
      have h1 : f (h0 + (k + 1)) ≤ f (h0 + k) := hanti (by omega)
      have h2 : f (h0 + k) ≤ f (h0 - 1) := hanti (by omega)
      have hsub : h0 + (k + 1) - 1 = h0 + k := by omega
      rw [hsub]; omega
  have hD_eq : h0 + (D - h0) = D := by have := (Finset.mem_Icc.mp hh0_I).2; omega
  have htelD := htel (D - h0) (by have := (Finset.mem_Icc.mp hh0_I).1; omega)
  rw [hD_eq] at htelD
  omega

/-- Generic `∑ h ∈ Icc 1 D, layerW F h ≤ targetLFam F` for any valid family `F`. -/
lemma sum_layerW_Icc_le_targetLFam_l3 {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (D : ℕ) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ targetLFam F := by
  rw [targetLFam_eq_sum_layerW hF]
  have hsub1 : (Finset.Icc 1 D).filter (fun h => h ≤ ellFam F 2) ⊆ Finset.Icc 1 (ellFam F 2) :=
    fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
  calc ∑ h ∈ Finset.Icc 1 D, layerW F h
      = ∑ h ∈ (Finset.Icc 1 D).filter (fun h => h ≤ ellFam F 2), layerW F h := by
        rw [Finset.sum_subset (Finset.filter_subset ..)]
        intro h hh hnot
        have hgt : ellFam F 2 < h := by
          by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hh, hle⟩)
        unfold layerW; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjI, hj_ell⟩
        have hanti := ellFam_antitone hF le_rfl (Finset.mem_Icc.mp hjI).1
        omega
    _ ≤ ∑ h ∈ Finset.Icc 1 (ellFam F 2), layerW F h := Finset.sum_le_sum_of_subset hsub1

/-- For any list `L` of `Finset (Fin N)`, `2 * ∑ K ∈ L, (D - bdryDef G D K) / 2 ≤ D * L.length`. -/
lemma two_mul_econst_le_D_mul_len {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ)
    (L : List (Finset (Fin N))) :
    2 * (L.map (fun K => (D - bdryDef G D K) / 2)).sum ≤ D * L.length := by
  induction L with
  | nil => simp
  | cons K rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    have h1 : 2 * ((D - bdryDef G D K) / 2) ≤ D := by omega
    linarith

/-- **Layer-`h` Achiever Extraction (`layerW_achieved_pair_k0`)**:
For any `shiftFam n m d S 0` and `h ≥ 1` with `1 ≤ layerW F h`, there exist `x ∈ S` and
`u, v ≥ 1` with `u + v = h + 1`, `1 ≤ countGe (n.drop x) u`, `1 ≤ countGe (m.drop (d - x)) v`,
and `layerW F h = countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1` (with `(n.drop x, m.drop (d - x)) ∈ F`). -/
theorem layerW_achieved_pair_k0 {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hpos : 1 ≤ layerW (shiftFam n m d S 0) h) :
    ∃ x ∈ S, ∃ u v : ℕ,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW (shiftFam n m d S 0) h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 := by
  set F := shiftFam n m d S 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hne_W : ((Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k)).Nonempty :=
    Finset.card_pos.mp (by unfold layerW at hpos; omega)
  obtain ⟨k_max, hk_mem, hk_ge⟩ := Finset.exists_max_image _ id hne_W
  have hk_lb : layerW F h + 1 ≤ k_max := by
    have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) ⊆ Finset.Icc 2 k_max :=
      fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, hk_ge j hj⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    change layerW F h ≤ k_max + 1 - 2 at hc; omega
  have hk_ell : h ≤ ellFam F k_max := (Finset.mem_filter.mp hk_mem).2
  have hF_ne : F.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ellFam F k_max = 0 := by simp [ellFam, hne]
    omega
  obtain ⟨p, hpF, hp_ell⟩ := Finset.exists_mem_eq_sup F hF_ne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 k_max)
  have hp_ell' : h ≤ ellPair p.1 p.2 k_max := by
    change ellFam F k_max = ellPair p.1 p.2 k_max at hp_ell; omega
  let S_k := (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
    (fun q => q.1.val + 1 + (q.2.val + 1) = k_max)
  have hSk_ne : S_k.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ellPair p.1 p.2 k_max = 0 := by unfold ellPair ell; change S_k.sup _ = 0; rw [hne]; simp
    omega
  obtain ⟨⟨i, j⟩, hij, hij_eq⟩ := Finset.exists_mem_eq_sup S_k hSk_ne (fun q => p.1[q.1] + p.2[q.2] - 1)
  have hk_eq : i.val + 1 + (j.val + 1) = k_max := (Finset.mem_filter.mp hij).2
  have hval : h ≤ p.1[i] + p.2[j] - 1 := by
    change ellPair p.1 p.2 k_max = p.1[i] + p.2[j] - 1 at hij_eq; omega
  have hp1_v := (hF_val p hpF).1
  have hp2_v := (hF_val p hpF).2
  have hp1_pos := isValidSeq_pos hp1_v i
  have hp2_pos := isValidSeq_pos hp2_v j
  rcases mem_shiftFam_iff.mp hpF with ⟨_, x, hxS, c0, hc0, hp1_eq, hp2_eq⟩
  have hc0z : c0 = 0 := by omega
  subst hc0z
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hp1_eq
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hp2_eq
  have hp_mem : (n.drop x, m.drop (d - x)) ∈ F := by
    have : p = (n.drop x, m.drop (d - x)) := Prod.ext hp1_eq hp2_eq
    rwa [← this]
  -- Choose `u ≤ p.1[i]`, `v ≤ p.2[j]` with `1 ≤ u`, `1 ≤ v`, and `u + v = h + 1`:
  let u := min p.1[i] h
  let v := h + 1 - u
  have hu1 : 1 ≤ u := by dsimp only [u]; omega
  have hv1 : 1 ≤ v := by dsimp only [u, v]; omega
  have huv : u + v = h + 1 := by dsimp only [u, v]; omega
  have hu_le : u ≤ p.1[i] := Nat.min_le_left ..
  have hv_le : v ≤ p.2[j] := by dsimp only [u, v]; omega
  have hi_lt_cu : i.val < countGe p.1 u := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt u).mp hu_le
  have hj_lt_cv : j.val < countGe p.2 v := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt v).mp hv_le
  refine ⟨x, hxS, u, v, hp_mem, hu1, hv1, huv, ?_, ?_, ?_⟩
  · rw [← hp1_eq]; omega
  · rw [← hp2_eq]; omega
  · rw [← hp1_eq, ← hp2_eq]; omega

/-- **Max-Gap Layer Drop (`max_gap_layerW_drop`, completely `C_hit`-free)**:
For ANY nodup `Ks_sub` whose elements all have weight `≤ w_rem` and `Δ_sub = w(Ks_sub) + r`,
EVERY layer `h ∈ Icc 1 D` with `Δ_sub + w_rem < layerW F h` satisfies
`layerW F h ≤ Δ_sub + layerW F_sub h` (with ZERO `C_hit = ∅` assumption)! -/
theorem max_gap_layerW_drop {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_sub : List (Finset (Fin N))} (hnd_s : Ks_sub.Nodup)
    (hcomp_s : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)} {w_rem : ℕ} (hw_max : ∀ C ∈ Ks_sub, C.card / 2 ≤ w_rem)
    {h : ℕ} (hh : 1 ≤ h)
    (hgt : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) + w_rem <
      layerW (shiftFam n m d S 0) h) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h := by
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ_sub := w_sub + X.card
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_s K hK); omega)
  obtain ⟨x, _, u, v, hmem, hu1, hv1, huv, hcu, hcv, hWh_le⟩ :=
    layerW_achieved_pair_k0 (d := d) (S := S) hn hm hh (by omega)
  obtain ⟨y, hyA, hya, hyb⟩ :=
    subset_max_gap_drop (X := X) hnd_s hw_max hcu hcv (by rw [hw_eq]; omega)
  have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_s
    (fun K hK => (hcomp_s K hK).hodd) hyA (h := h) (u := u) (v := v) hh (by omega) hya
    (by change w_sub + X.card - y < countGe (m.drop (d - x)) v; rw [← hw_eq]; exact hyb)
  exact le_trans hWh_le hd

theorem max_gap_layerW_drop_noChit {N D : ℕ} (_hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (_hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (_haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ _hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ _hmem).2) = 2)
    (_hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {Ks_sub : List (Finset (Fin N))} (hnd_s : Ks_sub.Nodup)
    (hcomp_s : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)} {w_rem : ℕ} (hw_max : ∀ C ∈ Ks_sub, C.card / 2 ≤ w_rem)
    {h : ℕ} (hh : h ∈ Finset.Icc 1 D)
    (hgt : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) + w_rem <
      layerW (shiftFam n m d S 0) h) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h :=
  max_gap_layerW_drop hn hm hS hnd_s hcomp_s hw_max (Finset.mem_Icc.mp hh).1 hgt

end Erdos561
