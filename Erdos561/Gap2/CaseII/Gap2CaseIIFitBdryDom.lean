module

public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 0. Public Star-Copy Counting Helpers -/

lemma card_stars_hitting_set_le_fb {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (J : Finset (Fin l.length)) (S : Finset (Fin N))
    (hhit : ∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ S) : J.card ≤ S.card := by
  let f : Fin l.length → Fin N := fun i =>
    if hi : i ∈ J then c ⟨i, (hhit i hi).choose⟩ else ⟨0, hN⟩
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
  · have hi' : i ∈ J := Finset.mem_coe.mp hi
    simp only [f, dif_pos hi']; exact (hhit i hi').choose_spec
  · have hi₁' : i₁ ∈ J := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ J := Finset.mem_coe.mp hi₂
    simp only [f, dif_pos hi₁', dif_pos hi₂'] at heq
    exact (Sigma.mk.inj (c.injective heq)).1

lemma card_stars_using_Ks_le_fb {N : ℕ} {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (Ks_sub : Finset (Finset (Fin N))) :
    (Finset.univ.filter (fun i : Fin l.length =>
      ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, K.card / 2 := by
  set J := Finset.univ.filter (fun i : Fin l.length =>
    ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have hsub : J ⊆ Ks_sub.biUnion (fun K => Finset.univ.filter (fun i : Fin l.length =>
      ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)) := by
    intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, j, h0, hj⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h0, hj⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
  set J_K := Finset.univ.filter (fun i : Fin l.length => ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have h2 : 2 * J_K.card ≤ K.card := by
    let g : Fin l.length → Finset (Fin N) := fun i =>
      if hi : i ∈ J_K then {c ⟨i, 0⟩, c ⟨i, (Finset.mem_filter.mp hi).2.choose.succ⟩} else ∅
    have hdisj : (J_K : Set (Fin l.length)).PairwiseDisjoint g := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi₁' : i₁ ∈ J_K := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ J_K := Finset.mem_coe.mp hi₂
      change Disjoint (g i₁) (g i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, dif_pos hi₁', dif_pos hi₂', Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hne (Sigma.mk.inj (c.injective h)).1
    have hcard_g : ∀ i ∈ J_K, (g i).card = 2 := fun i hi => by
      simp only [g, dif_pos hi]; rw [Finset.card_pair]; intro heq
      exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2).symm
    have hbiU : J_K.biUnion g ⊆ K := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [g, dif_pos hi, Finset.mem_insert, Finset.mem_singleton] at hxi
      have hsp := (Finset.mem_filter.mp hi).2.choose_spec
      rcases hxi with rfl | rfl; exact hsp.1; exact hsp.2
    have hle := Finset.card_le_card hbiU
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_g, Finset.sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  omega

/-! ### 1. `Fin 10` Averaging Full Dominating Set (`exists_dom_set_deg5`) -/

private lemma card_fun_restrict_pred {α : Type*} [DecidableEq α] (K S : Finset α) (hSK : S ⊆ K)
    (P : Fin 10 → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ S → P (f u))).card =
      ((Finset.univ : Finset (Fin 10)).filter P).card ^ S.card * 10 ^ (K.card - S.card) := by
  let A : K → Finset (Fin 10) := fun u =>
    if u.val ∈ S then Finset.univ.filter P else Finset.univ
  have heq : (Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ S → P (f u)) =
      Fintype.piFinset A := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h u; split_ifs with hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩
      · exact Finset.mem_univ _
    · intro h u hu
      have h1 := h u; rw [if_pos hu] at h1; exact (Finset.mem_filter.mp h1).2
  rw [heq, Fintype.card_piFinset]
  let S' : Finset K := Finset.univ.filter (fun u : K => u.val ∈ S)
  have hS'_card : S'.card = S.card := by
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hSK hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hcompl_card : (Finset.univ \ S').card = K.card - S.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S')
    rw [Finset.card_univ, Fintype.card_coe, hS'_card] at h1; omega
  rw [← Finset.prod_sdiff (Finset.subset_univ S')]
  have hprod1 : ∏ u ∈ S', (A u).card = ((Finset.univ : Finset (Fin 10)).filter P).card ^ S.card := by
    calc ∏ u ∈ S', (A u).card
        = ∏ _u ∈ S', ((Finset.univ : Finset (Fin 10)).filter P).card :=
          Finset.prod_congr rfl (fun u hu => by dsimp only [A]; rw [if_pos (Finset.mem_filter.mp hu).2])
      _ = ((Finset.univ : Finset (Fin 10)).filter P).card ^ S.card := by rw [Finset.prod_const, hS'_card]
  have hprod2 : ∏ u ∈ Finset.univ \ S', (A u).card = 10 ^ (K.card - S.card) := by
    calc ∏ u ∈ Finset.univ \ S', (A u).card
        = ∏ _u ∈ Finset.univ \ S', (10 : ℕ) :=
          Finset.prod_congr rfl (fun u hu => by
            dsimp only [A]
            rw [if_neg (fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
            simp)
      _ = 10 ^ (K.card - S.card) := by rw [Finset.prod_const, hcompl_card]
  rw [hprod1, hprod2, mul_comm]

theorem exists_dom_set_deg5 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (b : ℕ)
    (hdeg4 : ∀ v ∈ K, 4 ≤ degIn G K v)
    (hdef : ∑ v ∈ K, (5 - min 5 (degIn G K v)) ≤ b) :
    ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, G.Adj v x) ∧
      1000000 * U.card ≤ 417649 * K.card + 50421 * b := by
  let U₁ : (K → Fin 10) → Finset (Fin N) := fun f =>
    K.filter (fun v => ∃ hv : v ∈ K, (f ⟨v, hv⟩).val < 3)
  let U₂ : (K → Fin 10) → Finset (Fin N) := fun f =>
    K.filter (fun v => ∃ hv : v ∈ K, 3 ≤ (f ⟨v, hv⟩).val ∧
      ∀ u, ∀ hu : u ∈ K, G.Adj v u → 3 ≤ (f ⟨u, hu⟩).val)
  let U : (K → Fin 10) → Finset (Fin N) := fun f => U₁ f ∪ U₂ f
  have hdom : ∀ f, U f ⊆ K ∧ ∀ x ∈ K, x ∈ U f ∨ ∃ v ∈ U f, G.Adj v x := fun f => by
    refine ⟨Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..), fun x hx => ?_⟩
    by_cases hx3 : (f ⟨x, hx⟩).val < 3
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hx, hx3⟩))
    · by_cases hnb : ∃ v, ∃ hv : v ∈ K, G.Adj x v ∧ (f ⟨v, hv⟩).val < 3
      · rcases hnb with ⟨v, hv, hadj, hv3⟩
        exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hv3⟩), hadj.symm⟩
      · push Not at hnb
        exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx, by omega,
          fun u hu hadj => hnb u hu hadj⟩))
  have hsum_U1 : ∀ v ∈ K,
      ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card = 3 * 10 ^ (K.card - 1) := by
    intro v hv
    have heq : (Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f) =
        (Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ ({v} : Finset (Fin N)) → (f u).val < 3) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₁, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h3⟩ u hu => by have : u = ⟨v, hv⟩ := Subtype.ext hu; rw [this]; exact h3,
        fun h => ⟨hv, hv, h ⟨v, hv⟩ rfl⟩⟩
    rw [heq, card_fun_restrict_pred K {v} (Finset.singleton_subset_iff.mpr hv) (fun x : Fin 10 => x.val < 3)]
    have hc3 : ((Finset.univ : Finset (Fin 10)).filter (fun x : Fin 10 => x.val < 3)).card = 3 := by decide
    rw [hc3, Finset.card_singleton, pow_one]
  have hsum_U2 : ∀ v ∈ K,
      ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card =
        7 ^ (degIn G K v + 1) * 10 ^ (K.card - (degIn G K v + 1)) := by
    intro v hv
    let Nv : Finset (Fin N) := insert v (K.filter (fun u => G.Adj v u))
    have hNv_sub : Nv ⊆ K := Finset.insert_subset hv (Finset.filter_subset ..)
    have hv_not : v ∉ K.filter (fun u => G.Adj v u) := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
    have hNv_card : Nv.card = degIn G K v + 1 := by
      rw [Finset.card_insert_of_notMem hv_not]; rfl
    have heq : (Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f) =
        (Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ Nv → 3 ≤ (f u).val) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₂, Nv, Finset.mem_insert]
      constructor
      · rintro ⟨_, _, hv3, hnb⟩ u (hu | hu)
        · have : u = ⟨v, hv⟩ := Subtype.ext hu; rw [this]; exact hv3
        · exact hnb u.val u.prop hu.2
      · intro h
        exact ⟨hv, hv, h ⟨v, hv⟩ (Or.inl rfl), fun u hu hadj => h ⟨u, hu⟩ (Or.inr ⟨hu, hadj⟩)⟩
    rw [heq, card_fun_restrict_pred K Nv hNv_sub (fun x : Fin 10 => 3 ≤ x.val)]
    have hc7 : ((Finset.univ : Finset (Fin 10)).filter (fun x : Fin 10 => 3 ≤ x.val)).card = 7 := by decide
    rw [hc7, hNv_card]
  have hterm : ∀ v ∈ K,
      1000000 * (((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card +
        ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card) ≤
        (417649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := by
    intro v hv
    rw [hsum_U1 v hv, hsum_U2 v hv]
    have hK_ge1 : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hd4 : 4 ≤ degIn G K v := hdeg4 v hv
    have hK_ge_d : degIn G K v + 1 ≤ K.card := by
      have hNv_sub : insert v (K.filter (fun u => G.Adj v u)) ⊆ K :=
        Finset.insert_subset hv (Finset.filter_subset ..)
      have hv_not : v ∉ K.filter (fun u => G.Adj v u) := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
      have := Finset.card_le_card hNv_sub
      rw [Finset.card_insert_of_notMem hv_not] at this; exact this
    have hpow1 : 10 * 10 ^ (K.card - 1) = 10 ^ K.card := by
      rw [← pow_succ', Nat.sub_add_cancel hK_ge1]
    have h1 : 1000000 * (3 * 10 ^ (K.card - 1)) = 300000 * 10 ^ K.card := by
      calc 1000000 * (3 * 10 ^ (K.card - 1)) = 300000 * (10 * 10 ^ (K.card - 1)) := by ring
        _ = 300000 * 10 ^ K.card := by rw [hpow1]
    have h2 : 1000000 * (7 ^ (degIn G K v + 1) * 10 ^ (K.card - (degIn G K v + 1))) ≤
        (117649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := by
      by_cases hd5 : 5 ≤ degIn G K v
      · have hmin : min 5 (degIn G K v) = 5 := Nat.min_eq_left hd5
        rw [hmin, Nat.sub_self, mul_zero, add_zero]
        have hpow_d : 7 ^ (degIn G K v + 1) ≤ 7 ^ 6 * 10 ^ (degIn G K v + 1 - 6) := by
          have heq_p : degIn G K v + 1 = 6 + (degIn G K v + 1 - 6) := by omega
          conv_lhs => rw [heq_p, pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        have hmul10 : 10 ^ (degIn G K v + 1 - 6) * 10 ^ (K.card - (degIn G K v + 1)) = 10 ^ (K.card - 6) := by
          rw [← pow_add]; congr 1; omega
        have hpow6 : 10 ^ 6 * 10 ^ (K.card - 6) = 10 ^ K.card := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        calc 1000000 * (7 ^ (degIn G K v + 1) * 10 ^ (K.card - (degIn G K v + 1)))
            ≤ 1000000 * (7 ^ 6 * 10 ^ (degIn G K v + 1 - 6) * 10 ^ (K.card - (degIn G K v + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_d)
          _ = 117649 * (10 ^ 6 * (10 ^ (degIn G K v + 1 - 6) * 10 ^ (K.card - (degIn G K v + 1)))) := by ring
          _ = 117649 * (10 ^ 6 * 10 ^ (K.card - 6)) := by rw [hmul10]
          _ = 117649 * 10 ^ K.card := by rw [hpow6]
      · have hd_eq : degIn G K v = 4 := by omega
        rw [hd_eq]
        have hpow5 : 10 ^ 5 * 10 ^ (K.card - 5) = 10 ^ K.card := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        refine le_of_eq ?_
        calc 1000000 * (7 ^ (4 + 1) * 10 ^ (K.card - (4 + 1)))
            = 168070 * (10 ^ 5 * 10 ^ (K.card - 5)) := by ring
          _ = 168070 * 10 ^ K.card := by rw [hpow5]
          _ = (117649 + 50421 * (5 - min 5 4)) * 10 ^ K.card := by norm_num
    rw [mul_add, h1]
    have : (417649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card =
      300000 * 10 ^ K.card + (117649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := by ring
    omega
  have hsum_all : ∑ f : K → Fin 10, 1000000 * (U f).card ≤
      (417649 * K.card + 50421 * b) * 10 ^ K.card := by
    have hle1 : ∑ f : K → Fin 10, (U f).card ≤
        (∑ f : K → Fin 10, (U₁ f).card) + ∑ f : K → Fin 10, (U₂ f).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun f _ => Finset.card_union_le ..)
    have hswap1 : ∑ f : K → Fin 10, (U₁ f).card =
        ∑ v ∈ K, ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card := by
      have h1 : ∀ f : K → Fin 10, (U₁ f).card = ∑ v ∈ K, if v ∈ U₁ f then 1 else 0 := fun f => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset ..)]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole]; simp)
    have hswap2 : ∑ f : K → Fin 10, (U₂ f).card =
        ∑ v ∈ K, ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card := by
      have h1 : ∀ f : K → Fin 10, (U₂ f).card = ∑ v ∈ K, if v ∈ U₂ f then 1 else 0 := fun f => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset ..)]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole]; simp)
    calc ∑ f : K → Fin 10, 1000000 * (U f).card
        = 1000000 * ∑ f : K → Fin 10, (U f).card := (Finset.mul_sum ..).symm
      _ ≤ 1000000 * ((∑ f : K → Fin 10, (U₁ f).card) + ∑ f : K → Fin 10, (U₂ f).card) :=
          Nat.mul_le_mul_left _ hle1
      _ = 1000000 * ∑ v ∈ K, (((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card +
            ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card) := by
          rw [hswap1, hswap2, Finset.sum_add_distrib]
      _ = ∑ v ∈ K, 1000000 * (((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card +
            ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card) := Finset.mul_sum ..
      _ ≤ ∑ v ∈ K, (417649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := Finset.sum_le_sum hterm
      _ = (∑ v ∈ K, (417649 + 50421 * (5 - min 5 (degIn G K v)))) * 10 ^ K.card := (Finset.sum_mul ..).symm
      _ ≤ (417649 * K.card + 50421 * b) * 10 ^ K.card := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm K.card 417649, ← Finset.mul_sum]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hdef) _
  have hcard_univ : (Finset.univ : Finset (K → Fin 10)).card = 10 ^ K.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hne : (Finset.univ : Finset (K → Fin 10)).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_univ]; exact Nat.pow_pos (by omega))
  obtain ⟨f₀, _, hf₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (K → Fin 10))
    (fun f => 1000000 * (U f).card) hne
  have hmul_le : 10 ^ K.card * (1000000 * (U f₀).card) ≤ (417649 * K.card + 50421 * b) * 10 ^ K.card := by
    calc 10 ^ K.card * (1000000 * (U f₀).card)
        = ∑ _f : K → Fin 10, 1000000 * (U f₀).card := by rw [Finset.sum_const, smul_eq_mul, hcard_univ]
      _ ≤ ∑ f : K → Fin 10, 1000000 * (U f).card := Finset.sum_le_sum (fun f _ => hf₀_min f (Finset.mem_univ _))
      _ ≤ (417649 * K.card + 50421 * b) * 10 ^ K.card := hsum_all
  have hle_final : 1000000 * (U f₀).card ≤ 417649 * K.card + 50421 * b :=
    Nat.le_of_mul_le_mul_right (by rw [mul_comm] at hmul_le; exact hmul_le) (Nat.pow_pos (by omega))
  exact ⟨U f₀, (hdom f₀).1, (hdom f₀).2, hle_final⟩

/-! ### 2. 4-Threshold Partial Dominating Set (`exists_partial_dom_set_deg5`) -/

def pdomPhi5 (t₁ t₂ t₃ t₄ u : ℕ) : ℕ :=
  12 * u + 3 * min u t₄ + 5 * min u t₃ + 10 * min u t₂ + 30 * min u t₁

private lemma pdomPhi5_step {t₁ t₂ t₃ t₄ u c : ℕ}
    (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃) (ht34 : t₃ ≤ t₄) (hcu : c ≤ u)
    (hc1 : 1 ≤ c) (hc2 : t₁ < u → 2 ≤ c) (hc3 : t₂ < u → 3 ≤ c)
    (hc4 : t₃ < u → 4 ≤ c) (hc5 : t₄ < u → 5 ≤ c) :
    pdomPhi5 t₁ t₂ t₃ t₄ (u - c) + 60 ≤ pdomPhi5 t₁ t₂ t₃ t₄ u := by
  unfold pdomPhi5
  by_cases h5 : t₄ < u
  · have := hc5 h5; omega
  · by_cases h4 : t₃ < u
    · have := hc4 h4; omega
    · by_cases h3 : t₂ < u
      · have := hc3 h3; omega
      · by_cases h2 : t₁ < u
        · have := hc2 h2; omega
        · omega

private lemma exists_vertex_covering_many_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (K S : Finset (Fin N)) (hSK : S ⊆ K) (hSne : S.Nonempty) :
    ∃ v ∈ K, 1 ≤ (S.filter (fun x => x = v ∨ G.Adj v x)).card ∧
      ∑ x ∈ S, (1 + degIn G K x) ≤ K.card * (S.filter (fun x => x = v ∨ G.Adj v x)).card := by
  have hKne : K.Nonempty := hSne.mono hSK
  let f : Fin N → ℕ := fun v => (S.filter (fun x => x = v ∨ G.Adj v x)).card
  obtain ⟨v, hvK, hv_max⟩ := Finset.exists_max_image K f hKne
  obtain ⟨x₀, hx₀⟩ := hSne
  have hfx0 : 1 ≤ f x₀ := Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, Or.inl rfl⟩⟩
  refine ⟨v, hvK, le_trans hfx0 (hv_max x₀ (hSK hx₀)), ?_⟩
  have hdouble : ∑ u ∈ K, f u = ∑ x ∈ S, (1 + degIn G K x) := by
    have h1 : ∀ u ∈ K, f u = ∑ x ∈ S, if (x = u ∨ G.Adj u x) then 1 else 0 := fun u _ => by
      dsimp only [f]; rw [Finset.sum_boole]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : K.filter (fun u => x = u ∨ G.Adj u x) = insert x (K.filter (fun u => G.Adj x u)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨huK, rfl | hadj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨huK, hadj.symm⟩
      · rintro (rfl | ⟨huK, hadj⟩)
        · exact ⟨hSK hx, Or.inl rfl⟩
        · exact ⟨huK, Or.inr hadj.symm⟩
    rw [hfilt, Finset.card_insert_of_notMem (fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2)]
    change (degIn G K x) + 1 = 1 + degIn G K x; omega
  calc ∑ x ∈ S, (1 + degIn G K x) = ∑ u ∈ K, f u := hdouble.symm
    _ ≤ ∑ _u ∈ K, f v := Finset.sum_le_sum (fun u hu => hv_max u hu)
    _ = K.card * f v := by rw [Finset.sum_const, smul_eq_mul]

private lemma exists_partial_dom_step5 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (b : ℕ)
    (hsum_deg : ∀ S ⊆ K, 6 * S.card ≤ b + ∑ x ∈ S, (1 + degIn G K x))
    (Y : ℕ) (hY1 : 1 ≤ Y) (S : Finset (Fin N)) (hSK : S ⊆ K) :
    ∀ k : ℕ, S.card ≤ k →
      ∃ U : Finset (Fin N), U ⊆ K ∧
        (S.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y ∧
        (S.card < Y ∧ U = ∅ ∨
          60 * U.card + pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) Y ≤
            pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S.card + 60) := by
  intro k
  induction k generalizing S with
  | zero =>
    intro hle
    have hS0 : S.card = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset ..)) (by omega)
  | succ k ih =>
    intro hle
    by_cases hlt : S.card < Y
    · refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨hlt, rfl⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset ..)) hlt
    · push Not at hlt
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvK, hC_pos, hcov⟩ := exists_vertex_covering_many_sum G K S hSK hSne
      let C := S.filter (fun x => x = v ∨ G.Adj v x)
      change 1 ≤ C.card at hC_pos
      have hcov_mul : 6 * S.card ≤ b + K.card * C.card := le_trans (hsum_deg S hSK) (Nat.add_le_add_left hcov b)
      let S' := S \ C
      have hC_sub : C ⊆ S := Finset.filter_subset ..
      have hS'_card : S'.card = S.card - C.card := by
        have := Finset.card_sdiff_add_card_eq_card hC_sub; dsimp only [S']; omega
      obtain ⟨U', hU'K, hU'unc, hU'phi⟩ := ih S' (Finset.Subset.trans Finset.sdiff_subset hSK) (by omega)
      refine ⟨insert v U', Finset.insert_subset hvK hU'K, ?_, Or.inr ?_⟩
      · refine lt_of_le_of_lt (Finset.card_le_card (fun x hx => ?_)) hU'unc
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot, hno⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, fun hc => ?_⟩,
          fun h => hxnot (Finset.mem_insert_of_mem h), fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩
        rcases (Finset.mem_filter.mp hc).2 with rfl | hadj
        · exact hxnot (Finset.mem_insert_self ..)
        · exact hno v (Finset.mem_insert_self ..) hadj
      · have hcard_ins : (insert v U').card ≤ U'.card + 1 := Finset.card_insert_le v U'
        have hstep : pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S'.card + 60 ≤
            pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S.card := by
          rw [hS'_card]
          exact pdomPhi5_step (by omega) (by omega) (by omega) (Finset.card_le_card hC_sub) hC_pos
            (fun h => by by_contra hc; have h1 : C.card ≤ 1 := (by omega); have h2 : K.card * C.card ≤ K.card := (by nlinarith); omega)
            (fun h => by by_contra hc; have h1 : C.card ≤ 2 := (by omega); have h2 : K.card * C.card ≤ 2 * K.card := (by nlinarith); omega)
            (fun h => by by_contra hc; have h1 : C.card ≤ 3 := (by omega); have h2 : K.card * C.card ≤ 3 * K.card := (by nlinarith); omega)
            (fun h => by by_contra hc; have h1 : C.card ≤ 4 := (by omega); have h2 : K.card * C.card ≤ 4 * K.card := (by nlinarith); omega)
        rcases hU'phi with ⟨_, rfl⟩ | hphi'
        · have hmono : pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) Y ≤
            pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S.card := by
            unfold pdomPhi5; omega
          have hcard1 : (insert v (∅ : Finset (Fin N))).card = 1 := by simp
          rw [hcard1]; omega
        · omega

theorem exists_partial_dom_set_deg5 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (b : ℕ)
    (hsum_deg : ∀ S ⊆ K, 6 * S.card ≤ b + ∑ x ∈ S, (1 + degIn G K x))
    {Y : ℕ} (hY1 : 1 ≤ Y) (hY_le : 6 * Y ≤ K.card) :
    ∃ U ⊆ K, (K.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y ∧
      360 * U.card + 360 * Y ≤ 149 * K.card + 48 * b + 360 := by
  obtain ⟨U, hUK, hunc, hphi⟩ := exists_partial_dom_step5 G K b hsum_deg Y hY1 K Subset.rfl K.card le_rfl
  refine ⟨U, hUK, hunc, ?_⟩
  rcases hphi with ⟨hlt, rfl⟩ | hle
  · omega
  · unfold pdomPhi5 at hle
    have hY_t1 : Y ≤ (K.card + b) / 6 := by omega
    have h1 : min Y ((K.card + b) / 6) = Y := Nat.min_eq_left hY_t1
    have h2 : min Y ((2 * K.card + b) / 6) = Y := Nat.min_eq_left (by omega)
    have h3 : min Y ((3 * K.card + b) / 6) = Y := Nat.min_eq_left (by omega)
    have h4 : min Y ((4 * K.card + b) / 6) = Y := Nat.min_eq_left (by omega)
    rw [h1, h2, h3, h4] at hle
    omega

/-! ### 3. Tightened Max-Cut Bound (`ctx.D < 2 * h`) -/

private lemma cut_score_symm {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N)) :
    ∑ u ∈ K \ A, (A.filter (fun v => G.Adj u v)).card =
      ∑ u ∈ A, ((K \ A).filter (fun v => G.Adj u v)).card := by
  have h1 : ∀ u ∈ K \ A, (A.filter (fun v => G.Adj u v)).card =
      ∑ v ∈ A, if G.Adj u v then 1 else 0 := fun u _ => by rw [Finset.sum_boole]; simp
  have h2 : ∀ u ∈ A, ((K \ A).filter (fun v => G.Adj u v)).card =
      ∑ v ∈ K \ A, if G.Adj u v then 1 else 0 := fun u _ => by rw [Finset.sum_boole]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => by simp only [G.adj_comm]))

private lemma maxcut_same_le_half {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N))
    (hAK : A ⊆ K)
    (hmax : ∀ B ⊆ K, ∑ u ∈ B, ((K \ B).filter (fun v => G.Adj u v)).card ≤
      ∑ u ∈ A, ((K \ A).filter (fun v => G.Adj u v)).card)
    {v : Fin N} (hvA : v ∈ A) :
    2 * (A.filter (fun u => G.Adj v u)).card ≤ (K.filter (fun u => G.Adj v u)).card := by
  let A' := A.erase v
  have hA'K : A' ⊆ K := Subset.trans (Finset.erase_subset ..) hAK
  have hle := hmax A' hA'K
  have hvK : v ∈ K := hAK hvA
  have hKA'_eq : K \ A' = insert v (K \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, A', Finset.mem_erase]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxK, fun hxA => hnot ⟨hxv, hxA⟩⟩
    · rintro (rfl | ⟨hxK, hxA⟩)
      · exact ⟨hvK, fun h => h.1 rfl⟩
      · exact ⟨hxK, fun h => hxA h.2⟩
  have hv_notKA : v ∉ K \ A := fun h => (Finset.mem_sdiff.mp h).2 hvA
  have hsum_A : ∑ u ∈ A, ((K \ A).filter (fun w => G.Adj u w)).card =
      ((K \ A).filter (fun w => G.Adj v w)).card +
      ∑ u ∈ A', ((K \ A).filter (fun w => G.Adj u w)).card := (Finset.add_sum_erase A _ hvA).symm
  have hsum_A' : ∑ u ∈ A', ((K \ A').filter (fun w => G.Adj u w)).card =
      (A.filter (fun u => G.Adj v u)).card +
      ∑ u ∈ A', ((K \ A).filter (fun w => G.Adj u w)).card := by
    have hper : ∀ u ∈ A', ((K \ A').filter (fun w => G.Adj u w)).card =
        (if G.Adj v u then 1 else 0) + ((K \ A).filter (fun w => G.Adj u w)).card := fun u _ => by
      rw [hKA'_eq, Finset.filter_insert]
      by_cases hvu : G.Adj v u
      · rw [if_pos hvu.symm, if_pos hvu,
            Finset.card_insert_of_notMem (fun hm => hv_notKA (Finset.mem_filter.mp hm).1)]; omega
      · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; omega
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
    have hfilt : A'.filter (fun u => G.Adj v u) = A.filter (fun u => G.Adj v u) := by
      ext u; simp only [Finset.mem_filter, A', Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hA⟩, hadj⟩ => ⟨hA, hadj⟩, fun ⟨hA, hadj⟩ => ⟨⟨fun heq => G.loopless.irrefl v (heq ▸ hadj), hA⟩, hadj⟩⟩
    rw [hfilt]
  have hsplit : (A.filter (fun u => G.Adj v u)).card + ((K \ A).filter (fun u => G.Adj v u)).card =
      (K.filter (fun u => G.Adj v u)).card := by
    rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨by rintro (⟨hA, h⟩ | ⟨⟨hK, _⟩, h⟩); exact ⟨hAK hA, h⟩; exact ⟨hK, h⟩,
      fun ⟨hK, h⟩ => by by_cases hA : u ∈ A; exact Or.inl ⟨hA, h⟩; exact Or.inr ⟨⟨hK, hA⟩, h⟩⟩
  omega

/-- Tightened max-cut bound valid for ALL `h ∈ Icc 2 ctx.D` with `ctx.D < 2 * h`:
`countGe w.b' h ≤ (w.w_star + 1 - w.a'.length) + w.b_star + tauAB ctx.H 0 (h - 1)`. -/
theorem fitBdry_maxcut_bound_tight {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {h : ℕ} (hh2 : 2 ≤ h) (h2h : ctx.D < 2 * h) :
    countGe w.b' h ≤ (w.w_star + 1 - w.a'.length) + w.b_star + tauAB ctx.H 0 (h - 1) := by
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  set s := w.a'.length
  set c := w.w_star + 1 - s
  let cutScore : Finset (Fin ctx.N) → ℕ := fun B =>
    ∑ u ∈ B, ((w.K_star \ B).filter (fun v => ctx.G.Adj u v)).card
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image w.K_star.powerset cutScore
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hA₀_sub : A₀ ⊆ w.K_star := Finset.mem_powerset.mp hA₀_mem
  let A : Finset (Fin ctx.N) := if A₀.card ≤ w.w_star then A₀ else w.K_star \ A₀
  have hA_sub : A ⊆ w.K_star := by dsimp only [A]; split_ifs; exact hA₀_sub; exact Finset.sdiff_subset
  have hA_card : A.card ≤ w.w_star := by
    have := w.hK_card; have := Finset.card_sdiff_add_card_eq_card hA₀_sub
    dsimp only [A]; split_ifs <;> omega
  have hA_max : ∀ B ⊆ w.K_star, cutScore B ≤ cutScore A := fun B hB => by
    have hle := hA₀_max B (Finset.mem_powerset.mpr hB)
    dsimp only [A]; split_ifs
    · exact hle
    · change cutScore B ≤ cutScore (w.K_star \ A₀)
      have hs := cut_score_symm ctx.G w.K_star A₀
      have hss : w.K_star \ (w.K_star \ A₀) = A₀ := Finset.sdiff_sdiff_eq_self hA₀_sub
      dsimp only [cutScore]; rw [hss, hs]; exact hle
  have hdeg_same : ∀ v ∈ w.K_star,
      2 * ((if v ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card ≤ ctx.D := fun v hv => by
    have h1 : 2 * ((if v ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card ≤
        (w.K_star.filter (fun u => ctx.G.Adj v u)).card := by
      by_cases hvA : v ∈ A
      · simp only [hvA, ↓reduceIte]; exact maxcut_same_le_half ctx.G w.K_star A hA_sub hA_max hvA
      · simp only [hvA, ↓reduceIte]
        exact maxcut_same_le_half ctx.G w.K_star (w.K_star \ A) Finset.sdiff_subset (fun B hB => by
          have hs := cut_score_symm ctx.G w.K_star A
          have hss : w.K_star \ (w.K_star \ A) = A := Finset.sdiff_sdiff_eq_self hA_sub
          rw [hss, hs]; exact hA_max B hB) (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
    have h2 : (w.K_star.filter (fun u => ctx.G.Adj v u)).card ≤ ctx.G.degree v := by
      rw [← ctx.G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun u hu => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hu).2)
    have := ctx.hdegG v; omega
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (s - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c, T₀]; omega
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr ⟨h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1', h2'⟩)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    have hhit : ∀ i ∈ J_R, ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ S := fun i hi => by
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l0 : Fin w.a[i] := ⟨0, hpos⟩
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨h0, _⟩ | ⟨hl, _⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
      · exact ⟨0, h0⟩
      · exact ⟨l0.succ, hl⟩
    have hle := card_stars_hitting_set_le_fb hNpos cR J_R S hhit
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    have hS_le : S.card ≤ s - 1 := le_trans (le_of_eq hS_card) (Nat.min_le_right ..)
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_all := Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i])
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_good := J_all \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJg_ge : countGe w.b' h ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_inter J_all (J_X ∪ J_K2)
    have h1' : (J_all ∩ (J_X ∪ J_K2)).card ≤ (J_X ∪ J_K2).card := Finset.card_le_card Finset.inter_subset_right
    have h2 := Finset.card_union_le J_X J_K2
    have hall : J_all.card = countGe w.b h := (countGe_eq_card_fin w.b h).symm
    have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
    dsimp only [J_good]; omega
  let B_verts := w.K_star.filter (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v)
  have hBv_card : B_verts.card ≤ w.b_star := by
    calc B_verts.card = ∑ _v ∈ B_verts, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ B_verts, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ w.b_star := w.hbstar_deg
  let J_TB := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ T₀ ∪ B_verts)
  let J_H := J_good \ J_TB
  have hJTB : J_TB.card ≤ T₀.card + B_verts.card :=
    le_trans (card_stars_hitting_set_le_fb hNpos cB J_TB (T₀ ∪ B_verts) (fun _ hi => (Finset.mem_filter.mp hi).2))
      (Finset.card_union_le ..)
  have hJH_out : ∀ i ∈ J_H, cB ⟨i, 0⟩ ∉ w.K_star := by
    intro i hi h0K
    have hig := (Finset.mem_sdiff.mp hi).1
    have hnotTB : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ T₀ ∪ B_verts := fun t ht =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, t, ht⟩)
    let x := cB ⟨i, 0⟩
    have hx_bd0 : (delIntEdgesList ctx.G ctx.Ks).degree x = 0 := by
      by_contra hne
      have hpos : 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree x := by omega
      exact hnotTB 0 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h0K, hpos⟩))
    let L := (Finset.univ : Finset (Fin w.b[i])).image (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩)
    have hL_card : h ≤ L.card := by
      have hinj : Function.Injective (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hig).1).2
    have hL_sub : L ⊆ (if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hyK : cB ⟨i, j.succ⟩ ∈ w.K_star := by
        by_contra hnotK
        have hadj_del : (delIntEdgesList ctx.G ctx.Ks).Adj x (cB ⟨i, j.succ⟩) := by
          rw [delIntEdgesList_adj_iff]
          refine ⟨hBadj.1, fun K hKm ⟨hxKm, hyKm⟩ => ?_⟩
          by_cases hKe : K = w.K_star
          · exact hnotK (hKe ▸ hyKm)
          · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hxKm h0K
        have hpos : 0 < (delIntEdgesList ctx.G ctx.Ks).degree x := by
          rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨cB ⟨i, j.succ⟩, (mem_neighborFinset ..).mpr hadj_del⟩
        omega
      rw [Finset.mem_filter]
      refine ⟨?_, hBadj.1⟩
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte]
        have hxS : x ∈ S := by
          by_contra hnot; exact hnotTB 0 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩))
        by_contra hyA
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩)⟩
      · simp only [hxA, ↓reduceIte]
        refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
        have hyS : cB ⟨i, j.succ⟩ ∈ S := by
          by_contra hnot; exact hnotTB j.succ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩))
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr ⟨hyS, Finset.mem_sdiff.mpr ⟨h0K, hxA⟩⟩)⟩
    have := Finset.card_le_card hL_sub
    have := hdeg_same x h0K
    omega
  obtain ⟨U_H, ⟨R_H, _, hRH_deg, hBH_deg⟩, hUH_card⟩ := exists_min_tauAB ctx.H 0 (h - 1)
  have hJH_le : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    rw [← hUH_card]
    refine card_stars_hitting_set_le_fb hNpos cB J_H U_H (fun i hi => ?_)
    have hig := (Finset.mem_sdiff.mp hi).1
    have hhi : h ≤ w.b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hig).1).2
    by_contra hnoU; push Not at hnoU
    have hdeg_le : (deleteVertsEdges ctx.H U_H).degree (cB ⟨i, 0⟩) ≤ h - 1 := by
      rw [← (deleteVertsEdges ctx.H U_H).card_neighborFinset_eq_degree]
      refine le_trans (Finset.card_le_card (fun y hy => ?_))
        (by rw [(deleteVertsEdges ctx.H U_H \ R_H).card_neighborFinset_eq_degree]; exact hBH_deg (cB ⟨i, 0⟩))
      rw [mem_neighborFinset] at hy ⊢
      refine ⟨hy, fun hR => ?_⟩
      have hpos : 0 < R_H.degree (cB ⟨i, 0⟩) := by
        rw [← R_H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hR⟩
      have := hRH_deg (cB ⟨i, 0⟩); omega
    let L := (Finset.univ : Finset (Fin w.b[i])).image (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩)
    have hL_card : h ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; exact hhi
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H U_H).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      refine ⟨?_, hnoU 0, hnoU l.succ⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hnotX : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ ctx.X := fun t ht =>
        (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht⟩))
      refine ⟨(delIntEdgesList_adj_iff ..).mpr ⟨hBadj.1, fun K hKm hpair => ?_⟩, hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · exact hJH_out i hi (hKe ▸ hpair.1)
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, hpair.1, hpair.2⟩⟩
        · exact (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, hpair.1, hpair.2⟩))
    have := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H U_H).card_neighborFinset_eq_degree] at this; omega
  have hsp : J_H.card + J_TB.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
  omega

end Erdos561
