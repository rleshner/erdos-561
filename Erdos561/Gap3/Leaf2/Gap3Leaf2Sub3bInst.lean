module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeIIB
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3bMaster

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma us_subset_three_of_mono {N D : ℕ} {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h) :
    ∀ h ∈ Finset.Icc 3 (D - 1), Us h ⊆ Us 3 := by
  intro h hh
  rcases Finset.mem_Icc.mp hh with ⟨h3, hD1⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
  clear h3 hh
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    have hstep := hUs_mono (3 + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact Subset.trans hstep (ih (by omega))

private lemma arrows_swap {N : ℕ} {α β : Type*} {G : SimpleGraph (Fin N)}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β}
    (h : Arrows G F₁ F₂) : Arrows G F₂ F₁ := fun R hR => by
  rcases h (G \ R) sdiff_le with h1 | h2
  · exact Or.inr h1
  · left
    have hEq : G \ (G \ R) = R := by
      ext x y; simp only [sdiff_adj]; exact ⟨fun ⟨h1, h2⟩ => by by_contra hn; exact h2 ⟨h1, hn⟩, fun hr => ⟨hR hr, fun ⟨_, hn⟩ => hn hr⟩⟩
    rwa [hEq] at h2

/-- `smallU` (`U + r + 1 ≤ t`) `2 * ν` and `2 * e` master bounds on `a_top`. -/
theorem sub3b_master_a_smallU {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top : List ℕ} (ha : IsValidSeq a_top) (hb : IsValidSeq b_top)
    (hG_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (hU_le : (Us 3).card + X.card + 1 ≤ b_top.length) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let sp := a_top.length - (w + r); let t := b_top.length
    let c3 := countGe a_top 3; let Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
    (2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3) ∧
    (2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5) := by
  intro w r U H_2 e nu tau1 sp t c3 Sca
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; change K_star.card = 2 * k + 1 at hk; clear * - hk; omega
  have hsp_eq : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
    rwa [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
  have hUs_sub3 := us_subset_three_of_mono hUs_mono
  have hbase : ∀ R_H : SimpleGraph (Fin N), R_H ≤ H_2 → r + U + matchingNum R_H ≤ t - 1 →
      2 * sp + 2 * r + c3 + Sca ≤ 1 + 2 * matchingNum (H_2 \ R_H) := by
    intro R_H hRH_le hcap
    have hbd := starForest_Kstar_H2_nu_bound hD hUs_deg hb ha (arrows_swap hG_ab)
      Subset.rfl Subset.rfl hRH_le hcap
    dsimp only at hbd
    have hsum_eq : ∑ h ∈ Finset.Icc 3 D,
        (countGe a_top h - (X.card - X.card) - (if h ≤ D - 1 then (Us h \ Us 3).card else 0)) = Sca := by
      refine Finset.sum_congr rfl (fun h hh => ?_)
      rw [Nat.sub_self, Nat.sub_zero]
      by_cases hD1 : h ≤ D - 1
      · rw [if_pos hD1, Finset.sdiff_eq_empty_iff_subset.mpr
          (hUs_sub3 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, hD1⟩)), Finset.card_empty, Nat.sub_zero]
      · rw [if_neg hD1, Nat.sub_zero]
    rw [hsum_eq, Nat.sub_self, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, mul_zero, add_zero, add_zero] at hbd
    change 2 * a_top.length + c3 + Sca ≤ K_star.card + 2 * matchingNum (H_2 \ R_H) at hbd
    linarith only [hbd, hKcard, hsp_eq]
  set q := t - 1 - r - U
  have hq_add : q + r + U + 1 = t := by clear * - hU_le; omega
  have hq_le_nu : q ≤ nu := by
    by_contra hgt; push Not at hgt
    have h0 := hbase H_2 le_rfl (by clear * - hgt hq_add; omega)
    rw [sdiff_self] at h0
    have hbot : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
      simp at this; linarith only [hMc, this]
    rw [hbot] at h0
    clear * - h0 hsp_pos hsp_eq; omega
  constructor
  · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hRH_bd
    have h0 := hbase R_H hRH_le (by clear * - hRH_nu hq_add; omega)
    change matchingNum (H_2 \ R_H) + q + tau1 ≤ e at hRH_bd
    linarith only [h0, hRH_bd, hq_add]
  · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hRH_bd
    have h0 := hbase R_H hRH_le (by clear * - hRH_nu hq_add; omega)
    change matchingNum (H_2 \ R_H) + q ≤ nu + 1 at hRH_bd
    linarith only [h0, hRH_bd, hq_add]

/-- Helper: extract the `2 * EC` lower bound from `starForest_Kstar_H2_nu_bound`'s LHS on `b_x`. -/
private lemma sub3b_bx_EC_ge {N D : ℕ} (hD : 4 ≤ D)
    {K_star X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    {b_x : List ℕ} {a_x_len : ℕ} {C_T : Finset ℕ}
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x_len + countGe b_x h - 1)
    (hax_le : a_x_len ≤ K_star.card / 2)
    (heh_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0) ≤
      2 * (K_star.card / 2 - a_x_len + 1)) :
    let EC := ∑ h ∈ C_T, (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) -
      (if h ≤ D - 1 then (Us h).card else 0))
    let lhs := (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (∑ h ∈ Finset.Icc 3 D, (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)))
    (3 ∈ C_T → 2 * EC + 2 * (K_star.card / 2 - a_x_len + 1) + 2 * (S_X.card + S_U.card) ≤ lhs) ∧
    (3 ∉ C_T → 2 * EC + 2 * (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) + S_X.card ≤ lhs) := by
  intro EC lhs
  have hSX_le : S_X.card ≤ X.card := Finset.card_le_card hSX
  have hSU_le : S_U.card ≤ (Us 3).card := Finset.card_le_card hSU
  have hpt_CT : ∀ h ∈ C_T,
      2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) + S_X.card ≤
        countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0) := fun h hh => by
    have hgt := hCT_gt h hh; have hub := heh_ub h (hCT_sub hh)
    have hUle : (if h ≤ D - 1 then (Us h \ S_U).card else 0) ≤ (if h ≤ D - 1 then (Us h).card else 0) := by
      split_ifs; exact Finset.card_le_card Finset.sdiff_subset; exact le_rfl
    clear * - hgt hub hUle hSX_le hax_le; omega
  constructor
  · intro h3
    have hsum_er : 2 * (∑ h ∈ C_T.erase 3,
        (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0))) ≤
        ∑ h ∈ C_T.erase 3, (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh)))
    have h3_gt := hCT_gt 3 h3; rw [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h3_gt
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h =>
      countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hCT_sub
    have hadd1 := Finset.add_sum_erase C_T
      (fun h => countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) h3
    have hadd2 := Finset.add_sum_erase C_T
      (fun h => a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) h3
    rw [if_pos (by clear * - hD; omega : 3 ≤ D - 1), Finset.card_sdiff_of_subset hSU] at hadd1
    rw [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at hadd2
    change (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) + _ = _ at hadd1
    change _ + _ = EC at hadd2
    clear * - hsum_er h3_gt hsum_ge hadd1 hadd2 hSX_le hSU_le hax_le; omega
  · intro h3not
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.add_sum_erase C_T
      (fun h => a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) hh0
    have h2 := Finset.add_sum_erase C_T
      (fun h => countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hh0
    have hpt0 := hpt_CT h0 hh0
    have hrest : 2 * (∑ h ∈ C_T.erase h0,
        (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0))) ≤
        ∑ h ∈ C_T.erase h0, (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh)))
    have hsub : insert 3 C_T ⊆ Finset.Icc 3 D :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩, hCT_sub⟩
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h =>
      countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hsub
    rw [Finset.sum_insert h3not, if_pos (by clear * - hD; omega : 3 ≤ D - 1), Finset.card_sdiff_of_subset hSU] at hsum_ge
    change _ + _ = EC at h1
    clear * - h1 h2 hpt0 hrest hsum_ge; omega

/-- Case 1+A (`a_x.length - 1 ≤ r + U + nu`) `2 * ν` / `2 * e` master bounds on `b_x` across `R1`/`R2`/`R3`. -/
theorem sub3b_master_b_case1A {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ} (hax : IsValidSeq a_x) (hbx : IsValidSeq b_x)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let sp := a_top.length - (w + r); let t := b_top.length; let g := w - a_x.length
    let cb3 := countGe b_x 3; let eb3 := cb3 - r - U
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    (r + U ≤ a_x.length - 1 →
      (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
        2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3) ∧
      (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)) ∧
    (r ≤ a_x.length - 1 → a_x.length - 1 < r + U →
      (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3) ∧
      (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)) ∧
    (a_x.length - 1 < r →
      (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3) ∧
      (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (a_x.length - 1) ≤ 2 * U + 2 * nu + 3)) := by
  intro w r U H_2 e nu tau1 sp t g cb3 eb3 EC
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; change K_star.card = 2 * k + 1 at hk; clear * - hk; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos hax
  have hg_add : a_x.length + g = w := Nat.add_sub_of_le hax_le
  have hsp_eq : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hbx_eq : b_x.length = sp + t + r + g := by clear * - hbx_len hg_add hsp_eq; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
    rwa [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
  have heh_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h - r - (if h ≤ D - 1 then (Us h).card else 0) ≤ 2 * (g + 1) :=
    fun h hh => leaf2_bx_eh_ub hK hUs_deg hax hG_ax hax_le h hh
  have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
    have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
    simp at this; linarith only [hMc, this]
  change a_x.length - 1 ≤ r + U + nu at hcase1A
  refine ⟨?_, ?_, ?_⟩
  · -- Regime R1: `r + U ≤ a_x.length - 1`
    intro hR1
    set q := a_x.length - 1 - r - U
    have hq_add : q + r + U = a_x.length - 1 := by clear * - hR1; omega
    have hq_le_nu : q ≤ nu := by clear * - hcase1A hq_add; omega
    have hR1_gen : ∀ R_H : SimpleGraph (Fin N), R_H ≤ H_2 → matchingNum R_H ≤ q →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 4 * g + 4 * r + 2 * U + 2 ≤ 2 * w + 1 + 2 * matchingNum (H_2 \ R_H)) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + 2 * g + 3 * r ≤ 2 * w + 1 + 2 * matchingNum (H_2 \ R_H)) := by
      intro R_H hRH_le hRH_nu
      have hbd := starForest_Kstar_H2_nu_bound hD hUs_deg hax hbx hG_ax Subset.rfl Subset.rfl hRH_le
        (by clear * - hRH_nu hq_add; omega)
      have hec := sub3b_bx_EC_ge hD hCT_sub hCT_ne Subset.rfl Subset.rfl hCT_gt hax_le heh_ub
      dsimp only at hbd hec
      rw [Nat.sub_self, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, mul_zero, add_zero, add_zero] at hbd
      rw [Nat.sub_self, Nat.sub_self, Nat.sub_zero, Nat.sub_zero] at hec
      change 2 * b_x.length + cb3 + _ ≤ K_star.card + 2 * matchingNum (H_2 \ R_H) at hbd
      exact ⟨fun h3 => by
          have h1 := hec.1 h3
          change 2 * EC + 2 * (g + 1) + 2 * (r + U) ≤ cb3 + _ at h1
          clear * - hbd h1 hbx_eq hKcard; omega,
        fun h3 => by
          have h1 := hec.2 h3
          change 2 * EC + 2 * cb3 + r ≤ cb3 + _ at h1
          clear * - hbd h1 hbx_eq hKcard; omega⟩
    obtain ⟨R1, hR1_le, hR1_nu, hR1_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hR1_bd
    obtain ⟨R2, hR2_le, hR2_nu, hR2_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hR2_bd
    have hg1 := hR1_gen R1 hR1_le hR1_nu
    have hg2 := hR1_gen R2 hR2_le hR2_nu
    change matchingNum (H_2 \ R1) + q + tau1 ≤ e at hR1_bd
    change matchingNum (H_2 \ R2) + q ≤ nu + 1 at hR2_bd
    exact ⟨fun h3 => ⟨by have := hg1.1 h3; clear * - this hR1_bd hq_add hg_add hax_pos; omega,
        by have := hg2.1 h3; clear * - this hR2_bd hq_add hg_add hax_pos; omega⟩,
      fun h3 => ⟨by have := hg1.2 h3; clear * - this hR1_bd hq_add hg_add hax_pos; omega,
        by have := hg2.2 h3; clear * - this hR2_bd hq_add hg_add hax_pos; omega⟩⟩
  · -- Regime R2: `r ≤ a_x.length - 1 < r + U`
    intro hR2_lo hR2_hi
    obtain ⟨S_U, hSU, hSU_card⟩ := Finset.exists_subset_card_eq (show a_x.length - 1 - r ≤ (Us 3).card by clear * - hR2_hi; omega)
    have hbd := starForest_Kstar_H2_nu_bound (R_H := ⊥) hD hUs_deg hax hbx hG_ax Subset.rfl hSU bot_le
      (by rw [hbot_nu, hSU_card]; clear * - hR2_lo; omega)
    have hec := sub3b_bx_EC_ge hD hCT_sub hCT_ne Subset.rfl hSU hCT_gt hax_le heh_ub
    dsimp only at hbd hec
    rw [sdiff_bot, Nat.sub_self, Nat.sub_zero, mul_zero, add_zero] at hbd
    rw [Nat.sub_self, Nat.sub_zero] at hec
    change 2 * b_x.length + (cb3 - (U - S_U.card)) + _ ≤ K_star.card + 2 * (U - S_U.card) + 2 * nu at hbd
    exact ⟨fun h3 => by
        have h1 := hec.1 h3
        change 2 * EC + 2 * (g + 1) + 2 * (r + S_U.card) ≤ (cb3 - (U - S_U.card)) + _ at h1
        clear * - hbd h1 hSU_card hbx_eq hKcard hg_add hax_pos hR2_lo hR2_hi; omega,
      fun h3 => by
        have h1 := hec.2 h3
        change 2 * EC + 2 * (cb3 - (U - S_U.card)) + r ≤ (cb3 - (U - S_U.card)) + _ at h1
        exact ⟨by clear * - hbd h1 hSU_card hbx_eq hKcard hg_add hax_pos hR2_lo hR2_hi; omega,
          by clear * - hbd h1 hSU_card hbx_eq hKcard hg_add hax_pos hR2_lo hR2_hi; omega⟩⟩
  · -- Regime R3: `a_x.length - 1 < r`
    intro hR3
    obtain ⟨S_X, hSX, hSX_card⟩ := Finset.exists_subset_card_eq (show a_x.length - 1 ≤ X.card by clear * - hR3; omega)
    have hbd := starForest_Kstar_H2_nu_bound (R_H := ⊥) hD hUs_deg hax hbx hG_ax hSX (Finset.empty_subset _) bot_le
      (by rw [hbot_nu, hSX_card, Finset.card_empty]; omega)
    have hec := sub3b_bx_EC_ge hD hCT_sub hCT_ne hSX (Finset.empty_subset _) hCT_gt hax_le heh_ub
    dsimp only at hbd hec
    rw [sdiff_bot, Finset.card_empty, Nat.sub_zero] at hbd
    rw [Finset.card_empty, Nat.sub_zero, add_zero] at hec
    change 2 * b_x.length + (cb3 - (r - S_X.card) - U) + _ ≤ K_star.card + 2 * (r - S_X.card) + 2 * U + 2 * nu at hbd
    exact ⟨fun h3 => by
        have h1 := hec.1 h3
        change 2 * EC + 2 * (g + 1) + 2 * S_X.card ≤ (cb3 - (r - S_X.card) - U) + _ at h1
        clear * - hbd h1 hSX_card hbx_eq hKcard hg_add hax_pos hR3; omega,
      fun h3 => by
        have h1 := hec.2 h3
        change 2 * EC + 2 * (cb3 - (r - S_X.card) - U) + S_X.card ≤ (cb3 - (r - S_X.card) - U) + _ at h1
        clear * - hbd h1 hSX_card hbx_eq hKcard hg_add hax_pos hR3; omega⟩

/-- `U`-unconditional graph bounds shared by `smallU` and `largeU` in Subgoal 3b. -/
theorem sub3b_graph_bounds_base
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a_top b_top : List ℕ} (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    {W_Dp1 : ℕ} (hW1' : W_Dp1 ≤ 1) (hWtop : W_Dp1 ≤ (D - bdryDef G D K_star) / 2) :
    let w := K_star.card / 2; let r := X.card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let nu_out := matchingNum H_out; let b2 := bdryEdgeCount H_2 K_star
    let bdef := bdryDef G D K_star; let Dm2 := D - 2; let slack := (D - bdef) / 2 - W_Dp1
    let sp := a_top.length - (w + r); let t := b_top.length
    (tau1 ≤ nu ∧ nu + tau1 ≤ e ∧ e ≤ nu + 2 * tau1) ∧
    (nu_out ≤ nu ∧ nu ≤ nu_out + b2 ∧ nu_out + b2 ≤ e ∧ e ≤ b2 + nu_out + 2 * tau1) ∧
    (b2 ≤ bdef ∧ bdef ≤ Dm2 ∧ Dm2 ≤ 2 * slack + bdef ∧ nu_out + 2 ≤ r + sp + t) := by
  intro w r H_2 H_out e nu tau1 nu_out b2 bdef Dm2 slack sp t
  have hHout_e : H_out.edgeSet.ncard + b2 = e := Hout_edges_add_bdry
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H_2 K_star)) (hH2_deg2 v)
  have hHout_nu_le_e : nu_out ≤ H_out.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H_out
    linarith only [hMc, Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)]
  have hHout_e_ub := deg_le_two_e_le_nu_add_two_tau1 hHout_deg2
  have hHout_tau : tauK H_out 1 ≤ tau1 := tauK_mono_subgraph (deleteVertsEdges_le H_2 K_star) 1
  have hbdef_Dm2 : bdef ≤ Dm2 := hK.hb_le
  have hslack : Dm2 ≤ 2 * slack + bdef := by
    have hdiv : 2 * ((D - bdef) / 2) = D - bdef := by
      have := Nat.div_add_mod (D - bdef) 2; linarith only [this, hK.hb_par]
    have hDm : Dm2 + 2 = D := Nat.sub_add_cancel (by linarith only [hD])
    have hDb : (D - bdef) + bdef = D := Nat.sub_add_cancel (by linarith only [hDm, hbdef_Dm2])
    have hsl : slack + W_Dp1 = (D - bdef) / 2 := Nat.sub_add_cancel hWtop
    linarith only [hdiv, hDb, hDm, hsl, hW1']
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hnuG : nu_out + 2 ≤ r + sp + t := by
    have h1 := wstar_add_matchingNum_Hout_le (G := G) (K_star := K_star) (X := X) (U := U) hnuK
    change w + nu_out ≤ matchingNum G at h1
    have h4 : (a_top.length + t - 2) + 2 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [h1, hnu_ab, hsp_add, h4]
  exact ⟨⟨deg_le_two_tauK1_le_matchingNum hH2_deg2, matchingNum_add_tauK_one_le_edges H_2,
      deg_le_two_e_le_nu_add_two_tau1 hH2_deg2⟩,
    ⟨matchingNum_mono (deleteVertsEdges_le H_2 K_star), matchingNum_H2_le_Hout_add_bdry,
      by linarith only [hHout_nu_le_e, hHout_e], by linarith only [hHout_e, hHout_e_ub, hHout_tau]⟩,
    ⟨bdryEdgeCount_le_bdryDef_H2 hK, hbdef_Dm2, hslack, hnuG⟩⟩

end Erdos561
