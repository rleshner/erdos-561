module

public import Erdos561.Gap3.Arith.Gap3Leaf2Sub3bArithLarge
public import Erdos561.Gap3.Arith.Gap3Leaf2Sub3bArithSmall
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3bET
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3bInst
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3bLargeU
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3bSetup

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure-`ℕ` Case 1+A helper converting `leaf2_case1A_Hout_bounds` into normalized regime forms. -/
private lemma sub3b_norm_reg
    {w r sp t g ax1 U nu_out b2 EC cb3 eb3 : ℕ} {C_T : Finset ℕ}
    (hax1 : ax1 + g + 1 = w)
    (hreg4 :
      (w - g - 1 ≥ r + U ∧ w - g - 1 ≤ r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 > r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2)) ∨
      (w - g - 1 ≥ r ∧ w - g - 1 < r + U ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 < r ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out))) :
    (3 ∈ C_T →
      (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∨
      (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∨
      (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∨
      (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out)) ∧
    (3 ∉ C_T →
      (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out) ∨
      (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2) ∨
      (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out) ∨
      (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 3 + 2 * U + b2 + 2 * nu_out)) := by
  have heq : w - g - 1 = ax1 := by clear * - hax1; omega
  rw [heq] at hreg4
  refine ⟨fun h3C => ?_, fun h3C => ?_⟩
  · rcases hreg4 with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, h3 h3C⟩
    · exact Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, h2 h3C⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, h3 h3C⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h1 hax1; omega, h2 h3C⟩))
  · rcases hreg4 with ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩
    · exact Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, h4 h3C⟩
    · exact Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, h3 h3C⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, (h4 h3C).1, (h4 h3C).2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h1 hax1; omega, h3 h3C⟩))

/-- **Gap 3 Leaf 2 Subgoal 3b** (`C_hit ∩ T ≠ ∅`, `W_2 ≤ Δ + |U| + τ₁`, `T_A ≠ ∅`). -/
theorem gap3_leaf2_sub3b
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h)
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hW2_tau : layerW (shiftFam n m d S 0) 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    (hnot_out : ¬ ∀ h ∈ Finset.Icc 3 D \
      (Finset.Icc 3 D).filter (fun h =>
        K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1),
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w := K_star.card / 2; set r := X.card; set Δ := w + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H (Us 3); set H_out := deleteVertsEdges H_2 K_star
  set a_x := n.drop x_star; set b_x := m.drop (d - x_star)
  have hΔ : Δ = w + r := rfl
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hax_val : IsValidSeq a_x := (hF_val _ hmem_x).1
  have hbx_val : IsValidSeq b_x := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) v
    rwa [if_pos (Nat.le_sub_of_add_le hD)] at h
  have hUs_deg_D1 : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1 := fun h hh v => by
    have h1 := hUs_deg_3D h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; clear * - this; omega⟩) v
    rwa [if_pos (Finset.mem_Icc.mp hh).2] at h1
  obtain ⟨ha_len_le, hsp_pos, ⟨hTA_ne, hTA_sub_D1⟩, hTA_ub, hTA_gt, htr_c3t, ⟨hEA_pos, hET_pos, hEA_ET⟩⟩ :=
    sub3b_setup hD hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcaD1 hcb2 hArr_F'
      hUs_deg_3D hc2_le_Δ hax_le hx_max' hcbx2 hChitT hnot_out
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  let C_T := (Finset.Icc 3 D).filter (fun h => Δ + Us' h < layerW F h ∧ layerW F h ≤ a_x.length + countGe b_x h - 1)
  let T_A := (Finset.Icc 3 D \ C_T).filter (fun h => Δ + Us' h < layerW F h)
  change a_top.length ≤ Δ + (Us 3).card + tauK H_2 1 at ha_len_le
  change Δ < a_top.length at hsp_pos
  change T_A.Nonempty at hTA_ne; change T_A ⊆ Finset.Icc 3 (D - 1) at hTA_sub_D1
  change ∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1 at hTA_ub
  change ∀ h ∈ T_A, 1 + r + (Us h).card < countGe a_top h at hTA_gt
  change r < countGe a_top 3 ∧ r < b_top.length ∧ b_top.length ≤ w ∧ w + r + 2 ≤ countGe a_top 3 + b_top.length at htr_c3t
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hTA_sub : T_A ⊆ Finset.Icc 3 D := Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset
  have hCT_TA_disj : Disjoint C_T T_A :=
    Finset.disjoint_left.mpr (fun h hh1 hh2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh2).1).2 hh1)
  have hCT_gt : ∀ h ∈ C_T, w + r + (if h ≤ D - 1 then (Us h).card else 0) < a_x.length + countGe b_x h - 1 := fun h hh => by
    rcases (Finset.mem_filter.mp hh).2 with ⟨h1, h2⟩; exact lt_of_lt_of_le h1 h2
  set sp := a_top.length - Δ; set t := b_top.length; set c2 := countGe a_top 2; set c3 := countGe a_top 3
  set g := w - a_x.length; set ax1 := a_x.length - 1; set U_c := (Us 3).card
  set e := H_2.edgeSet.ncard; set nu := matchingNum H_2; set tau1 := tauK H_2 1
  set nu_out := matchingNum H_out; set tau1_out := tauK H_out 1
  set b2 := bdryEdgeCount H_2 K_star; set bdef := bdryDef G D K_star; set Dm2 := D - 2
  set slack := (D - bdef) / 2 - layerW F (D + 1); set W2 := layerW F 2; set W3 := layerW F 3
  set cb3 := countGe b_x 3; set eb3 := cb3 - r - U_c
  set EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - Δ - Us' h)
  set EA := ∑ h ∈ T_A, (layerW F h - Δ - Us' h)
  set ET := ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card)
  set UA := ∑ h ∈ T_A, Us' h
  set Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
  change 1 ≤ EA at hEA_pos; change 1 ≤ ET at hET_pos; change EA + w ≤ t + ET at hEA_ET
  change W2 ≤ w + r + U_c + tau1 at hW2_tau
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2 at hWtop
  change layerW F (D + 1) ≤ 1 at hW1'
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos hax_val
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + Δ = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this, hΔ]
  have hax1_eq : ax1 + g + 1 = w := by
    have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
    have h2 : ax1 + 1 = a_x.length := Nat.sub_add_cancel hax_pos
    linarith only [h1, h2]
  have hg1 : g + 1 ≤ w := by linarith only [hax1_eq]
  have hD2 : 2 ≤ Dm2 := Nat.le_sub_of_add_le hD
  have hsp1 : 1 ≤ sp := Nat.sub_pos_of_lt hsp_pos
  have hsp_U : sp ≤ U_c + tau1 := Nat.sub_le_iff_le_add'.mpr (by linarith only [ha_len_le, hΔ])
  have hc3_c2 : c3 ≤ c2 := ns_countGe_antitone a_top (by decide)
  have hca_ge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a_top h := fun h hh =>
    le_trans (le_of_eq hcaD1.symm) (ns_countGe_antitone a_top (Finset.mem_Icc.mp hh).2)
  have hW2_disj : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp := by
    change W2 ≤ max (c2 + t - 1) a_top.length at hW2_max
    rcases le_max_iff.mp hW2_max with h1 | h2
    · left; have hsub := Nat.sub_add_cancel (show 1 ≤ c2 + t by clear * - htr_c3t hc3_c2; omega); linarith only [h1, hsub]
    · right; linarith only [h2, hsp_add]
  have hcb3_ub : cb3 ≤ sp + r + g + 1 := by
    have h1 : cb3 ≤ countGe b_x 2 := ns_countGe_antitone b_x (by decide)
    change countGe b_x 2 = (a_top.length - a_x.length) + 1 at hcbx2
    have h3 : g + a_x.length = w := Nat.sub_add_cancel hax_le
    have h5 : (a_top.length - a_x.length) + a_x.length = a_top.length := Nat.sub_add_cancel (by linarith only [hsp_add, h3])
    linarith only [h1, hcbx2, hsp_add, h3, h5]
  have heb3_1 : cb3 ≤ r + U_c + eb3 := by clear * -; omega
  have heb3_2 : eb3 ≤ cb3 := by clear * -; omega
  have heb3_ub : eb3 ≤ 2 * g + 2 := by
    have h1 := leaf2_bx_eh_ub hK hUs_deg_3D hax_val (hG _ hmem_x) hax_le 3
      (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩)
    rw [if_pos (Nat.le_sub_of_add_le hD)] at h1; change eb3 ≤ 2 * (g + 1) at h1; linarith only [h1]
  obtain ⟨⟨htau_nu, hnt, he_ub⟩, ⟨hnu_out_le, hnu_bd, he_lo_out, he_ub_out⟩,
    ⟨hb2_bdef, hbdef_Dm2, hslack, hnuG⟩⟩ :=
    sub3b_graph_bounds_base hD hK hnuK hH2_deg2 hbt_ge2 hnu_ab hsp_pos hW1' hWtop
  change tau1 ≤ nu at htau_nu; change nu + tau1 ≤ e at hnt; change e ≤ nu + 2 * tau1 at he_ub
  change nu_out ≤ nu at hnu_out_le; change nu ≤ nu_out + b2 at hnu_bd
  change nu_out + b2 ≤ e at he_lo_out; change e ≤ b2 + nu_out + 2 * tau1 at he_ub_out
  change b2 ≤ bdef at hb2_bdef; change bdef ≤ Dm2 at hbdef_Dm2
  change Dm2 ≤ 2 * slack + bdef at hslack; change nu_out + 2 ≤ r + sp + t at hnuG
  obtain ⟨htau1o_le, htau1o_nu, he_lo_o2, he_ub_o2⟩ := sub3b_Hout_tau1_bounds hH2_deg2
  change tau1_out ≤ tau1 at htau1o_le; change tau1_out ≤ nu_out at htau1o_nu
  change nu_out + tau1_out + b2 ≤ e at he_lo_o2; change e ≤ b2 + nu_out + 2 * tau1_out at he_ub_o2
  obtain ⟨hET1, hET2, hET3⟩ := sub3b_ET_RV1_RH_bounds hD hK hUs_deg_D1 ha_val hb_val hb2
    (hG _ hmem) hsp_pos hTA_sub_D1 hET_pos
  change 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U_c + 2 * e + 1 at hET1
  change 2 * sp + 2 * t + ET ≤ 2 * U_c + 2 * nu + 3 at hET2
  change 2 * sp + ET + 1 ≤ 2 * U_c + 2 * tau1 at hET3
  have hTA_bounds := sub3_TA_sum_bounds hD htr_c3t.2.2.1 hTA_sub hca_ge1
    (fun h hh => (Finset.mem_filter.mp hh).2) hTA_ub
  have h3D_bounds := sub3_sum_3D_bounds (Δ := Δ) hD hCT_sub hTA_sub hCT_TA_disj
    (fun h hh => (Finset.mem_filter.mp hh).2.2)
    (fun h hh hC hA => by by_contra hgt; push Not at hgt; exact hA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh, hC⟩, hgt⟩))
  have hLF_eq : targetLFam F = layerW F 1 + W2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by clear * - hD; ext x; simp; omega, Finset.sum_insert (by simp),
        show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by clear * - hD; ext x; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hsum_Us_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by clear * - hD; ext x; simp; omega
    have hDnm : D ∉ Finset.Icc 3 (D - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one
    have hUsD : Us' D = 0 := if_neg (by intro hle; exact Nat.not_lt.mpr hle (Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one))
    rw [hsp, Finset.sum_insert hDnm, hUsD, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hUs3_eq : Us' 3 = U_c := if_pos (Nat.le_sub_of_add_le hD)
  have hD_mul : D * Δ = 2 * Δ + Dm2 * Δ := by
    calc D * Δ = (2 + Dm2) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 2 * Δ + Dm2 * Δ := Nat.add_mul ..
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hG_lb' : D * Δ + (D - bdef) / 2 + (2 * U_c + (∑ h ∈ Finset.Icc 3 D, Us' h) + e) ≤ G.edgeSet.ncard := by
    rw [hsum_Us_eq]; linarith only [hG_lb, hUs_e]
  have hW1_add : layerW F 1 + 1 = w + r + sp + t := by
    have h2 : (a_top.length + t - 1) + 1 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [hW1_eq, h2, hsp_add]
  have hslack_add : layerW F (D + 1) + slack = (D - bdef) / 2 := Nat.add_sub_of_le hWtop
  have hclose_std : sp + t + W2 + EC + EA ≤ w + r + 2 * U_c + e + slack + 1 → targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
    have h4 := h3D_bounds.1; change _ ≤ Dm2 * Δ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul, hW1_add, hslack_add, h4, hcore, hΔ]
  have hclose_W3 : 3 ∉ C_T → 3 ∉ T_A →
      sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U_c + e + slack + 1 →
      targetLFam F ≤ G.edgeSet.ncard := fun h3nC h3nA hcore => by
    have h4 := h3D_bounds.2 h3nC h3nA; rw [hUs3_eq] at h4; change _ + U_c ≤ (D - 3) * Δ + _ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul3, hW1_add, hslack_add, h4, hcore, hΔ]
  have hTA_p := hTA_bounds.2 hTA_ne
  have h3inTA_p : 3 ∈ T_A → EA + UA + Dm2 + w + r ≤ t + Sca ∧ U_c ≤ UA ∧ w + r + U_c + 2 ≤ c3 + t := fun h3A => by
    have := hTA_p.2.1 h3A; rwa [hUs3_eq] at this
  have h3outTA_p : 3 ∉ T_A → EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 := hTA_p.2.2
  have h3out_le : 3 ∉ C_T → 3 ∉ T_A → W3 ≤ w + r + U_c ∧ 3 ≤ Dm2 := fun h3C h3A => by
    refine ⟨?_, ?_⟩
    · by_contra hgt; push Not at hgt
      exact h3A (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩, h3C⟩,
        by change Δ + Us' 3 < W3; rwa [hUs3_eq]⟩)
    · have ⟨h0, hh0⟩ := hTA_ne
      have hne3 : h0 ≠ 3 := fun heq => h3A (heq ▸ hh0)
      rcases Finset.mem_Icc.mp (hTA_sub_D1 hh0) with ⟨h3, hD1⟩; clear * - hne3 h3 hD1 hD; omega
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  have hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3 := by
    rcases hWh_cases 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) with h1 | h2 | h3
    · exact Or.inl h1
    · right; left; have h2' : c3 + t - 1 + 1 = c3 + t := Nat.sub_add_cancel (by clear * - htr_c3t; omega); linarith only [h2, h2']
    · right; right; change W3 ≤ a_x.length + cb3 - 1 at h3
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length + cb3 - 1 + 1 = a_x.length + cb3 := Nat.sub_add_cancel (by linarith only [hax_pos])
      linarith only [h3, h1, h2']
  -- Split by `C_T = ∅` first, then `smallU` vs `largeU`!
  by_cases hCT_e : C_T = ∅
  · have hEC0 : EC = 0 := by simp [EC, hCT_e]
    have h3C : 3 ∉ C_T := by rw [hCT_e]; exact Finset.notMem_empty 3
    by_cases hU_small : U_c + r + 1 ≤ t
    · have hU_le_t' : (Us 3).card ≤ b_top.length - X.card - 1 := by clear * - hU_small; omega
      obtain ⟨_, _, _, hatop⟩ := sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab
        hK hnuK hH2_deg2 hWtop hW1' hsp_pos htr_c3t.2.1 hU_le_t'
      obtain ⟨hma1, hma2⟩ := sub3b_master_a_smallU hD hK hUs_mono hUs_deg_3D ha_val hb_val (hG _ hmem) hsp_pos hU_small
      have hce := sub3b_arith_CT_empty_smallU (UA := UA) (W3 := W3) hD2 hsp1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG
        hEA_pos hEA_ET hET1 hET2 hET3 hU_small hma1 hma2 hatop
      by_cases h3A : 3 ∈ T_A
      · have h3p := h3inTA_p h3A; exact hclose_std (by have := hce.1 h3p.1 h3p.2.1 h3p.2.2; linarith only [this, hEC0])
      · exact hclose_W3 h3C h3A (by have := hce.2 (h3outTA_p h3A) (h3out_le h3C h3A).1; linarith only [this, hEC0])
    · have hlargeU : t ≤ r + U_c := by clear * - hU_small; omega
      obtain ⟨hLU1, hLU2, hLU3, hLU4⟩ := sub3b_largeU_bounds hD hK hHdeg hUs_deg_3D ha_val hb_val haD
        (hG _ hmem) hsp_pos htr_c3t.2.1 hlargeU hTA_sub_D1 hTA_ne hTA_gt
      have hce := sub3b_arith_CT_empty_largeU (W3 := W3) hD2 hsp1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG
        hEA_pos hEA_ET hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4
      by_cases h3A : 3 ∈ T_A
      · exact hclose_std (by have := hce.1 (h3inTA_p h3A).2.2; linarith only [this, hEC0])
      · exact hclose_W3 h3C h3A (by have := hce.2 (h3out_le h3C h3A).1; linarith only [this, hEC0])
  -- Now `C_T.Nonempty`: share `hEC_pos`, `hcb3_in`, `hcb3_out`, and Case 1+A / Case B graph bounds!
  have hCT_ne : C_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCT_e
  have hEC_pos : 1 ≤ EC := by
    have ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.single_le_sum (f := fun h => a_x.length + countGe b_x h - 1 - Δ - Us' h) (fun _ _ => Nat.zero_le _) hh0
    have hgt := hCT_gt h0 hh0; change Δ + Us' h0 < a_x.length + countGe b_x h0 - 1 at hgt
    exact le_trans (by clear * - hgt; omega) h1
  have hcb3_in : 3 ∈ C_T → g + r + U_c + 2 ≤ cb3 := fun h3C => by
    have hgt := hCT_gt 3 h3C; rw [if_pos (Nat.le_sub_of_add_le hD)] at hgt; clear * - hgt hax1_eq; omega
  have hcb3_out : g + r + 2 ≤ cb3 := by
    have ⟨h0, hh0⟩ := hCT_ne
    have hgt := hCT_gt h0 hh0
    have hle := ns_countGe_antitone b_x (Finset.mem_Icc.mp (hCT_sub hh0)).1
    clear * - hgt hle hax1_eq; omega
  by_cases hcase1A : ax1 ≤ r + U_c + nu
  · have h1A : w ≤ g + 1 + r + U_c + nu := by clear * - hcase1A hax1_eq; omega
    obtain ⟨hHC, hHC_nu, hreg4⟩ := leaf2_case1A_Hout_bounds hD hK hUs_deg_3D hax_val hbx_val
      hbx_leD (hG _ hmem_x) hax_le hbx_len hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    change sp + t + tau1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U_c + e + 1 at hHC
    change sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U_c + nu + 2 at hHC_nu
    obtain ⟨hmb1, hmb2, hmb3⟩ := sub3b_master_b_case1A hD hK hUs_deg_3D hax_val hbx_val (hG _ hmem_x)
      hsp_pos hax_le hbx_len hCT_sub hCT_ne hCT_gt hcase1A
    have hregN := sub3b_norm_reg hax1_eq hreg4
    have hmb1' : r + U_c + g + 1 ≤ w →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
          2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U_c + 2 * e + 3 ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U_c + 2 * nu + 5) := fun h => hmb1 (by clear * - h hax1_eq; omega)
    have hmb2' : r + g + 1 ≤ w → w ≤ g + r + U_c →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U_c + 2 * nu + 3) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U_c + 2 * nu + 3 ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U_c + 2 * nu + 5) := fun h1 h2 =>
      hmb2 (by clear * - h1 hax1_eq; omega) (by clear * - h2 hax1_eq; omega)
    have hmb3' : w ≤ g + r →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U_c + 2 * nu + 3) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U_c + 2 * nu + 3) := fun h =>
      hmb3 (by clear * - h hax1_eq; omega)
    have hmb23_in : 3 ∈ C_T → w ≤ g + r + U_c → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U_c + 2 * nu + 3 := fun h3C h => by
      by_cases hr : r + g + 1 ≤ w; exact (hmb2' hr h).1 h3C; exact (hmb3' (by clear * - hr; omega)).1 h3C
    by_cases hU_small : U_c + r + 1 ≤ t
    · have hU_le_t' : (Us 3).card ≤ b_top.length - X.card - 1 := by clear * - hU_small; omega
      obtain ⟨_, _, _, hatop⟩ := sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab
        hK hnuK hH2_deg2 hWtop hW1' hsp_pos htr_c3t.2.1 hU_le_t'
      obtain ⟨hma1, hma2⟩ := sub3b_master_a_smallU hD hK hUs_mono hUs_deg_3D ha_val hb_val (hG _ hmem) hsp_pos hU_small
      by_cases h3C : 3 ∈ C_T
      · rw [if_pos h3C] at hHC hHC_nu
        exact hclose_std (sub3b_arith_case1A_smallU_3inCT hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
          htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
          he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
          (hcb3_in h3C) hcb3_ub (by linarith only [hHC]) (by linarith only [hHC_nu]) hEA_pos hEA_ET
          (h3outTA_p (Finset.disjoint_left.mp hCT_TA_disj h3C)) hET1 hET2 hET3 hU_small hma1 hma2 hatop
          (fun h => (hmb1' h).1 h3C) (hmb23_in h3C) (hregN.1 h3C))
      · rw [if_neg h3C, add_zero] at hHC hHC_nu
        by_cases h3A : 3 ∈ T_A
        · have h3p := h3inTA_p h3A
          exact hclose_std (sub3b_arith_case1A_smallU_3inTA hD2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET h3p.1 h3p.2.1 h3p.2.2
            hET1 hET2 hET3 hU_small hma1 hma2 hatop (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
        · have h3o := h3out_le h3C h3A
          exact hclose_W3 h3C h3A (sub3b_arith_case1A_smallU_3out h3o.2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj h3o.1 hW3_max htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET (h3outTA_p h3A)
            hET1 hET2 hET3 hU_small hma1 hma2 hatop (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
    · have hlargeU : t ≤ r + U_c := by clear * - hU_small; omega
      obtain ⟨hLU1, hLU2, hLU3, hLU4⟩ := sub3b_largeU_bounds hD hK hHdeg hUs_deg_3D ha_val hb_val haD
        (hG _ hmem) hsp_pos htr_c3t.2.1 hlargeU hTA_sub_D1 hTA_ne hTA_gt
      by_cases h3C : 3 ∈ C_T
      · rw [if_pos h3C] at hHC hHC_nu
        exact hclose_std (sub3b_arith_case1A_largeU_3inCT hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
          htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
          he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
          (hcb3_in h3C) hcb3_ub (by linarith only [hHC]) (by linarith only [hHC_nu]) hEA_pos hEA_ET
          hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4 (fun h => (hmb1' h).1 h3C) (hmb23_in h3C) (hregN.1 h3C))
      · rw [if_neg h3C, add_zero] at hHC hHC_nu
        by_cases h3A : 3 ∈ T_A
        · exact hclose_std (sub3b_arith_case1A_largeU_3inTA hD2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET (h3inTA_p h3A).2.2
            hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4 (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
        · have h3o := h3out_le h3C h3A
          exact hclose_W3 h3C h3A (sub3b_arith_case1A_largeU_3out h3o.2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj h3o.1 hW3_max htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET
            hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4 (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
  · push Not at hcase1A
    have hcaseB' : r + g + U_c + nu + 2 ≤ w := by clear * - hcase1A hax1_eq; omega
    have hB := leaf2_caseB_star_exp_bound hD hK hUs_deg_3D hax_val hbx_val hbx_leD (hG _ hmem_x)
      hax_le hbx_len hcbx2 hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    change (3 ∈ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu) ∧
           (3 ∉ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U_c + nu) at hB
    by_cases hU_small : U_c + r + 1 ≤ t
    · have hU_le_t' : (Us 3).card ≤ b_top.length - X.card - 1 := by clear * - hU_small; omega
      obtain ⟨_, _, _, hatop⟩ := sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab
        hK hnuK hH2_deg2 hWtop hW1' hsp_pos htr_c3t.2.1 hU_le_t'
      obtain ⟨hma1, hma2⟩ := sub3b_master_a_smallU hD hK hUs_mono hUs_deg_3D ha_val hb_val (hG _ hmem) hsp_pos hU_small
      have hcb := sub3b_arith_caseB_smallU (UA := UA) (W3 := W3) hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG hcaseB'
        hcb3_ub hEA_pos hEA_ET hET1 hET2 hET3 hU_small hma1 hma2 hatop
      by_cases h3C : 3 ∈ C_T
      · exact hclose_std (hcb.1 (hcb3_in h3C) (hB.1 h3C) (h3outTA_p (Finset.disjoint_left.mp hCT_TA_disj h3C)))
      · by_cases h3A : 3 ∈ T_A
        · have h3p := h3inTA_p h3A; exact hclose_std (hcb.2.1 hcb3_out (hB.2 h3C) h3p.1 h3p.2.1 h3p.2.2)
        · have h3o := h3out_le h3C h3A; exact hclose_W3 h3C h3A (hcb.2.2 h3o.2 hcb3_out (hB.2 h3C) (h3outTA_p h3A) h3o.1 hW3_max)
    · have hlargeU : t ≤ r + U_c := by clear * - hU_small; omega
      obtain ⟨hLU1, hLU2, hLU3, hLU4⟩ := sub3b_largeU_bounds hD hK hHdeg hUs_deg_3D ha_val hb_val haD
        (hG _ hmem) hsp_pos htr_c3t.2.1 hlargeU hTA_sub_D1 hTA_ne hTA_gt
      have hcb := sub3b_arith_caseB_largeU (W3 := W3) hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG hcaseB'
        hcb3_ub hEA_pos hEA_ET hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4
      by_cases h3C : 3 ∈ C_T
      · exact hclose_std (hcb.1 (hcb3_in h3C) (hB.1 h3C))
      · by_cases h3A : 3 ∈ T_A
        · exact hclose_std (hcb.2.1 hcb3_out (hB.2 h3C) (h3inTA_p h3A).2.2)
        · have h3o := h3out_le h3C h3A; exact hclose_W3 h3C h3A (hcb.2.2 h3o.2 hcb3_out (hB.2 h3C) h3o.1 hW3_max)

end Erdos561
