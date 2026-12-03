module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure linear arithmetic helper translating `fitBdry_tau11_S11_red` into subtraction-free `ℕ`
disjunctions so `linarith` closes in milliseconds. -/
private lemma s11_no_sub {w_star b_star x2 y2 tau11 : ℕ}
    (hx2_le : x2 ≤ 2 * w_star + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11))) :
    x2 ≤ tau11 + 1 ∨
    (tau11 + 2 ≤ x2 ∧ 3 * y2 + 2 * x2 ≤ 2 * w_star + b_star + 3 + 2 * tau11) ∨
    (b_star + tau11 + 2 ≤ x2 ∧ 3 * y2 + x2 ≤ 2 * w_star + 2 + tau11) := by
  by_cases h1 : x2 ≤ tau11 + 1
  · exact Or.inl h1
  · rcases hS11 with hle | hy
    · exact Or.inl (by omega)
    · by_cases h2 : x2 ≤ b_star + tau11 + 1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private lemma nat_sub_one_le {a b : ℕ} (ha : 1 ≤ a) (h : b < 2 * (a - 1)) : b + 2 < 2 * a := by omega
private lemma nat_two_sub_one {a c : ℕ} (ha : 1 ≤ a) (h : 2 * (a - 1) ≤ c) : 2 * a ≤ c + 2 := by omega
private lemma nat_hf_no_sub {L s t x2 y2 Y4 : ℕ} (hs : 1 ≤ s) (hx2 : 1 ≤ x2)
    (h : L < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1) + Y4) :
    L + 3 < (s + t) + (s + y2) + (x2 + y2) + Y4 := by omega

private lemma nat_acc1_case1 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by omega

private lemma nat_acc3_case1 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega

private lemma nat_acc3_case2 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s)
    (h : s + t - 1 + 2 * y2 + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega

/-- Pure linear arithmetic core for Subcase 1 when `M_bad = {3}`, `T₄ = ∅`, `1 ≤ x₂`, `b* < 2*(s-1)`,
and `f 2 ≤ s + y₂ - 1 - w*`. -/
private lemma sub1_Mbad3_empty_arith
    (w_star b_star s t x2 y2 B e0 z2 z3 tau11 Etri ktri : ℕ)
    (hb4 : 4 ≤ b_star) (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hfit : 2 * s + x2 ≤ 2 * w_star + 1)
    (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hw_x2y2 : w_star + 2 ≤ x2 + y2)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + B + 3 * w_star < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1)) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hs_le_w : s ≤ w_star := by linarith
  have hb_lt' : b_star + 2 < 2 * s := nat_sub_one_le hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub_one hs_pos)
  have hf' : e0 + 2 * z2 + z3 + B + 3 * w_star + 3 < (s + t) + (s + y2) + (x2 + y2) := by
    have := nat_hf_no_sub (Y4 := 0) hs_pos hx2_pos (by simpa using hf); linarith
  have hS11' := s11_no_sub (by linarith) hS11
  clear hS11 hktri_or hb_lt hf
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1
    have hacc1' : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + 0 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2) := by
      simpa using hacc1
    obtain ⟨h1, h1'⟩ := nat_acc1_case1 hs_pos hsZ hacc1'
    clear hacc1 hacc1' hacc3 hsZ
    rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have hacc3' : s + t - 1 + 2 * y2 + 0 + ktri ≤ 2 * w_star + 1 + e0 + z2 := by simpa using hacc3
    have h3 := nat_acc3_case2 hs_pos hacc3'
    clear hacc1 hacc3 hacc3' hsZ hmin
    linarith

/-- Pure linear arithmetic core for Subcase 1 when `M_bad = {3}`, `|T₄| ≥ 2` (`2*(w* + 1 - s) ≤ T4c`). -/
private lemma sub1_Mbad3_ge2_arith
    (w_star b_star s t x2 y2 B e0 z2 z3 ktri S4 Z4 Y4 T4c : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s)
    (hfit : 2 * s + x2 ≤ 2 * w_star + 1)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4c_ge : 2 * (w_star + 1 - s) ≤ T4c)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + T4c < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1) + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hs_le_w : s ≤ w_star := by linarith
  have hT4c' : 2 * w_star + 2 ≤ T4c + 2 * s := by
    have : w_star + 1 - s + s = w_star + 1 := Nat.sub_add_cancel (by linarith)
    linarith
  have hf' : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 3 + T4c < (s + t) + (s + y2) + (x2 + y2) + Y4 := by
    have := nat_hf_no_sub hs_pos hx2_pos hf; linarith
  clear hT4c_ge hf
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc3
    obtain ⟨h3a, h3b'⟩ := nat_acc3_case1 hs_pos hsZ hacc3
    clear hacc3 hsZ
    by_cases hz : z2 ≤ s + y2
    · linarith
    · linarith
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_acc3_case2 hs_pos hacc3
    clear hacc3 hsZ hmin
    linarith

/-- Pure linear arithmetic core for Subcase 1 when `M_bad = {3}`, `|T₄| = 1`
(`T4c = w* + 1 - s`, `5 * Y4 ≤ 2 * w* + 1 + b*`). -/
private lemma sub1_Mbad3_eq1_arith
    (w_star b_star s t x2 y2 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c : ℕ)
    (hb4 : 4 ≤ b_star) (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hfit : 2 * s + x2 ≤ 2 * w_star + 1)
    (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hw_x2y2 : w_star + 2 ≤ x2 + y2)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hY4_q4 : 5 * Y4 ≤ 2 * w_star + 1 + b_star)
    (hT4c_eq : T4c = w_star + 1 - s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + T4c < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1) + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hs_le_w : s ≤ w_star := by linarith
  have hb_lt' : b_star + 2 < 2 * s := nat_sub_one_le hs_pos hb_lt
  have hT4c' : T4c + s = w_star + 1 := by
    rw [hT4c_eq]; exact Nat.sub_add_cancel (by linarith)
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub_one hs_pos)
  have hf' : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 3 + T4c < (s + t) + (s + y2) + (x2 + y2) + Y4 := by
    have := nat_hf_no_sub hs_pos hx2_pos hf; linarith
  have hS11' := s11_no_sub (by linarith) hS11
  clear hS11 hktri_or hb_lt hf hT4c_eq
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_acc1_case1 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_acc3_case1 hs_pos hsZ hacc3
    clear hacc1 hacc3 hsZ
    rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_acc3_case2 hs_pos hacc3
    clear hacc1 hacc3 hsZ hmin
    linarith

/-- Closes Subcase 1 (`hnoRedFB, 4 ≤ b*, ∀ V ∈ Icc 2 D, y_V ≤ q_V`) whenever `M_bad = {3}`
and `layerW ctx.F 2` is single-slice dominated (`f 2 ≤ s + y₂ - 1 - w*`). -/
lemma fitBdry_sub1_Mbad3_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_gt : w.w_star + 1 ≤ w.b'.length)
    (hb4 : 4 ≤ w.b_star)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy_le_q : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V)
    (hf2_ss : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1))
    (hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (hf3_gt : ctx.Δ + (countGe w.b' 3 - (w.w_star + 1 - w.a'.length)) < layerW ctx.F 3)
    (h4_ss : ∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hB2 : 2 ≤ ctx.Bonus := fitBdry_two_le_Bonus_of_bstar_pos ctx htop w (by omega)
  have h3b : 3 * w.b_star ≤ 2 * w.w_star := by
    have h1 := htop.hbdry3 w.K_star w.hK
    have h2 := (ctx.hcomp w.K_star w.hK).hge
    dsimp only [TrappedWitness.b_star, TrappedWitness.w_star] at h1 ⊢; omega
  have hy2_q2 : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 1 + w.b_star := by
    have h1 := hy_le_q 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have h2 := Nat.mul_div_le (2 * w.w_star + 1 + w.b_star) 3
    dsimp only [gap2Q] at h1; omega
  have hx2_le_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
    have := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2); omega
  have hx2_le_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide : 1 ≤ 2)
  have hfit : 2 * w.a'.length + countGe w.a' 2 ≤ 2 * w.w_star + 1 := by omega
  have hw_x2y2 : w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' 2 := by omega
  have hx2_pos : 1 ≤ countGe w.a' 2 := by omega
  by_cases hb_ge : 2 * (w.a'.length - 1) ≤ w.b_star
  · exact fitBdry_t_gt_w_B0_close ctx htop w hfitA hx2_pos hnoRedFB hf2_ss hf3_le h4_ss (by omega)
  · push Not at hb_ge
    by_contra hnotGoal
    change ¬ ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard) at hnotGoal
    push Not at hnotGoal
    let T₄ := (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
    have hT4_sub : T₄ ⊆ Finset.Icc 4 ctx.D := Finset.filter_subset ..
    obtain ⟨Z, Z₃, z, E_tri, hZ3_sub, hz3_eq, hH₀_deg, hZ_ge2, hz2_eq, he_peel, h2tau,
      hEtri_sub, hEtri_spec, htau_le_z, hhit_le_z⟩ :=
      peel_deg_gt_1_layers_z2_tri (by omega : 3 ≤ ctx.D) ctx.H ctx.hdegH
    have hx2_le_z2 : countGe w.a' 2 ≤ Z.card := fitBdry_x2_le_Z_card w hb_notfit Z hH₀_deg
    have hS11 := fitBdry_tau11_S11_red w hx2_pos (by omega)
    have hT_ins : insert 2 T₄ ⊆ Finset.Icc 2 ctx.D := by
      intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh4
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · have := Finset.mem_Icc.mp (hT4_sub hh4); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have h2_not_T4 : 2 ∉ T₄ := fun h => by have := (Finset.mem_Icc.mp (hT4_sub h)).1; omega
    obtain ⟨k_tri, hktri_or, _, hacc1_raw, _, hacc3_raw⟩ :=
      fitBdry_blue_accounting_noBstar_tri w hb_notfit hb_ge Z Z₃ z E_tri hZ3_sub hH₀_deg hZ_ge2
        hEtri_sub hEtri_spec hhit_le_z (insert 2 T₄) hT_ins ht_gt
    rw [Finset.sum_insert h2_not_T4] at hacc1_raw hacc3_raw
    have hmin2 : min (z 2) (Z.card - min (w.a'.length - 1) Z.card) = Z.card - min (w.a'.length - 1) Z.card := by
      rw [hz2_eq]; exact min_eq_right (Nat.sub_le ..)
    rw [hmin2] at hacc1_raw hacc3_raw
    set S4 := ∑ h ∈ T₄, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))
    set Z4 := ∑ h ∈ T₄, z h
    set U4 := ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h
    set Y4 := ∑ h ∈ T₄, countGe w.b' h
    set c := w.w_star + 1 - w.a'.length
    have hY4_le : Y4 ≤ S4 + Z4 := by
      calc Y4 = ∑ h ∈ T₄, countGe w.b' h := rfl
        _ ≤ ∑ h ∈ T₄, ((countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card)) + z h) :=
              Finset.sum_le_sum (fun h _ => by have := min_le_left (z h) (Z.card - min (w.a'.length - 1) Z.card); omega)
        _ = S4 + Z4 := Finset.sum_add_distrib
    have hW1 := fitBdry_k0_W1_le w hk0
    have hsum_T4 : (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c ≤ T₄.card * ctx.Δ + Y4 := by
      have hper : ∀ h ∈ T₄, layerW ctx.F h + c ≤ ctx.Δ + countGe w.b' h := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhI, hnotZO⟩
        have hss := h4_ss h hhI hnotZO
        dsimp only [c]; omega
      calc (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c
          = ∑ h ∈ T₄, (layerW ctx.F h + c) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ h ∈ T₄, (ctx.Δ + countGe w.b' h) := Finset.sum_le_sum hper
        _ = T₄.card * ctx.Δ + Y4 := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_U4 : ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤
        (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + U4 := by
      have hper : ∀ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤ ctx.Δ + z h := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotT⟩
        have hZO : IsZOCovered ctx h := by
          by_contra hnotZO; exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO⟩)
        rcases hZO with ⟨α, β, hsum, hzo, hle⟩
        have hh2 : h ∈ Finset.Icc 2 ctx.D :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩
        exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh2 α β hsum hzo) _)
      calc ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, (ctx.Δ + z h) := Finset.sum_le_sum hper
        _ = (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + U4 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsplit_4 : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h =
        (∑ h ∈ T₄, layerW ctx.F h) + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h := by
      have := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hT4_sub; omega
    have hcard_4 : T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D - 3 := by
      have := Finset.card_sdiff_add_card_eq_card hT4_sub; rw [Nat.card_Icc] at this; omega
    have hsplit_1 : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
      have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      omega
    have hD_mul : ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ =
        ctx.D * ctx.Δ := by
      have : 3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D := by omega
      calc ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ
          = (3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have hpeel_split : (deleteVertsEdges ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + U4 =
        ctx.H.edgeSet.ncard := by
      have h1 : Finset.Icc 2 ctx.D = insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : ∑ h ∈ Finset.Icc 2 ctx.D, z h = z 2 + z 3 + ∑ h ∈ Finset.Icc 4 ctx.D, z h := by
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
      have h3 : ∑ h ∈ Finset.Icc 4 ctx.D, z h = Z4 + U4 := by
        have := Finset.sum_sdiff (f := z) hT4_sub; omega
      omega
    have hBonus : ctx.need + ctx.Bonus = ctx.E_const := by
      have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    have hf_ineq : (deleteVertsEdges ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + ctx.Bonus +
        3 * w.w_star + T₄.card * c <
        (w.a'.length + w.b'.length - 1) + (w.a'.length + countGe w.b' 2 - 1) +
        (countGe w.a' 2 + countGe w.b' 2 - 1) + Y4 := by
      have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
      have hf1 : layerW ctx.F 1 + w.w_star ≤ ctx.Δ + (w.a'.length + w.b'.length - 1) := by omega
      linarith
    have hacc1_eq : 2 * (w.a'.length + w.b'.length - 1) +
        (countGe w.b' 2 - (Z.card - min (w.a'.length - 1) Z.card)) + S4 + 2 * k_tri ≤
        2 * w.w_star + 1 + 2 * ((deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card) := by linarith
    have hacc3_eq : w.a'.length + w.b'.length - 1 +
        2 * (countGe w.b' 2 - (Z.card - min (w.a'.length - 1) Z.card)) + S4 + k_tri ≤
        2 * w.w_star + 1 + (deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card := by linarith
    rw [hz3_eq] at hktri_or
    rcases Nat.eq_zero_or_pos T₄.card with hT0 | hTpos
    · have hT4_emp : T₄ = ∅ := Finset.card_eq_zero.mp hT0
      have hS4_0 : S4 = 0 := by simp [S4, hT4_emp]
      have hZ4_0 : Z4 = 0 := by simp [Z4, hT4_emp]
      have hY4_0 : Y4 = 0 := by simp [Y4, hT4_emp]
      simp only [hS4_0, hZ4_0, hY4_0, hT0, zero_mul, add_zero] at hf_ineq hacc1_eq hacc3_eq
      exact sub1_Mbad3_empty_arith w.w_star w.b_star w.a'.length w.b'.length
        (countGe w.a' 2) (countGe w.b' 2) ctx.Bonus (deleteVertsEdges ctx.H Z).edgeSet.ncard
        Z.card (z 3) (tauAB ctx.H 1 1) E_tri.card k_tri
        hb4 h3b hB2 hx2_pos hx2_le_s hfit hb_ge hy2_q2 hw_x2y2 hS11 h2tau hktri_or hx2_le_z2
        hacc1_eq hacc3_eq hf_ineq
    · by_cases hT1 : T₄.card = 1
      · obtain ⟨h_only, hT4_s⟩ := Finset.card_eq_one.mp hT1
        have hh_only4 : 4 ≤ h_only := (Finset.mem_Icc.mp (hT4_sub (hT4_s ▸ Finset.mem_singleton_self h_only))).1
        have hY4_q4 : 5 * Y4 ≤ 2 * w.w_star + 1 + w.b_star := by
          have hYeq : Y4 = countGe w.b' h_only := by simp [Y4, hT4_s]
          have hant : countGe w.b' h_only ≤ countGe w.b' 4 := countGe_antitone_nat w.b' hh_only4
          have hq4 := hy_le_q 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
          have hmul := Nat.mul_div_le (2 * w.w_star + 1 + w.b_star) 5
          dsimp only [gap2Q] at hq4; omega
        exact sub1_Mbad3_eq1_arith w.w_star w.b_star w.a'.length w.b'.length
          (countGe w.a' 2) (countGe w.b' 2) ctx.Bonus (deleteVertsEdges ctx.H Z).edgeSet.ncard
          Z.card (z 3) (tauAB ctx.H 1 1) E_tri.card k_tri S4 Z4 Y4 (T₄.card * c)
          hb4 h3b hB2 hx2_pos hx2_le_s hfit hb_ge hy2_q2 hw_x2y2 hY4_le hY4_q4
          (by rw [hT1, one_mul]) hS11 h2tau hktri_or hx2_le_z2 hacc1_eq hacc3_eq hf_ineq
      · have hT2 : 2 ≤ T₄.card := by omega
        have hT4c_ge : 2 * (w.w_star + 1 - w.a'.length) ≤ T₄.card * c := Nat.mul_le_mul_right c hT2
        exact sub1_Mbad3_ge2_arith w.w_star w.b_star w.a'.length w.b'.length
          (countGe w.a' 2) (countGe w.b' 2) ctx.Bonus (deleteVertsEdges ctx.H Z).edgeSet.ncard
          Z.card (z 3) k_tri S4 Z4 Y4 (T₄.card * c)
          h3b hB2 hx2_pos hx2_le_s hfit hy2_q2 hY4_le hT4c_ge hx2_le_z2 hacc3_eq hf_ineq

end Erdos561
