module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArithA

public section

namespace Erdos561

private lemma nat_log2_le_pow {M k : ℕ} (hk1 : 1 ≤ k) (hM : M < 2 ^ k) : Nat.log 2 M + 1 ≤ k := by
  by_cases hM0 : M = 0
  · subst hM0; simp [hk1]
  · have hlt : Nat.log 2 M < k := (Nat.log_lt_iff_lt_pow (by norm_num) hM0).mpr hM
    omega

private lemma nat_log2_add2_lin_2w {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 2 * w) :
    16 * (Nat.log 2 M + 2) ≤ w + 125 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases h7 : 7 ≤ Nat.log 2 M
  · have hpow := Nat.pow_log_le_self 2 hM0
    have haux : ∀ k, 7 ≤ k → 32 * (k + 2) ≤ 2 ^ k + 250 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2n : 128 ≤ 2 ^ n := by
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [pow_succ]; omega
    have h1 := haux (Nat.log 2 M) h7
    omega
  · omega

set_option maxHeartbeats 350000 in
private lemma bRB_A_notT_core {w b bR bB GR GB Gs x y T bon dR dB cT : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx : 2 * w + 2 + b ≤ dR * x) (hx_le : x ≤ w) (hy : dB * y ≤ 2 * w + 1 + b)
    (hT : 3 * (T + w + Gs + bon + w) ≤ 3 * (x + y) + cT + (2 * w + 1 + b))
    (hcase : (dR = 3 ∧ dB = 4 ∧ cT = 0) ∨ (dR = 3 ∧ dB = 5 ∧ cT = 6 ∧ 2 ≤ y) ∨
      (dR = 6 ∧ dB = 3 ∧ cT = 6 ∧ 3 * b + 2 ≤ 2 * w ∧ 3 ≤ w))
    (hR : BRBFailLin w bR dR x y GR GB T) (hB : BRBFailLin w bB dB y x GB GR T) : False := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
    rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
    rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
    linarith
  · have hbon := hbon2 (by omega)
    have hG' : b ≤ 6 * (GR + GB) + 1 := hG.resolve_left hb0
    have hGs' : b ≤ 6 * Gs + 1 := hGs.resolve_left hb0
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;>
    rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
    rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
    linarith

/-- Regime I (`u_t = 2, v_t = 3`, `sl = 1`, `y_t ≤ q_3`). -/
lemma trig_A_notT_reg1_v3_arith {w b bR bB GR GB Gs x y bon : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx_gt : (2 * w + 1 + b) / 3 < x) (hx_le : x ≤ w) (hy_lo : 2 ≤ y) (hy_hi : y ≤ (2 * w + 1 + b) / 4) :
    let tgt := (x + y - 1 - w) + 1 - (w + Gs - (2 * w + 1 + b) / 3) - bon
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 4 < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 4 - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · right
    have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
    have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
    have hx_lin : 2 * w + 2 + b ≤ 3 * x := by omega
    have hy_lin : 4 * y ≤ 2 * w + 1 + b := by linarith only [hy_hi, h4q]
    have hT_lin : 3 * (tgt + w + Gs + bon + w) ≤ 3 * (x + y) + 0 + (2 * w + 1 + b) := by
      have h1 : tgt + (w + Gs - (2 * w + 1 + b) / 3) + bon ≤ (x + y - 1 - w) + 1 := by
        dsimp only [tgt] at ht0 ⊢; clear hy_hi h4q h3q hx_lin hy_lin hG hGs hbRB; omega
      have h2 : w + Gs ≤ (w + Gs - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
      have h3 : (x + y - 1 - w) + 1 + w ≤ x + y := by
        clear hy_hi h4q h3q hx_lin hy_lin hG hGs hbRB h1 h2; dsimp only [tgt] at ht0; omega
      linarith only [h1, h2, h3, h3q]
    refine smart_div_bRB_choice (by norm_num) (by norm_num)
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by omega) (by omega) (fun hR hB =>
        bRB_A_notT_core (by linarith only [h3b]) hbRB hG hGs hbon1 hbon2 hx_lin hx_le hy_lin hT_lin
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 4) hB))

/-- Regime I (`u_t = 2, v_t = 4`, `sl = 3`, `y_t ≤ q_4`). -/
lemma trig_A_notT_reg1_v4_arith {w b bR bB GR GB Gs x y bon : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx_gt : (2 * w + 1 + b) / 3 < x) (hx_le : x ≤ w) (hy_lo : 2 ≤ y) (hy_hi : y ≤ (2 * w + 1 + b) / 5) :
    let tgt := (x + y - 1 - w) + 3 - (w + Gs - (2 * w + 1 + b) / 3) - bon
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 5 < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 5 - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · right
    have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
    have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
    have hx_lin : 2 * w + 2 + b ≤ 3 * x := by omega
    have hy_lin : 5 * y ≤ 2 * w + 1 + b := by linarith only [hy_hi, h5q]
    have hT_lin : 3 * (tgt + w + Gs + bon + w) ≤ 3 * (x + y) + 6 + (2 * w + 1 + b) := by
      have h1 : tgt + (w + Gs - (2 * w + 1 + b) / 3) + bon ≤ (x + y - 1 - w) + 3 := by
        dsimp only [tgt] at ht0 ⊢; clear hy_hi h5q h3q hx_lin hy_lin hG hGs hbRB; omega
      have h2 : w + Gs ≤ (w + Gs - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
      by_cases hxy : w + 1 ≤ x + y
      · have h3 : (x + y - 1 - w) + w + 1 = x + y := by omega
        linarith only [h1, h2, h3, h3q]
      · have hE0 : x + y - 1 - w = 0 := by omega
        rw [hE0] at h1
        have h4 : 4 ≤ w := by
          have : 10 ≤ 2 * w + 1 + b := by linarith only [hy_lo, hy_lin]
          omega
        by_cases hb0 : b = 0
        · subst hb0
          have : tgt = 0 := by dsimp only [tgt]; omega
          exact absurd this ht0
        · have hbon := hbon2 (by omega)
          have : tgt = 0 := by dsimp only [tgt]; omega
          exact absurd this ht0
    refine smart_div_bRB_choice (by norm_num) (by norm_num)
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by omega) (by omega) (fun hR hB =>
        bRB_A_notT_core (by linarith only [h3b]) hbRB hG hGs hbon1 hbon2 hx_lin hx_le hy_lin hT_lin
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, hy_lo⟩))
          (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB))

/-- Regime I (`u_t = 2, 5 ≤ v_t`, `y_t ≤ q_{v_t}`, `t = 0` Red only):
`(q_{v_t} - 1) + (Nat.log 2 v_t + 1) ≤ (w + Gt - q_2) + (w + Gs - q_2) + bon`. -/
lemma trig_A_notT_reg1_vge5_arith {w b Gt Gs v_t bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hv5 : 5 ≤ v_t) (hv2w : v_t ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hqv2 : 2 ≤ (2 * w + 1 + b) / (v_t + 1)) :
    ((2 * w + 1 + b) / (v_t + 1) - 1) + (Nat.log 2 v_t + 1) ≤
      (w + Gt - (2 * w + 1 + b) / 3) + (w + Gs - (2 * w + 1 + b) / 3) + bon := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hqv_mul : 2 * (v_t + 1) ≤ 2 * w + 1 + b := by
    have := Nat.mul_div_le (2 * w + 1 + b) (v_t + 1); nlinarith
  have hG : b = 0 ∨ (b ≤ 6 * Gt + 1 ∧ b ≤ 6 * Gs + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hGs.resolve_left hb0, hbon2 (by omega)⟩
  by_cases h8 : v_t < 8
  · have hl : Nat.log 2 v_t + 1 ≤ 3 := nat_log2_le_pow (by norm_num) (by omega)
    have hq6 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v_t + 1) (by norm_num)
    have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
    rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
  · by_cases h16 : v_t < 16
    · have hl : Nat.log 2 v_t + 1 ≤ 4 := nat_log2_le_pow (by norm_num) (by omega)
      have hq9 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ v_t + 1) (by norm_num)
      have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
      rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
    · by_cases h32 : v_t < 32
      · have hl : Nat.log 2 v_t + 1 ≤ 5 := nat_log2_le_pow (by norm_num) (by omega)
        have hq17 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ v_t + 1) (by norm_num)
        have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
      · have hl := nat_log2_add2_lin_2w hw3 hv2w
        have hq33 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 33 ≤ v_t + 1) (by norm_num)
        have h33q : 33 * ((2 * w + 1 + b) / 33) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 33
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega

/-- Regime II (`3 ≤ u_t, 3 ≤ v_t, ¬ (u_t = 3 ∧ v_t = 3), y_t ≤ q_{v_t}`, `t = 0` Red only):
`(q_{v_t} - 1) + (Nat.log 2 M + 2) ≤ (w + Gt - q_{u_t}) + (w + Gs - q_2) + bon` whenever `hskipA` holds. -/
lemma trig_A_notT_reg2_arith {w b Gt Gs u_t v_t bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hu3 : 3 ≤ u_t) (hv3 : 3 ≤ v_t) (hne33 : ¬ (u_t = 3 ∧ v_t = 3))
    (hM_hi : u_t + v_t - 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hskip : (w - (2 * w + 1 + b) / (u_t + 1)) + bon < (2 * w + 1 + b) / (v_t + 1) - 1) :
    ((2 * w + 1 + b) / (v_t + 1) - 1) + (Nat.log 2 (u_t + v_t - 2) + 2) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w + Gs - (2 * w + 1 + b) / 3) + bon := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hG : b = 0 ∨ (b ≤ 6 * Gt + 1 ∧ b ≤ 6 * Gs + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hGs.resolve_left hb0, hbon2 (by omega)⟩
  set M := u_t + v_t - 2
  have hlog : ∀ k, 1 ≤ k → M < 2 ^ k → Nat.log 2 M + 2 ≤ k + 1 := fun k hk hlt => by
    have := nat_log2_le_pow hk hlt; omega
  have hq_case : ((2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 5 ∧
      (2 * w + 1 + b) / (v_t + 1) ≤ (2 * w + 1 + b) / 4) ∨
      ((2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 4 ∧
      (2 * w + 1 + b) / (v_t + 1) ≤ (2 * w + 1 + b) / 5) := by
    by_cases hu4 : 4 ≤ u_t
    · exact Or.inl ⟨Nat.div_le_div_left (by omega) (by norm_num),
        Nat.div_le_div_left (by omega) (by norm_num)⟩
    · have hv4 : 4 ≤ v_t := by omega
      exact Or.inr ⟨Nat.div_le_div_left (by omega) (by norm_num),
        Nat.div_le_div_left (by omega) (by norm_num)⟩
  have hlin := nat_log2_add2_lin_2w hw3 (show M ≤ 2 * w from hM_hi)
  change ((2 * w + 1 + b) / (v_t + 1) - 1) + (Nat.log 2 M + 2) ≤ _
  by_cases h8 : M < 8
  · have hl := hlog 3 (by norm_num) h8
    rcases hq_case with ⟨hqu, hqv⟩ | ⟨hqu, hqv⟩ <;> rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
  · by_cases h16 : M < 16
    · have hl := hlog 4 (by norm_num) h16
      rcases hq_case with ⟨hqu, hqv⟩ | ⟨hqu, hqv⟩ <;> rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
    · by_cases h32 : M < 32
      · have hl := hlog 5 (by norm_num) h32
        rcases hq_case with ⟨hqu, hqv⟩ | ⟨hqu, hqv⟩ <;> rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
      · have hq17_case : (2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 18 ∨
            (2 * w + 1 + b) / (v_t + 1) ≤ (2 * w + 1 + b) / 18 := by
          by_cases hu17 : 17 ≤ u_t
          · exact Or.inl (Nat.div_le_div_left (by omega) (by norm_num))
          · exact Or.inr (Nat.div_le_div_left (by omega) (by norm_num))
        have h18q : 18 * ((2 * w + 1 + b) / 18) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 18
        by_cases h64 : M < 64
        · have hl := hlog 6 (by norm_num) h64
          rcases hq17_case with hqu | hqv <;>
          rcases hq_case with ⟨hqu', hqv'⟩ | ⟨hqu', hqv'⟩ <;>
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
        · rcases hq17_case with hqu | hqv <;>
          rcases hq_case with ⟨hqu', hqv'⟩ | ⟨hqu', hqv'⟩ <;>
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega

/-- Regime III (`u_t = 5, v_t = 2`, `sl = 3`, `y_t ≤ q_2`). -/
lemma trig_A_notT_reg3_u5_arith {w b bR bB GR GB Gs x y bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx_gt : (2 * w + 1 + b) / 6 < x) (hx_le : x ≤ w) (hy_lo : 2 ≤ y) (hy_hi : y ≤ (2 * w + 1 + b) / 3) :
    let tgt := (x + y - 1 - w) + 3 - (w + Gs - (2 * w + 1 + b) / 3) - bon
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 6 < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 6 - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 3 < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 3 - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · by_cases hxy : x + y ≤ w
    · right; left
      refine ⟨0, by omega, by omega, ?_, ?_⟩
      · simp only [Nat.sub_zero]
        have hle : (2 * w + 1 + bR) / 6 ≤ (2 * w + 1 + b) / 6 := Nat.div_le_div_right (by omega)
        omega
      · simp only [Nat.sub_zero]
        have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
        have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
        dsimp only [tgt]; omega
    · right
      have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
      have hx_lin : 2 * w + 2 + b ≤ 6 * x := by omega
      have hy_lin : 3 * y ≤ 2 * w + 1 + b := by linarith only [hy_hi, h3q]
      have hT_lin : 3 * (tgt + w + Gs + bon + w) ≤ 3 * (x + y) + 6 + (2 * w + 1 + b) := by
        have h1 : tgt + (w + Gs - (2 * w + 1 + b) / 3) + bon ≤ (x + y - 1 - w) + 3 := by
          dsimp only [tgt] at ht0 ⊢; clear hy_hi h3q hx_lin hy_lin hG hGs hbRB; omega
        have h2 : w + Gs ≤ (w + Gs - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
        have h3 : (x + y - 1 - w) + w + 1 = x + y := by omega
        linarith only [h1, h2, h3, h3q]
      refine smart_div_bRB_choice (by norm_num) (by norm_num)
        (by linarith only [hbRB, h3b2, Nat.zero_le bR, Nat.zero_le bB])
        (by linarith only [hbRB, h3b2, Nat.zero_le bR, Nat.zero_le bB])
        (by omega) (by omega) (fun hR hB =>
          bRB_A_notT_core (by omega) hbRB hG hGs hbon1 hbon2 hx_lin hx_le hy_lin hT_lin
            (Or.inr (Or.inr ⟨rfl, rfl, rfl, h3b2, hw3⟩))
            (brbFail_to_lin (Nat.mul_div_le _ 6) hR) (brbFail_to_lin (Nat.mul_div_le _ 3) hB))

/-- Regime III (`6 ≤ u_t, v_t = 2, y_t ≤ q_2`, `t = 0` Red only):
`(q_2 - 1) + (Nat.log 2 u_t + 1) ≤ (w + Gt - q_{u_t}) + (w + Gs - q_2) + bon`. -/
lemma trig_A_notT_reg3_uge6_arith {w b Gt Gs u_t bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hu6 : 6 ≤ u_t) (hu2w : u_t + 3 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    ((2 * w + 1 + b) / 3 - 1) + (Nat.log 2 u_t + 1) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w + Gs - (2 * w + 1 + b) / 3) + bon := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hG : b = 0 ∨ (b ≤ 6 * Gt + 1 ∧ b ≤ 6 * Gs + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hGs.resolve_left hb0, hbon2 (by omega)⟩
  by_cases h8 : u_t < 8
  · have hl : Nat.log 2 u_t + 1 ≤ 3 := nat_log2_le_pow (by norm_num) (by omega)
    have hq7 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u_t + 1) (by norm_num)
    have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
    rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
  · by_cases h16 : u_t < 16
    · have hl : Nat.log 2 u_t + 1 ≤ 4 := nat_log2_le_pow (by norm_num) (by omega)
      have hq9 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ u_t + 1) (by norm_num)
      have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
      rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
    · by_cases h32 : u_t < 32
      · have hl : Nat.log 2 u_t + 1 ≤ 5 := nat_log2_le_pow (by norm_num) (by omega)
        have hq17 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ u_t + 1) (by norm_num)
        have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
      · have hl := nat_log2_add2_lin_2w hw3 (by omega : u_t ≤ 2 * w)
        have hq33 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 33 ≤ u_t + 1) (by norm_num)
        have h33q : 33 * ((2 * w + 1 + b) / 33) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 33
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega

/-- `v_t = 2, 3 ≤ u_t, z* ∈ S_rest K_max` (`S* = w + Gs - q_4`, works even for Double-Triggered `E_t ≤ w - 1`!):
`(w - 1) + sl(u_t) ≤ (w + Gt - q_{u_t}) + (w + Gs - q_4) + bon`. -/
lemma trig_A_notT_vt2_Srest_arith {w b Gt Gs u_t bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hu3 : 3 ≤ u_t) (hu2w : u_t + 3 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    (w - 1) + (if u_t = 3 then 1 else Nat.log 2 u_t + 1) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w + Gs - (2 * w + 1 + b) / 5) + bon := by
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hG : b = 0 ∨ (b ≤ 6 * Gt + 1 ∧ b ≤ 6 * Gs + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hGs.resolve_left hb0, hbon2 (by omega)⟩
  by_cases hu3eq : u_t = 3
  · rw [if_pos hu3eq, hu3eq]
    rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
  · rw [if_neg hu3eq]
    have hu4 : 4 ≤ u_t := by omega
    by_cases h8 : u_t < 8
    · have hl : Nat.log 2 u_t + 1 ≤ 3 := nat_log2_le_pow (by norm_num) (by omega)
      have hq5 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u_t + 1) (by norm_num)
      rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
    · by_cases h16 : u_t < 16
      · have hl : Nat.log 2 u_t + 1 ≤ 4 := nat_log2_le_pow (by norm_num) (by omega)
        have hq9 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ u_t + 1) (by norm_num)
        have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
      · by_cases h32 : u_t < 32
        · have hl : Nat.log 2 u_t + 1 ≤ 5 := nat_log2_le_pow (by norm_num) (by omega)
          have hq17 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ u_t + 1) (by norm_num)
          have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
        · have hl := nat_log2_add2_lin_2w hw3 (by omega : u_t ≤ 2 * w)
          have hq33 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 33 ≤ u_t + 1) (by norm_num)
          have h33q : 33 * ((2 * w + 1 + b) / 33) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 33
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega

private lemma s2b_lin {w q2 qhr Eh Et Es : ℕ} (hEt : Es + 1 ≤ Et) :
    w + Eh + Es + 2 ≤ ((w - q2) + (Eh + 1 - qhr) - (Et - Es - 1)) + q2 + qhr + Et := by
  have h1 : (w - q2) + (Eh + 1 - qhr) ≤ ((w - q2) + (Eh + 1 - qhr) - (Et - Es - 1)) + (Et - Es - 1) := le_tsub_add
  have h2 : Eh + 1 ≤ (Eh + 1 - qhr) + qhr := le_tsub_add
  have h3 : (Et - Es - 1) + Es + 1 ≤ Et := by omega
  have h4 : w ≤ (w - q2) + q2 := le_tsub_add
  linarith only [h1, h2, h3, h4]

private lemma s3b_lin {w qut qhr Eh Et Es : ℕ} :
    w + Es + Eh + 3 ≤ ((w - qut) + Es + Eh + 3 - Et - qhr) + qut + Et + qhr := by
  have h1 : (w - qut) + Es + Eh + 3 - Et ≤ ((w - qut) + Es + Eh + 3 - Et - qhr) + qhr := le_tsub_add
  have h2 : (w - qut) + Es + Eh + 3 ≤ ((w - qut) + Es + Eh + 3 - Et) + Et := le_tsub_add
  have h3 : w ≤ (w - qut) + qut := le_tsub_add
  linarith only [h1, h2, h3]

private lemma smid_lin {w Gs q2 Es E : ℕ} : Es + w + Gs ≤ (Es + (w + Gs - q2) - E) + q2 + E := by
  have h1 : Es + (w + Gs - q2) ≤ (Es + (w + Gs - q2) - E) + E := le_tsub_add
  have h2 : w + Gs ≤ (w + Gs - q2) + q2 := le_tsub_add
  linarith only [h1, h2]

private lemma u34_S23_core {w b Gt Gs Q2 Qut Qhr Et Eh Es bon St S2a S2b S3b Smid dU dH sl : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h3q_hi : 2 * w + 1 + b ≤ 3 * Q2 + 2)
    (hdU : dU * Qut ≤ 2 * w + 1 + b) (hdH : dH * Qhr ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ Q2) (hEh : Eh ≤ Et) (hEs_lt : Es + w + 1 ≤ Eh + Q2)
    (hSt : w + Gt ≤ St + Qut) (hSm : Es + w + Gs ≤ Smid + Q2 + Eh)
    (h2a : w ≤ S2a + Q2) (h2b : w + Eh + Es + 2 ≤ S2b + Q2 + Qhr + Et)
    (h3b : w + Es + Eh + 3 ≤ S3b + Qut + Et + Qhr)
    (hd_case : (dU = 4 ∧ dH = 6 ∧ sl = 1) ∨ (dU = 5 ∧ dH = 7 ∧ sl = 3)) :
    Es + sl ≤ St + min S2a S2b + min S2a S3b + Smid + bon := by
  rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rw [h2, h3] <;>
  rcases hd_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  by_cases hb0 : b = 0
  all_goals
    try subst hb0
    try (have := hGt.resolve_left hb0; have := hGs.resolve_left hb0; have := hbon2 (by omega))
    linarith

/-- `u_t ∈ {3, 4}, v_t = 2, y_t ≤ q_2, z₁ = z_r + w, h_rem` with `V_h = 1`:
`t = 0` Red + `S2 + S3 + Smid + bon` closes with ZERO `bRB`! -/
lemma trig_A_notT_u34_S23_arith {w b Gt Gs u_t Et Eh Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hodd : b % 2 = 1 → 3 * b + 3 ≤ 2 * w)
    (hu_case : u_t = 3 ∨ u_t = 4)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ (2 * w + 1 + b) / 3 - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh)
    (_hEs_gt : (w - (2 * w + 1 + b) / (u_t + 1)) + bon < Es) :
    let q2 := (2 * w + 1 + b) / 3
    let qut := (2 * w + 1 + b) / (u_t + 1)
    let qhr := (2 * w + 1 + b) / (u_t + 3)
    let S2 := min (w - q2) ((w - q2) + (Eh + 1 - qhr) - (Et - Es - 1))
    let S3 := min (w - q2) ((w - qut) + Es + Eh + 3 - Et - qhr)
    let Smid := Es + (w + Gs - q2) - Eh
    Es + (if u_t = 3 then 1 else 3) ≤ (w + Gt - qut) + S2 + S3 + Smid + bon := by
  intro q2 qut qhr S2 S3 Smid
  have h3q : 3 * q2 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h3q_hi : 2 * w + 1 + b ≤ 3 * q2 + 2 := by dsimp only [q2]; omega
  have h2a : w ≤ (w - q2) + q2 := le_tsub_add
  have hEt1 : Es + 1 ≤ Et := by omega
  rcases hu_case with rfl | rfl
  · rw [if_pos rfl]
    exact u34_S23_core hw3 h3b2 hbon1 hbon2 hGt hGs h3q h3q_hi
      (Nat.mul_div_le _ 4) (Nat.mul_div_le _ 6) (by omega) hEh_le
      (by linarith only [hEs_lt, h2a]) le_tsub_add smid_lin h2a (s2b_lin hEt1) s3b_lin (Or.inl ⟨rfl, rfl, rfl⟩)
  · rw [if_neg (by norm_num)]
    exact u34_S23_core hw3 h3b2 hbon1 hbon2 hGt hGs h3q h3q_hi
      (Nat.mul_div_le _ 5) (Nat.mul_div_le _ 7) (by omega) hEh_le
      (by linarith only [hEs_lt, h2a]) le_tsub_add smid_lin h2a (s2b_lin hEt1) s3b_lin (Or.inr ⟨rfl, rfl, rfl⟩)

private lemma dt32_caseA_core {w b Gt G1 G2 Q2 Q3 Q5 Et Eh Es bon St Ss2 S2a S2b S3b Smid : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1) (hG2 : b = 0 ∨ b ≤ 6 * G2 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h4q : 4 * Q3 ≤ 2 * w + 1 + b) (h6q : 6 * Q5 ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ w) (hEh : Eh ≤ Et) (hEs_lt : Es + w + 1 ≤ Eh + Q2)
    (hSt : w + Gt ≤ St + Q3) (hSs2 : w + G2 ≤ Ss2 + Q2) (_hSm : Es + w + G1 ≤ Smid + Q2 + Eh)
    (h2a : w ≤ S2a + Q2) (h2b : w + Eh + Es + 2 ≤ S2b + Q2 + Q5 + Et)
    (h3b : w + Es + Eh + 3 ≤ S3b + Q3 + Et + Q5) :
    Es + 1 ≤ St + min S2a S2b + min S2a S3b + Smid + Ss2 + bon := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h2, h3] <;> linarith
  · have h1 := hGt.resolve_left hb0; have h2' := hG1.resolve_left hb0
    have h3' := hG2.resolve_left hb0; have h4 := hbon2 (by omega)
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h2, h3] <;> linarith

/-- Double-triggered `(3, 2), z₁ = z_r + w`: Case A (`Bad₂` nonempty, `s₂ ∉ c.T`), `t = 0` Red only! -/
lemma trig_A_notT_dt32_caseA_arith {w b Gt G1 G2 Et Eh Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1) (hG2 : b = 0 ∨ b ≤ 6 * G2 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh) :
    let q2 := (2 * w + 1 + b) / 3
    let q3 := (2 * w + 1 + b) / 4
    let q5 := (2 * w + 1 + b) / 6
    let S2 := min (w - q2) ((w - q2) + (Eh + 1 - q5) - (Et - Es - 1))
    let S3 := min (w - q2) ((w - q3) + Es + Eh + 3 - Et - q5)
    let Smid := Es + (w + G1 - q2) - Eh
    Es + 1 ≤ (w + Gt - q3) + S2 + S3 + Smid + (w + G2 - q2) + bon := by
  intro q2 q3 q5 S2 S3 Smid
  have h2a : w ≤ (w - q2) + q2 := le_tsub_add
  exact dt32_caseA_core hw3 h3b2 hGt hG1 hG2 hbon1 hbon2
    (Nat.mul_div_le _ 3) (Nat.mul_div_le _ 4) (Nat.mul_div_le _ 6) (by omega) hEh_le
    (by dsimp only [q2] at h2a; linarith only [hEs_lt, h2a]) le_tsub_add le_tsub_add smid_lin h2a
    (s2b_lin (by omega)) s3b_lin

private lemma dt32_caseB_core {w b Gt G1 Q2 Q3 Q5 Et Eh Ehb Es bon St S2a S2b S3b Smid : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h4q : 4 * Q3 ≤ 2 * w + 1 + b) (h6q : 6 * Q5 ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ w) (_hEh : Eh ≤ Et) (hEs_lt : Es + w + 1 ≤ Eh + Q2)
    (hEhb : Es + Ehb + 2 ≤ Et + Q5) (hSt : w + Gt ≤ St + Q3)
    (hSm1 : Es + w + G1 ≤ Smid + Q2 + Eh) (hSm2 : Es + w + G1 ≤ Smid + Q2 + Ehb)
    (h2a : w ≤ S2a + Q2) (h2b : w + Eh + Es + 2 ≤ S2b + Q2 + Q5 + Et)
    (h3b : w + Es + Eh + 3 ≤ S3b + Q3 + Et + Q5) :
    Es + 1 ≤ St + min S2a S2b + min S2a S3b + Smid + bon := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h2, h3] <;> linarith
  · have h1 := hGt.resolve_left hb0; have h2' := hG1.resolve_left hb0; have h3' := hbon2 (by omega)
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h2, h3] <;> linarith

lemma trig_A_notT_dt32_caseB_arith {w b Gt G1 Et Eh Ehb Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh)
    (hEhb_ub : Es + Ehb + 2 ≤ Et + (2 * w + 1 + b) / 6) :
    let q2 := (2 * w + 1 + b) / 3
    let q3 := (2 * w + 1 + b) / 4
    let q5 := (2 * w + 1 + b) / 6
    let S2 := min (w - q2) ((w - q2) + (Eh + 1 - q5) - (Et - Es - 1))
    let S3 := min (w - q2) ((w - q3) + Es + Eh + 3 - Et - q5)
    let Smid := Es + (w + G1 - q2) - min Eh Ehb
    Es + 1 ≤ (w + Gt - q3) + S2 + S3 + Smid + bon := by
  intro q2 q3 q5 S2 S3 Smid
  have h2a : w ≤ (w - q2) + q2 := le_tsub_add
  have hSm0 : Es + w + G1 ≤ Smid + q2 + min Eh Ehb := smid_lin
  have hSm1 : Es + w + G1 ≤ Smid + q2 + Eh := by have := min_le_left Eh Ehb; linarith only [hSm0, this]
  have hSm2 : Es + w + G1 ≤ Smid + q2 + Ehb := by have := min_le_right Eh Ehb; linarith only [hSm0, this]
  exact dt32_caseB_core hw3 h3b2 hGt hG1 hbon1 hbon2
    (Nat.mul_div_le _ 3) (Nat.mul_div_le _ 4) (Nat.mul_div_le _ 6) (by omega) hEh_le
    (by dsimp only [q2] at h2a; linarith only [hEs_lt, h2a]) hEhb_ub le_tsub_add hSm1 hSm2 h2a
    (s2b_lin (by omega)) s3b_lin

/-- Double-triggered `(u_t ≥ 4, v_t ≥ 3, u_t ≥ v_t)`:
1. `S* = w + Gs - q_5` (`z* ∈ S_rest ∧ v* ≥ 5`), `t = 0` Red only! -/
lemma trig_A_notT_dtge43_Srest5_arith {w b Gt Gs u_t v_t bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hu4 : 4 ≤ u_t) (hv3 : 3 ≤ v_t) (huv : v_t ≤ u_t) (hM_hi : u_t + v_t + 1 ≤ 2 * w)
    (hnotEE : ¬ (Even (u_t - 1) ∧ Even (v_t - 1)))
    (hGt : b = 0 ∨ b ≤ 2 * Gt) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    (w - 1) + (Nat.log 2 (u_t + v_t - 2) + 2) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w + Gs - (2 * w + 1 + b) / 6) + bon := by
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have hG : b = 0 ∨ (b ≤ 2 * Gt ∧ b ≤ 6 * Gs + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hGs.resolve_left hb0, hbon2 (by omega)⟩
  set M := u_t + v_t - 2
  have hlin := nat_log2_add2_lin_2w hw3 (show M ≤ 2 * w by omega)
  have hgoal_of : ∀ qU d sl, d * qU ≤ 2 * w + 1 + b → (2 * w + 1 + b) / (u_t + 1) ≤ qU →
      Nat.log 2 M + 2 ≤ sl → qU + (2 * w + 1 + b) / 6 + sl ≤ w + Gt + Gs + bon + 1 →
      (w - 1) + (Nat.log 2 M + 2) ≤
        (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w + Gs - (2 * w + 1 + b) / 6) + bon := by
    intro qU d sl _ hle hsl hok
    have h1 : w + Gt ≤ (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (2 * w + 1 + b) / (u_t + 1) := le_tsub_add
    have h2 : w + Gs ≤ (w + Gs - (2 * w + 1 + b) / 6) + (2 * w + 1 + b) / 6 := le_tsub_add
    omega
  have hw4 : 4 ≤ w := by omega
  change (w - 1) + (Nat.log 2 M + 2) ≤ _
  by_cases h8 : M < 8
  · have hl : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_pow (by norm_num) h8
    refine hgoal_of ((2 * w + 1 + b) / 5) 5 4 (Nat.mul_div_le _ 5)
      (Nat.div_le_div_left (by omega) (by norm_num)) (by omega) ?_
    have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
    rcases hG with rfl | ⟨h1, h2, h3⟩
    · by_cases hw9 : 9 ≤ w
      · linarith only [hw9, h5q, h6q, hbon1, Nat.zero_le Gt, Nat.zero_le Gs]
      · clear u_t v_t M hlin hu4 hv3 huv hM_hi hnotEE hgoal_of h8 hl
        interval_cases w <;> omega
    · omega
  · by_cases h16 : M < 16
    · have hl : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_pow (by norm_num) h16
      have hu6 : 6 ≤ u_t := by
        by_contra hlt; push Not at hlt
        have hu5 : u_t = 5 := by omega
        have hv5 : v_t = 5 := by omega
        exact hnotEE ⟨by rw [hu5]; exact ⟨2, rfl⟩, by rw [hv5]; exact ⟨2, rfl⟩⟩
      refine hgoal_of ((2 * w + 1 + b) / 7) 7 5 (Nat.mul_div_le _ 7)
        (Nat.div_le_div_left (by omega : 7 ≤ u_t + 1) (by norm_num)) (by omega) ?_
      have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
      rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
    · by_cases h32 : M < 32
      · have hl : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_pow (by norm_num) h32
        refine hgoal_of ((2 * w + 1 + b) / 10) 10 6 (Nat.mul_div_le _ 10)
          (Nat.div_le_div_left (by omega : 10 ≤ u_t + 1) (by norm_num)) (by omega) ?_
        have h10q : 10 * ((2 * w + 1 + b) / 10) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 10
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
      · by_cases h64 : M < 64
        · have hl : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_pow (by norm_num) h64
          refine hgoal_of ((2 * w + 1 + b) / 18) 18 7 (Nat.mul_div_le _ 18)
            (Nat.div_le_div_left (by omega : 18 ≤ u_t + 1) (by norm_num)) (by omega) ?_
          have h18q : 18 * ((2 * w + 1 + b) / 18) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 18
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
        · refine hgoal_of ((2 * w + 1 + b) / 34) 34 (Nat.log 2 M + 2) (Nat.mul_div_le _ 34)
            (Nat.div_le_div_left (by omega : 34 ≤ u_t + 1) (by norm_num)) le_rfl ?_
          have h34q : 34 * ((2 * w + 1 + b) / 34) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 34
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega

/-- Double-triggered `(u_t ≥ 4, v_t ≥ 3, u_t ≥ v_t)`, `V_b = 1` (`Es + Ehb + 2 ≤ Et + q_7`), `t = 0` Red only! -/
lemma trig_A_notT_dtge43_Vb1_arith {w b Gt Gs u_t v_t Et Ehb Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hu4 : 4 ≤ u_t) (hv3 : 3 ≤ v_t) (huv : v_t ≤ u_t) (hM_hi : u_t + v_t + 1 ≤ 2 * w)
    (hnotEE : ¬ (Even (u_t - 1) ∧ Even (v_t - 1)))
    (hGt : b = 0 ∨ b ≤ 2 * Gt) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEhb_ub : Es + Ehb + 2 ≤ Et + (2 * w + 1 + b) / 8) :
    let Smid := Es + (w + Gs - (2 * w + 1 + b) / 3) - Ehb
    Es + (Nat.log 2 (u_t + v_t - 2) + 2) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + Smid + bon := by
  intro Smid
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h8q : 8 * ((2 * w + 1 + b) / 8) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 8
  have hG : b = 0 ∨ (b ≤ 2 * Gt ∧ b ≤ 6 * Gs + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hGs.resolve_left hb0, hbon2 (by omega)⟩
  set M := u_t + v_t - 2
  have hlin := nat_log2_add2_lin_2w hw3 (show M ≤ 2 * w by omega)
  have hSm : Es + w + Gs ≤ Smid + (2 * w + 1 + b) / 3 + Ehb := by
    have h1 : Es + (w + Gs - (2 * w + 1 + b) / 3) ≤ Smid + Ehb := le_tsub_add
    have h2 : w + Gs ≤ (w + Gs - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
    linarith only [h1, h2]
  have hgoal_of : ∀ qU sl, (2 * w + 1 + b) / (u_t + 1) ≤ qU → Nat.log 2 M + 2 ≤ sl →
      (2 * qU + (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 8 + 2 * sl ≤ 2 * w + 2 * Gt + Gs + 2 * bon + 4) →
      Es + (Nat.log 2 M + 2) ≤ (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + Smid + bon := by
    intro qU sl hle hsl hok
    have h1 : w + Gt ≤ (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (2 * w + 1 + b) / (u_t + 1) := le_tsub_add
    have h2 : (w - 1) + 1 = w := by omega
    by_cases hE_hi : Ehb ≤ Es + (w + Gs - (2 * w + 1 + b) / 3)
    · have h3 : 2 * (Es + sl) ≤ 2 * ((w + Gt - (2 * w + 1 + b) / (u_t + 1)) + Smid + bon) + 1 := by
        linarith only [h1, hle, hok, hSm, hEhb_ub, hEt_le, h2]
      omega
    · have h4 : Es + w + Gs ≤ Ehb + (2 * w + 1 + b) / 3 := by
        have : w + Gs ≤ (w + Gs - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
        omega
      have h3 : 2 * (Es + sl) ≤ 2 * ((w + Gt - (2 * w + 1 + b) / (u_t + 1)) + Smid + bon) + 1 := by
        linarith only [h1, hle, hok, h4, hEhb_ub, hEt_le, h2, Nat.zero_le Smid]
      omega
  have hw4 : 4 ≤ w := by omega
  change Es + (Nat.log 2 M + 2) ≤ _
  by_cases h8 : M < 8
  · have hl : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_pow (by norm_num) h8
    refine hgoal_of ((2 * w + 1 + b) / 5) 4 (Nat.div_le_div_left (by omega) (by norm_num)) (by omega) ?_
    have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
    rcases hG with rfl | ⟨h1, h2, h3⟩
    · by_cases hw11 : 11 ≤ w
      · linarith only [hw11, h5q, h3q, h8q, hbon1]
      · clear u_t v_t M Et Ehb Es Smid hSm hlin hu4 hv3 huv hM_hi hnotEE hEt_le hEhb_ub hgoal_of h8 hl
        interval_cases w <;> omega
    · omega
  · by_cases h16 : M < 16
    · have hl : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_pow (by norm_num) h16
      have hu6 : 6 ≤ u_t := by
        by_contra hlt; push Not at hlt
        have hu5 : u_t = 5 := by omega
        have hv5 : v_t = 5 := by omega
        exact hnotEE ⟨by rw [hu5]; exact ⟨2, rfl⟩, by rw [hv5]; exact ⟨2, rfl⟩⟩
      refine hgoal_of ((2 * w + 1 + b) / 7) 5 (Nat.div_le_div_left (by omega : 7 ≤ u_t + 1) (by norm_num)) (by omega) ?_
      have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
      rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
    · by_cases h32 : M < 32
      · have hl : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_pow (by norm_num) h32
        refine hgoal_of ((2 * w + 1 + b) / 10) 6 (Nat.div_le_div_left (by omega : 10 ≤ u_t + 1) (by norm_num)) (by omega) ?_
        have h10q : 10 * ((2 * w + 1 + b) / 10) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 10
        rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
      · by_cases h64 : M < 64
        · have hl : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_pow (by norm_num) h64
          refine hgoal_of ((2 * w + 1 + b) / 18) 7 (Nat.div_le_div_left (by omega : 18 ≤ u_t + 1) (by norm_num)) (by omega) ?_
          have h18q : 18 * ((2 * w + 1 + b) / 18) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 18
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega
        · refine hgoal_of ((2 * w + 1 + b) / 34) (Nat.log 2 M + 2)
            (Nat.div_le_div_left (by omega : 34 ≤ u_t + 1) (by norm_num)) le_rfl ?_
          have h34q : 34 * ((2 * w + 1 + b) / 34) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 34
          rcases hG with rfl | ⟨h1, h2, h3⟩ <;> omega

private lemma dtge43_twoS_core {w b bR bB Gt G1 G2 Q2 Q5 Q4 Smax S1 S2 bon sl d5 : ℕ}
    (hw15 : 15 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hGt : b = 0 ∨ b ≤ 2 * Gt) (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1) (hG2 : b = 0 ∨ b ≤ 6 * G2 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h5q : d5 * Q5 ≤ 2 * w + 1 + bR) (h4q : 4 * Q4 ≤ 2 * w + 1 + bB)
    (hm1 : w + Gt ≤ Smax + Q5) (hm2 : w + Gt ≤ Smax + Q4)
    (hS1 : w + G1 ≤ S1 + Q2) (hS2 : w + G2 ≤ S2 + Q2)
    (hcase : (d5 = 5 ∧ sl ≤ 4) ∨ (d5 = 6 ∧ sl ≤ 5) ∨ (d5 = 10 ∧ sl ≤ 6) ∨ (d5 = 18 ∧ sl ≤ 7) ∨ (d5 = 34 ∧ 16 * sl ≤ w + 125)) :
    (w - 1) + sl ≤ Smax + S1 + S2 + bon := by
  have hw1 : (w - 1) + 1 = w := by omega
  rcases hcase with ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩ <;>
  by_cases hb0 : b = 0
  all_goals
    try subst hb0
    try (have := hGt.resolve_left hb0; have := hG1.resolve_left hb0; have := hG2.resolve_left hb0; have := hbon2 (by omega))
    linarith

/-- Double-triggered `(u_t ≥ 4, v_t ≥ 3, u_t ≥ v_t)`, TWO `S_s = w + G - q_2` surpluses (in `hhi`):
uses `t = 0` Red/Blue `bR + bB ≤ b` split for `15 ≤ w`! -/
lemma trig_A_notT_dtge43_twoS_arith {w b bR bB Gt G1 G2 u_t v_t bon : ℕ}
    (hw15 : 15 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hu4 : 4 ≤ u_t) (hv3 : 3 ≤ v_t) (huv : v_t ≤ u_t) (hM_hi : u_t + v_t + 1 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 2 * Gt) (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1) (hG2 : b = 0 ∨ b ≤ 6 * G2 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    (w - 1) + (Nat.log 2 (u_t + v_t - 2) + 2) ≤
      max (w + Gt - (2 * w + 1 + bR) / (u_t + 1)) (w + Gt - (2 * w + 1 + bB) / (v_t + 1)) +
        (w + G1 - (2 * w + 1 + b) / 3) + (w + G2 - (2 * w + 1 + b) / 3) + bon := by
  set Smax := max (w + Gt - (2 * w + 1 + bR) / (u_t + 1)) (w + Gt - (2 * w + 1 + bB) / (v_t + 1))
  have hqv : (2 * w + 1 + bB) / (v_t + 1) ≤ (2 * w + 1 + bB) / 4 :=
    Nat.div_le_div_left (by omega) (by norm_num)
  have hm2 : w + Gt ≤ Smax + (2 * w + 1 + bB) / 4 := by
    have h1 : w + Gt - (2 * w + 1 + bB) / (v_t + 1) ≤ Smax := le_max_right _ _
    have h2 : w + Gt ≤ (w + Gt - (2 * w + 1 + bB) / (v_t + 1)) + (2 * w + 1 + bB) / (v_t + 1) := le_tsub_add
    linarith only [h1, h2, hqv]
  have hm1_of : ∀ d5, 1 ≤ d5 → d5 ≤ u_t + 1 → w + Gt ≤ Smax + (2 * w + 1 + bR) / d5 := fun d5 hd1 hdu => by
    have h1 : w + Gt - (2 * w + 1 + bR) / (u_t + 1) ≤ Smax := le_max_left _ _
    have h2 : w + Gt ≤ (w + Gt - (2 * w + 1 + bR) / (u_t + 1)) + (2 * w + 1 + bR) / (u_t + 1) := le_tsub_add
    have hq := Nat.div_le_div_left (a := 2 * w + 1 + bR) hdu (by omega)
    linarith only [h1, h2, hq]
  set M := u_t + v_t - 2
  have hlin := nat_log2_add2_lin_2w (by omega : 3 ≤ w) (show M ≤ 2 * w by omega)
  have hgo : ∀ d5, 1 ≤ d5 → d5 ≤ u_t + 1 →
      ((d5 = 5 ∧ Nat.log 2 M + 2 ≤ 4) ∨ (d5 = 6 ∧ Nat.log 2 M + 2 ≤ 5) ∨
        (d5 = 10 ∧ Nat.log 2 M + 2 ≤ 6) ∨ (d5 = 18 ∧ Nat.log 2 M + 2 ≤ 7) ∨
        (d5 = 34 ∧ 16 * (Nat.log 2 M + 2) ≤ w + 125)) →
      (w - 1) + (Nat.log 2 M + 2) ≤ Smax + (w + G1 - (2 * w + 1 + b) / 3) + (w + G2 - (2 * w + 1 + b) / 3) + bon :=
    fun d5 hd1 hdu hc => dtge43_twoS_core hw15 h3b2 hbRB hGt hG1 hG2 hbon1 hbon2 (Nat.mul_div_le _ 3)
      (Nat.mul_div_le _ d5) (Nat.mul_div_le _ 4) (hm1_of d5 hd1 hdu) hm2 le_tsub_add le_tsub_add hc
  change (w - 1) + (Nat.log 2 M + 2) ≤ Smax + _ + _ + bon
  by_cases h8 : M < 8
  · have hl : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_pow (by norm_num) h8
    exact hgo 5 (by norm_num) (by omega) (Or.inl ⟨rfl, by omega⟩)
  · by_cases h16 : M < 16
    · have hl : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_pow (by norm_num) h16
      exact hgo 6 (by norm_num) (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩))
    · by_cases h32 : M < 32
      · have hl : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_pow (by norm_num) h32
        exact hgo 10 (by norm_num) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      · by_cases h64 : M < 64
        · have hl : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_pow (by norm_num) h64
          exact hgo 18 (by norm_num) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
        · exact hgo 34 (by norm_num) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hlin⟩))))

/-- Small-`w` (`w ≤ 14`) zero-slack Golden Peel for Double-triggered `(u_t ≥ 4, v_t ≥ 3)`. -/
lemma trig_A_notT_dtge43_golden_small_arith {w b G1 G2 bon : ℕ}
    (hw3 : 3 ≤ w) (hw14 : w ≤ 14) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hG1 : b = 0 ∨ b ≤ 6 * G1 + 1) (hG2 : b = 0 ∨ b ≤ 6 * G2 + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    w - 1 ≤ (w - (2 * w + 1 + b) / 4) + (w + G1 - (2 * w + 1 + b) / 3) +
      (w + G2 - (2 * w + 1 + b) / 3) + bon := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  by_cases hb0 : b = 0
  · subst hb0; omega
  · have h1 := hG1.resolve_left hb0; have h2 := hG2.resolve_left hb0; have hbon := hbon2 (by omega); omega

/-- `M = h_rem - 1, topTau = h_rem, skip s₁` for `u_t ∈ {3, 4}, v_t = 2, h_rem` with `V_h ≥ 4`
(and `U_h = 2, V_h = M` when `u_t = 3`), `E_{s₁} < (w - 1) - (w - q_2)`: `t = 0` Red only! -/
lemma trig_A_notT_hrem_Vge4_arith {w b Gh u_t U_h V_h bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hu_case : (u_t = 3 ∧ U_h = 2) ∨ u_t = 4)
    (hU2 : 2 ≤ U_h) (hV4 : 4 ≤ V_h) (hM_hi : U_h + V_h - 2 ≤ 2 * w)
    (hGh : b = 0 ∨ b ≤ 6 * Gh + 1) (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    let M := U_h + V_h - 2
    ((w - 1) - (w - (2 * w + 1 + b) / 3) - 1) +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (U_h - 1 = 1 ∨ V_h - 1 = 1) then 0 else 1) ≤
      (w - (2 * w + 1 + b) / (u_t + 1)) + (w + Gh - (2 * w + 1 + b) / (V_h + 1)) + bon := by
  intro M
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hG : b = 0 ∨ (b ≤ 6 * Gh + 1 ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGh.resolve_left hb0, hbon2 (by omega)⟩
  have hlin := nat_log2_add2_lin_2w hw3 (show M ≤ 2 * w from hM_hi)
  rcases hu_case with ⟨rfl, rfl⟩ | rfl
  · have hM_eq : M = V_h := by dsimp only [M]; omega
    rw [if_pos ⟨by omega, Or.inl rfl⟩]
    by_cases h8 : M < 8
    · have hl : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_pow (by norm_num) h8
      have hq5 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ V_h + 1) (by norm_num)
      rcases hG with rfl | ⟨h1, h2⟩ <;> omega
    · by_cases h16 : M < 16
      · have hl : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_pow (by norm_num) h16
        have hq9 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ V_h + 1) (by norm_num)
        have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
        rcases hG with rfl | ⟨h1, h2⟩ <;> omega
      · by_cases h32 : M < 32
        · have hl : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_pow (by norm_num) h32
          have hq17 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ V_h + 1) (by norm_num)
          have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
          rcases hG with rfl | ⟨h1, h2⟩ <;> omega
        · by_cases h64 : M < 64
          · have hl : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_pow (by norm_num) h64
            have hq33 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 33 ≤ V_h + 1) (by norm_num)
            have h33q : 33 * ((2 * w + 1 + b) / 33) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 33
            rcases hG with rfl | ⟨h1, h2⟩ <;> omega
          · have hq65 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 65 ≤ V_h + 1) (by norm_num)
            have h65q : 65 * ((2 * w + 1 + b) / 65) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 65
            rcases hG with rfl | ⟨h1, h2⟩ <;> omega
  · have hq5 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ V_h + 1) (by norm_num)
    have hgoal4 : ∀ sl, (Nat.log 2 M + 1 + if 3 ≤ M ∧ (U_h - 1 = 1 ∨ V_h - 1 = 1) then 0 else 1) ≤ sl →
        ((w - 1) - (w - (2 * w + 1 + b) / 3) - 1) + sl ≤
          (w - (2 * w + 1 + b) / 5) + (w + Gh - (2 * w + 1 + b) / 5) + bon →
        ((w - 1) - (w - (2 * w + 1 + b) / 3) - 1) +
            (Nat.log 2 M + 1 + if 3 ≤ M ∧ (U_h - 1 = 1 ∨ V_h - 1 = 1) then 0 else 1) ≤
          (w - (2 * w + 1 + b) / 5) + (w + Gh - (2 * w + 1 + b) / (V_h + 1)) + bon := by
      intro sl hsl hok; omega
    by_cases h8 : M < 8
    · have hl : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_pow (by norm_num) h8
      refine hgoal4 4 (by split_ifs <;> omega) ?_
      rcases hG with rfl | ⟨h1, h2⟩ <;> omega
    · by_cases h16 : M < 16
      · have hl : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_pow (by norm_num) h16
        refine hgoal4 5 (by split_ifs <;> omega) ?_
        rcases hG with rfl | ⟨h1, h2⟩ <;> omega
      · by_cases h32 : M < 32
        · have hl : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_pow (by norm_num) h32
          have hw8 : 8 ≤ w := by omega
          refine hgoal4 6 (by split_ifs <;> omega) ?_
          rcases hG with rfl | ⟨h1, h2⟩
          · omega
          · by_cases hw17 : 17 ≤ w
            · have hsub : ((w - 1) - (w - (2 * w + 1 + b) / 3) - 1) + 2 ≤ (2 * w + 1 + b) / 3 := by omega
              have hts1 : w ≤ (w - (2 * w + 1 + b) / 5) + (2 * w + 1 + b) / 5 := le_tsub_add
              have hts2 : w + Gh ≤ (w + Gh - (2 * w + 1 + b) / 5) + (2 * w + 1 + b) / 5 := le_tsub_add
              linarith only [hw17, h3b2, h3q, h5q, h1, h2, hsub, hts1, hts2]
            · clear U_h V_h M hU2 hV4 hM_hi hlin hq5 hgoal4 h8 h16 h32 hl h4q
              interval_cases w <;> omega
        · by_cases h64 : M < 64
          · have hl : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_pow (by norm_num) h64
            have hw16 : 16 ≤ w := by omega
            refine hgoal4 7 (by split_ifs <;> omega) ?_
            rcases hG with rfl | ⟨h1, h2⟩ <;> omega
          · have hw32 : 32 ≤ w := by omega
            refine hgoal4 (Nat.log 2 M + 2) (by split_ifs <;> omega) ?_
            rcases hG with rfl | ⟨h1, h2⟩ <;> omega

end Erdos561
