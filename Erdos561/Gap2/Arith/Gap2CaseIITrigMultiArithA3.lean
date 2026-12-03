module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArithA2

public section

namespace Erdos561

private lemma nat_log2_le_pow_a3 {M k : ℕ} (hk1 : 1 ≤ k) (hM : M < 2 ^ k) : Nat.log 2 M + 1 ≤ k := by
  by_cases hM0 : M = 0
  · subst hM0; simp [hk1]
  · have hlt : Nat.log 2 M < k := (Nat.log_lt_iff_lt_pow (by norm_num) hM0).mpr hM
    omega

private lemma nat_log2_add2_lin_a3 {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 2 * w) :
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

/-- Double-triggered `(u_t ≥ 4, v_t ≥ 3, u_t ≥ v_t)`, `S_win(2) = w - q_2` (on `F_red` or `F_blue`)
and `Es ≤ q_2 - 2`: `t = 0` Red only closes ALL `w ≥ 4`! -/
lemma trig_A_notT_dtge43_Swin2_arith {w b Gt u_t v_t Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hu4 : 4 ≤ u_t) (hv3 : 3 ≤ v_t) (huv : v_t ≤ u_t) (hM_hi : u_t + v_t + 1 ≤ 2 * w)
    (hnotEE : ¬ (Even (u_t - 1) ∧ Even (v_t - 1)))
    (hGt : b = 0 ∨ b ≤ 2 * Gt)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEs : Es + 2 ≤ (2 * w + 1 + b) / 3) :
    Es + (Nat.log 2 (u_t + v_t - 2) + 2) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w - (2 * w + 1 + b) / 3) + bon := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hG : b = 0 ∨ (b ≤ 2 * Gt ∧ 2 ≤ bon) :=
    if hb0 : b = 0 then Or.inl hb0 else Or.inr ⟨hGt.resolve_left hb0, hbon2 (by omega)⟩
  set M := u_t + v_t - 2
  have hlin := nat_log2_add2_lin_a3 hw3 (show M ≤ 2 * w by omega)
  have hw4 : 4 ≤ w := by omega
  have hgoal_of : ∀ qU sl, (2 * w + 1 + b) / (u_t + 1) ≤ qU → Nat.log 2 M + 2 ≤ sl →
      2 * ((2 * w + 1 + b) / 3) + qU + sl ≤ 2 * w + Gt + bon + 2 →
      Es + (Nat.log 2 M + 2) ≤
        (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w - (2 * w + 1 + b) / 3) + bon := by
    intro qU sl hle hsl hok
    have h1 : w + Gt ≤ (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (2 * w + 1 + b) / (u_t + 1) := le_tsub_add
    have h2 : w ≤ (w - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
    omega
  change Es + (Nat.log 2 M + 2) ≤ _
  by_cases h8 : M < 8
  · have hl : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_pow_a3 (by norm_num) h8
    refine hgoal_of ((2 * w + 1 + b) / 5) 4 (Nat.div_le_div_left (by omega) (by norm_num)) (by omega) ?_
    have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
    rcases hG with rfl | ⟨h1, h2⟩
    · by_cases hw12 : 12 ≤ w
      · linarith only [hw12, h3q, h5q, hbon1, Nat.zero_le Gt]
      · clear u_t v_t M Es hlin hu4 hv3 huv hM_hi hnotEE hEs hgoal_of h8 hl
        interval_cases w <;> omega
    · by_cases hw50 : 50 ≤ w
      · linarith only [hw50, h3b2, h3q, h5q, h1, h2]
      · clear u_t v_t M Es hlin hu4 hv3 huv hM_hi hnotEE hEs hgoal_of h8 hl
        linarith only [hw4, h3b2, h3q, h5q, h1, h2]
  · by_cases h16 : M < 16
    · have hl : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_pow_a3 (by norm_num) h16
      have hu6 : 6 ≤ u_t := by
        by_contra hlt; push Not at hlt
        have hu5 : u_t = 5 := by omega
        have hv5 : v_t = 5 := by omega
        exact hnotEE ⟨by rw [hu5]; exact ⟨2, rfl⟩, by rw [hv5]; exact ⟨2, rfl⟩⟩
      refine hgoal_of ((2 * w + 1 + b) / 7) 5 (Nat.div_le_div_left (by omega : 7 ≤ u_t + 1) (by norm_num)) (by omega) ?_
      have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
      rcases hG with rfl | ⟨h1, h2⟩ <;> omega
    · by_cases h32 : M < 32
      · have hl : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_pow_a3 (by norm_num) h32
        refine hgoal_of ((2 * w + 1 + b) / 10) 6 (Nat.div_le_div_left (by omega : 10 ≤ u_t + 1) (by norm_num)) (by omega) ?_
        have h10q : 10 * ((2 * w + 1 + b) / 10) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 10
        rcases hG with rfl | ⟨h1, h2⟩ <;> omega
      · by_cases h64 : M < 64
        · have hl : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_pow_a3 (by norm_num) h64
          refine hgoal_of ((2 * w + 1 + b) / 18) 7 (Nat.div_le_div_left (by omega : 18 ≤ u_t + 1) (by norm_num)) (by omega) ?_
          have h18q : 18 * ((2 * w + 1 + b) / 18) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 18
          rcases hG with rfl | ⟨h1, h2⟩ <;> omega
        · refine hgoal_of ((2 * w + 1 + b) / 34) (Nat.log 2 M + 2)
            (Nat.div_le_div_left (by omega : 34 ≤ u_t + 1) (by norm_num)) le_rfl ?_
          have h34q : 34 * ((2 * w + 1 + b) / 34) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 34
          rcases hG with rfl | ⟨h1, h2⟩ <;> omega

private lemma s2b_lin_a3 {w G q2 qhr Eh Et Es : ℕ} (hEt : Es + 1 ≤ Et) :
    w + G + Eh + Es + 2 ≤ ((w + G - q2) + (Eh + 1 - qhr) - (Et - Es - 1)) + q2 + qhr + Et := by
  have h1 : (w + G - q2) + (Eh + 1 - qhr) ≤ ((w + G - q2) + (Eh + 1 - qhr) - (Et - Es - 1)) + (Et - Es - 1) := le_tsub_add
  have h2 : Eh + 1 ≤ (Eh + 1 - qhr) + qhr := le_tsub_add
  have h3 : (Et - Es - 1) + Es + 1 ≤ Et := by omega
  have h4 : w + G ≤ (w + G - q2) + q2 := le_tsub_add
  linarith only [h1, h2, h3, h4]

private lemma s3b_lin_a3 {w qut qhr Eh Et Es : ℕ} :
    w + Es + Eh + 3 ≤ ((w - qut) + Es + Eh + 3 - Et - qhr) + qut + Et + qhr := by
  have h1 : (w - qut) + Es + Eh + 3 - Et ≤ ((w - qut) + Es + Eh + 3 - Et - qhr) + qhr := le_tsub_add
  have h2 : (w - qut) + Es + Eh + 3 ≤ ((w - qut) + Es + Eh + 3 - Et) + Et := le_tsub_add
  have h3 : w ≤ (w - qut) + qut := le_tsub_add
  linarith only [h1, h2, h3]

private lemma dt32_case31_core {w b Gt Gs Q2 Q3 Q5 Et Eh Es bon St S2a S2b S3 Sh : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h4q : 4 * Q3 ≤ 2 * w + 1 + b) (h6q : 6 * Q5 ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ w) (hEh : Eh ≤ Et) (_hEs_lt : Es + w + 1 ≤ Eh + Q2)
    (hSt : w + Gt ≤ St + Q3) (hS3 : w ≤ S3 + Q3) (hSh : w + Gs ≤ Sh + Q2)
    (h2a : w ≤ S2a + Q2) (h2b : w + Eh + Es + 2 ≤ S2b + Q2 + Q5 + Et) :
    Eh + 1 ≤ St + min S2a S2b + S3 + Sh + bon := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> linarith
  · have h1 := hGt.resolve_left hb0; have h2' := hGs.resolve_left hb0; have h3 := hbon2 (by omega)
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> linarith

/-- `u_t = 3, v_t = 2, V_h = 1`: Case `(3, 1)` wins at `h = 3` (`S_red(3) = w - q_3`, skip `h_rem`). -/
lemma trig_A_notT_dt32_31_arith {w b Gt Gs Et Eh Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh) :
    let q2 := (2 * w + 1 + b) / 3
    let q3 := (2 * w + 1 + b) / 4
    let q5 := (2 * w + 1 + b) / 6
    let S2 := min (w - q2) ((w - q2) + (Eh + 1 - q5) - (Et - Es - 1))
    Eh + 1 ≤ (w + Gt - q3) + S2 + (w - q3) + (w + Gs - q2) + bon := by
  intro q2 q3 q5 S2
  have h2a : w ≤ (w - q2) + q2 := le_tsub_add
  have h2b : w + Eh + Es + 2 ≤ ((w - q2) + (Eh + 1 - q5) - (Et - Es - 1)) + q2 + q5 + Et := by
    have := s2b_lin_a3 (w := w) (G := 0) (q2 := q2) (qhr := q5) (Eh := Eh) (Et := Et) (Es := Es) (by omega)
    simpa only [add_zero] using this
  exact dt32_case31_core hw3 h3b2 hGt hGs hbon1 hbon2 (Nat.mul_div_le _ 3) (Nat.mul_div_le _ 4)
    (Nat.mul_div_le _ 6) (by omega) hEh_le (by dsimp only [q2] at h2a; linarith only [hEs_lt, h2a])
    le_tsub_add le_tsub_add le_tsub_add h2a h2b

private lemma dt32_case22_core {w b Gt Gs G2 Q2 Q3 Q5 Et Eh Es bon St S2a S2b S3 Sh : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h4q : 4 * Q3 ≤ 2 * w + 1 + b) (h6q : 6 * Q5 ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ w) (hEh : Eh ≤ Et) (_hEs_lt : Es + w + 1 ≤ Eh + Q2) (hEs_gt : w + bon + 1 ≤ Es + Q3)
    (hSt : w + Gt ≤ St + Q3) (hS3 : w + G2 ≤ S3 + Q2) (hSh : w + Gs ≤ Sh + Q2)
    (h2a : w + G2 ≤ S2a + Q2) (h2b : w + G2 + Eh + Es + 2 ≤ S2b + Q2 + Q5 + Et)
    (hcase : (b = 0 ∨ (b ≤ 6 * G2 + 1 ∧ b ≤ 6 * Gs + 1)) ∨ (b = 0 ∨ b ≤ 2 * Gs)) :
    Eh + 1 ≤ St + min S2a S2b + S3 + Sh + bon := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> linarith
  · have h1 := hGt.resolve_left hb0; have h3 := hbon2 (by omega)
    rcases hcase with hA | hB
    · obtain ⟨hG2, hGs⟩ := hA.resolve_left hb0
      rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> linarith
    · have hGs := hB.resolve_left hb0
      rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> linarith

/-- `u_t = 3, v_t = 2, V_h = 1`: Case `(2, 2)` wins at `h = 3`, Subcase 2a (`F_red2` gives `+G2`)
or Subcase 2b (`G2 = 0` and `b ≤ 2 * Gs` from `K₂` on Blue in `s₁`, skip `h_rem`)! -/
lemma trig_A_notT_dt32_22_arith {w b Gt Gs G2 Et Eh Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1)
    (hcase : (b = 0 ∨ (b ≤ 6 * G2 + 1 ∧ b ≤ 6 * Gs + 1)) ∨ (b = 0 ∨ b ≤ 2 * Gs))
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh)
    (hEs_gt : (w - (2 * w + 1 + b) / 4) + bon < Es) :
    let q2 := (2 * w + 1 + b) / 3
    let q3 := (2 * w + 1 + b) / 4
    let q5 := (2 * w + 1 + b) / 6
    let S2 := min (w + G2 - q2) ((w + G2 - q2) + (Eh + 1 - q5) - (Et - Es - 1))
    Eh + 1 ≤ (w + Gt - q3) + S2 + (w + G2 - q2) + (w + Gs - q2) + bon := by
  intro q2 q3 q5 S2
  have h20 : w ≤ (w - q2) + q2 := le_tsub_add
  have h30 : w ≤ (w - q3) + q3 := le_tsub_add
  exact dt32_case22_core hw3 h3b2 hGt hbon1 hbon2 (Nat.mul_div_le _ 3) (Nat.mul_div_le _ 4)
    (Nat.mul_div_le _ 6) (by omega) hEh_le (by dsimp only [q2] at h20; linarith only [hEs_lt, h20])
    (by dsimp only [q3] at h30; linarith only [hEs_gt, h30])
    le_tsub_add le_tsub_add le_tsub_add le_tsub_add (s2b_lin_a3 (by omega)) hcase

private lemma dt32_case13_core {w b Gt Gs Q2 Q3 Q5 Et Eh Es bon St S2a S2b S3 Sh : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h4q : 4 * Q3 ≤ 2 * w + 1 + b) (h6q : 6 * Q5 ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ w) (_hEh : Eh ≤ Et) (hEs_lt : Es + w + 1 ≤ Eh + Q2) (_hEs_gt : w + bon + 1 ≤ Es + Q3)
    (hSt : w + Gt ≤ St + Q3) (hSh : w + Gs ≤ Sh + Q2)
    (h2a : w ≤ S2a + Q2) (_h2b : w + Eh + Es + 2 ≤ S2b + Q2 + Q5 + Et)
    (h3b : w + Es + Eh + 3 ≤ S3 + Q3 + Et + Q5) :
    Es + 1 ≤ St + min S2a S2b + S3 + bon ∨ Eh + 1 ≤ St + min S2a S2b + S3 + Sh + bon := by
  by_contra hno; push Not at hno
  obtain ⟨hA, hB⟩ := hno
  by_cases hb0 : b = 0
  · subst hb0
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] at hA hB <;> linarith
  · have h1 := hGt.resolve_left hb0; have h2' := hGs.resolve_left hb0; have h3 := hbon2 (by omega)
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] at hA hB <;> linarith

/-- `u_t = 3, v_t = 2, V_h = 1`: Case `(1, 3)` wins at `h = 3` (either skip `s₁` or skip `h_rem`!). -/
lemma trig_A_notT_dt32_13_arith {w b Gt Gs Et Eh Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh)
    (hEs_gt : (w - (2 * w + 1 + b) / 4) + bon < Es) :
    let q2 := (2 * w + 1 + b) / 3
    let q3 := (2 * w + 1 + b) / 4
    let q5 := (2 * w + 1 + b) / 6
    let S2 := min (w - q2) ((w - q2) + (Eh + 1 - q5) - (Et - Es - 1))
    let S3 := (w - q3) + Es + Eh + 3 - Et - q5
    Es + 1 ≤ (w + Gt - q3) + S2 + S3 + bon ∨
      Eh + 1 ≤ (w + Gt - q3) + S2 + S3 + (w + Gs - q2) + bon := by
  intro q2 q3 q5 S2 S3
  have h2a : w ≤ (w - q2) + q2 := le_tsub_add
  have h30 : w ≤ (w - q3) + q3 := le_tsub_add
  have h2b : w + Eh + Es + 2 ≤ ((w - q2) + (Eh + 1 - q5) - (Et - Es - 1)) + q2 + q5 + Et := by
    have := s2b_lin_a3 (w := w) (G := 0) (q2 := q2) (qhr := q5) (Eh := Eh) (Et := Et) (Es := Es) (by omega)
    simpa only [add_zero] using this
  exact dt32_case13_core hw3 h3b2 hGt hGs hbon1 hbon2 (Nat.mul_div_le _ 3) (Nat.mul_div_le _ 4)
    (Nat.mul_div_le _ 6) (by omega) hEh_le (by dsimp only [q2] at h2a; linarith only [hEs_lt, h2a])
    (by dsimp only [q3] at h30; linarith only [hEs_gt, h30])
    le_tsub_add le_tsub_add h2a h2b s3b_lin_a3

private lemma dt42_core {w b Gt Gs Q2 Q4 Q6 Et Eh Es bon St S2a S2b S3b Sh : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (h3q : 3 * Q2 ≤ 2 * w + 1 + b) (h5q : 5 * Q4 ≤ 2 * w + 1 + b) (h7q : 7 * Q6 ≤ 2 * w + 1 + b)
    (hEt : Et + 1 ≤ w) (hEh : Eh ≤ Et) (_hEs_lt : Es + w + 1 ≤ Eh + Q2) (hEs_gt : w + bon + 1 ≤ Es + Q4)
    (hSt : w + Gt ≤ St + Q4) (hSh : w + Gs ≤ Sh + Q2)
    (h2a : w ≤ S2a + Q2) (h2b : w + Eh + Es + 2 ≤ S2b + Q2 + Q6 + Et)
    (h3b : w + Es + Eh + 3 ≤ S3b + Q4 + Et + Q6) :
    Eh + 3 ≤ St + min S2a S2b + min S2a S3b + Sh + bon := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h2, h3] <;> linarith
  · have h1 := hGt.resolve_left hb0; have h2' := hGs.resolve_left hb0; have h3' := hbon2 (by omega)
    rcases min_cases S2a S2b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases S2a S3b with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h2, h3] <;> linarith

/-- `u_t = 4, v_t = 2, V_h = 1` (both `y_t ≤ q_2` and Double-triggered): `S2` at layer 2, `S3` at layer 4, skip `h_rem`! -/
lemma trig_A_notT_dt42_unified_arith {w b Gt Gs Et Eh Es bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hGs : b = 0 ∨ b ≤ 6 * Gs + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hEt_le : Et ≤ w - 1) (hEh_le : Eh ≤ Et)
    (hEs_lt : Es + (w - (2 * w + 1 + b) / 3) < Eh)
    (hEs_gt : (w - (2 * w + 1 + b) / 5) + bon < Es) :
    let q2 := (2 * w + 1 + b) / 3
    let q4 := (2 * w + 1 + b) / 5
    let q6 := (2 * w + 1 + b) / 7
    let S2 := min (w - q2) ((w - q2) + (Eh + 1 - q6) - (Et - Es - 1))
    let S3 := min (w - q2) ((w - q4) + Es + Eh + 3 - Et - q6)
    Eh + 3 ≤ (w + Gt - q4) + S2 + S3 + (w + Gs - q2) + bon := by
  intro q2 q4 q6 S2 S3
  have h2a : w ≤ (w - q2) + q2 := le_tsub_add
  have h40 : w ≤ (w - q4) + q4 := le_tsub_add
  have h2b : w + Eh + Es + 2 ≤ ((w - q2) + (Eh + 1 - q6) - (Et - Es - 1)) + q2 + q6 + Et := by
    have := s2b_lin_a3 (w := w) (G := 0) (q2 := q2) (qhr := q6) (Eh := Eh) (Et := Et) (Es := Es) (by omega)
    simpa only [add_zero] using this
  exact dt42_core hw3 h3b2 hGt hGs hbon1 hbon2 (Nat.mul_div_le _ 3) (Nat.mul_div_le _ 5)
    (Nat.mul_div_le _ 7) (by omega) hEh_le (by dsimp only [q2] at h2a; linarith only [hEs_lt, h2a])
    (by dsimp only [q4] at h40; linarith only [hEs_gt, h40])
    le_tsub_add le_tsub_add h2a h2b s3b_lin_a3

/-- `u_t ∈ {3, 4}, v_t = 2`, ZO surplus `w - q_5` at `h_rem` (`w_r.u = 1 ∧ y_r > q` or `U_h = 1`). -/
lemma trig_A_notT_u1_zo_arith {w b Gt u_t bon : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hu_case : u_t = 3 ∨ u_t = 4)
    (hGt : b = 0 ∨ b ≤ 6 * Gt + 1)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) :
    (w - 1) + (if u_t = 3 then 1 else 3) ≤
      (w + Gt - (2 * w + 1 + b) / (u_t + 1)) + (w - (2 * w + 1 + b) / 6) + bon := by
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  rcases hu_case with rfl | rfl
  · rw [if_pos rfl]
    by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hGt.resolve_left hb0; have := hbon2 (by omega); omega
  · rw [if_neg (by norm_num)]
    by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hGt.resolve_left hb0; have := hbon2 (by omega); omega

end Erdos561
