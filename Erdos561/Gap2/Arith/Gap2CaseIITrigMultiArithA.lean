module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArith2

public section

namespace Erdos561

private lemma nat_log2_le_of_lt_pow {M k : ℕ} (hk1 : 1 ≤ k) (hM : M < 2 ^ k) : Nat.log 2 M + 1 ≤ k := by
  by_cases hM0 : M = 0
  · subst hM0; simp; omega
  · have hlt : Nat.log 2 M < k := (Nat.log_lt_iff_lt_pow (by norm_num) hM0).mpr hM
    omega

private lemma nat_log2_add2_lin_6w {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 6 * w) :
    8 * (Nat.log 2 M + 2) ≤ w + 69 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases h8 : 8 ≤ Nat.log 2 M
  · have hpow := Nat.pow_log_le_self 2 hM0
    have haux : ∀ k, 8 ≤ k → 48 * (k + 2) ≤ 2 ^ k + 224 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2n : 256 ≤ 2 ^ n := by
          calc 256 = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [pow_succ]; omega
    have h1 := haux (Nat.log 2 M) h8
    omega
  · omega

/-- Case A2 (`Bad₂ = ∅`, `s₁ = h_rem ∉ c.T`, `V ≤ 2 * w + b`):
`slack(U + V - 2, U, V) ≤ (w - q_{u_t}) + (w + G - q_V) + bonus`, except when `w = 4 ∧ b = 0`. -/
lemma trig_A2_bad2_empty_arith {w b u_t U V G bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w)
    (hut2 : 2 ≤ u_t) (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hM4 : 4 ≤ U + V - 2)
    (hU_hi : U ≤ 2 * w + b) (hV_hi : V ≤ 2 * w + b)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hq_ut : bonus + 2 ≤ (2 * w + 1 + b) / (u_t + 1))
    (hbG : b = 0 ∨ b ≤ 6 * G + 1) :
    (w = 4 ∧ b = 0) ∨
      Nat.log 2 (U + V - 2) + 1 + (if 3 ≤ U + V - 2 ∧ (U - 1 = 1 ∨ V - 1 = 1) then 0 else 1) ≤
        (w - (2 * w + 1 + b) / (u_t + 1)) + (w + G - (2 * w + 1 + b) / (V + 1)) + bonus := by
  by_cases hw4_b0 : w = 4 ∧ b = 0
  · exact Or.inl hw4_b0
  right
  set M := U + V - 2
  have hqu : (2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 3 :=
    Nat.div_le_div_left (by omega) (by omega)
  have hqV : (2 * w + 1 + b) / (V + 1) ≤ (2 * w + 1 + b) / 3 :=
    Nat.div_le_div_left (by omega) (by omega)
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have hM_le : M ≤ 6 * w := by omega
  have hw4 : 4 ≤ w := by omega
  by_cases hw42 : 42 ≤ w
  · have hlog := nat_log2_add2_lin_6w hw3 hM_le
    rcases hbG with hb0 | hG
    · subst hb0; split_ifs <;> omega
    · by_cases hb0 : b = 0
      · subst hb0; split_ifs <;> omega
      · have hbon := hbon2 (by omega)
        split_ifs <;> omega
  · by_cases hw16 : 16 ≤ w
    · have hl8 : Nat.log 2 M + 1 ≤ 8 := nat_log2_le_of_lt_pow (by norm_num) (k := 8) (by norm_num; omega)
      by_cases hV2eq : V = 2
      · rw [if_pos ⟨by omega, Or.inr (by omega)⟩, add_zero]
        rcases hbG with hb0 | hG
        · subst hb0; omega
        · by_cases hb0 : b = 0
          · subst hb0; omega
          · have hbon := hbon2 (by omega); omega
      · have hqV4 : (2 * w + 1 + b) / (V + 1) ≤ (2 * w + 1 + b) / 4 :=
          Nat.div_le_div_left (by omega) (by norm_num)
        rcases hbG with hb0 | hG
        · subst hb0; split_ifs <;> omega
        · by_cases hb0 : b = 0
          · subst hb0; split_ifs <;> omega
          · have hbon := hbon2 (by omega); split_ifs <;> omega
    · by_cases hw8 : 8 ≤ w
      · by_cases hV2eq : V = 2
        · rw [if_pos ⟨by omega, Or.inr (by omega)⟩, add_zero]
          by_cases hM31 : M ≤ 31
          · have hl5 : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_of_lt_pow (by norm_num) (k := 5) (by norm_num; omega)
            rcases hbG with hb0 | hG
            · subst hb0; omega
            · by_cases hb0 : b = 0
              · subst hb0; omega
              · have hbon := hbon2 (by omega); omega
          · have hl6 : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_of_lt_pow (by norm_num) (k := 6) (by norm_num; omega)
            have hw12 : 12 ≤ w := by omega
            rcases hbG with hb0 | hG
            · subst hb0; omega
            · by_cases hb0 : b = 0
              · subst hb0; omega
              · have hbon := hbon2 (by omega); omega
        · have hqV4 : (2 * w + 1 + b) / (V + 1) ≤ (2 * w + 1 + b) / 4 :=
            Nat.div_le_div_left (by omega) (by norm_num)
          by_cases hM63 : M ≤ 63
          · have hl6 : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_of_lt_pow (by norm_num) (k := 6) (by norm_num; omega)
            rcases hbG with hb0 | hG
            · subst hb0; split_ifs <;> omega
            · by_cases hb0 : b = 0
              · subst hb0; split_ifs <;> omega
              · have hbon := hbon2 (by omega); split_ifs <;> omega
          · have hl7 : Nat.log 2 M + 1 ≤ 7 := nat_log2_le_of_lt_pow (by norm_num) (k := 7) (by norm_num; omega)
            have hw13 : 13 ≤ w := by omega
            rcases hbG with hb0 | hG
            · subst hb0; split_ifs <;> omega
            · by_cases hb0 : b = 0
              · subst hb0; split_ifs <;> omega
              · have hbon := hbon2 (by omega); split_ifs <;> omega
      · -- `4 ≤ w ≤ 7`, `¬ (w = 4 ∧ b = 0)`
        have hM38 : M ≤ 38 := by omega
        have hl6 : Nat.log 2 M + 1 ≤ 6 := nat_log2_le_of_lt_pow (by norm_num) (k := 6) (by norm_num; omega)
        by_cases hV2eq : V = 2
        · have hl5 : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_of_lt_pow (by norm_num) (k := 5) (by norm_num; omega)
          rw [if_pos ⟨by omega, Or.inr (by omega)⟩, add_zero]
          by_cases hM15 : M ≤ 15
          · have hl4 : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_of_lt_pow (by norm_num) (k := 4) (by norm_num; omega)
            rcases hbG with hb0 | hG
            · subst hb0; omega
            · by_cases hb0 : b = 0
              · subst hb0; omega
              · have hbon := hbon2 (by omega); omega
          · rcases hbG with hb0 | hG
            · subst hb0; omega
            · by_cases hb0 : b = 0
              · subst hb0; omega
              · have hbon := hbon2 (by omega); omega
        · have hqV4 : (2 * w + 1 + b) / (V + 1) ≤ (2 * w + 1 + b) / 4 :=
            Nat.div_le_div_left (by omega) (by norm_num)
          by_cases hM15 : M ≤ 15
          · have hl4 : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_of_lt_pow (by norm_num) (k := 4) (by norm_num; omega)
            rcases hbG with hb0 | hG
            · subst hb0; split_ifs <;> omega
            · by_cases hb0 : b = 0
              · subst hb0; split_ifs <;> omega
              · have hbon := hbon2 (by omega); split_ifs <;> omega
          · by_cases hM31 : M ≤ 31
            · have hl5 : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_of_lt_pow (by norm_num) (k := 5) (by norm_num; omega)
              by_cases hV5 : 5 ≤ V
              · have hqV6 : (2 * w + 1 + b) / (V + 1) ≤ (2 * w + 1 + b) / 6 :=
                  Nat.div_le_div_left (by omega) (by norm_num)
                have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
                rcases hbG with hb0 | hG
                · subst hb0; split_ifs <;> omega
                · by_cases hb0 : b = 0
                  · subst hb0; split_ifs <;> omega
                  · have hbon := hbon2 (by omega); split_ifs <;> omega
              · have hw6 : 6 ≤ w := by omega
                rcases hbG with hb0 | hG
                · subst hb0; split_ifs <;> omega
                · by_cases hb0 : b = 0
                  · subst hb0; split_ifs <;> omega
                  · have hbon := hbon2 (by omega); split_ifs <;> omega
            · have hw7 : w = 7 := by omega
              rcases hbG with hb0 | hG
              · subst hb0; omega
              · by_cases hb0 : b = 0
                · subst hb0; omega
                · have hbon := hbon2 (by omega); split_ifs <;> omega

/-- Case A2 (`s₁ = h_rem ∉ c.T`, `Bad₂.Nonempty`, `s₂ ∈ c.T`, `6 ≤ s₂`):
either `(u_t = 2 ∧ V = 2 ∧ u₂ + v₂ = 7 ∧ (u₂ = 2 ∨ v₂ = 2) ∧ M = 4)` or
`E_{s₂} + slack(M, U, V) ≤ (w - q_{u_t}) + (w + G - q_V) + 2`. -/
lemma trig_A2_s2_inT_arith {w b u_t U V u₂ v₂ G M : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hb1 : 1 ≤ b)
    (hut2 : 2 ≤ u_t) (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hM4 : 4 ≤ M)
    (hu2 : 2 ≤ u₂) (hv2 : 2 ≤ v₂) (hs6 : 7 ≤ u₂ + v₂)
    (hnotEE : ¬ (Even (u₂ - 1) ∧ Even (v₂ - 1)))
    (hM_lt : M + 2 ≤ u₂ + v₂ - 1)
    (hE2_pos : 1 ≤ (2 * w + 1 + b) / (u₂ + 1) + (2 * w + 1 + b) / (v₂ + 1) - 1 - w)
    (hG : b ≤ 6 * G + 1) :
    (u_t = 2 ∧ V = 2 ∧ u₂ + v₂ = 7 ∧ (u₂ = 2 ∨ v₂ = 2) ∧ M = 4) ∨
      ((2 * w + 1 + b) / (u₂ + 1) + (2 * w + 1 + b) / (v₂ + 1) - 1 - w) +
        (Nat.log 2 M + 1 + (if 3 ≤ M ∧ (U - 1 = 1 ∨ V - 1 = 1) then 0 else 1)) ≤
        (w - (2 * w + 1 + b) / (u_t + 1)) + (w + G - (2 * w + 1 + b) / (V + 1)) + 2 := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
  have h8q : 8 * ((2 * w + 1 + b) / 8) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 8
  have hqu : (2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 3 :=
    Nat.div_le_div_left (by omega) (by omega)
  have hqV : (2 * w + 1 + b) / (V + 1) ≤ (2 * w + 1 + b) / 3 :=
    Nat.div_le_div_left (by omega) (by omega)
  -- First bound `M ≤ 22` (so `log2 M + 1 ≤ 5`), and sharper bounds for `s₂ = 6, 7, 8..23`:
  have hM22 : M ≤ 22 := by
    by_contra hgt; push Not at hgt
    have hs26 : 26 ≤ u₂ + v₂ := by omega
    by_cases h1 : u₂ = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 25 ≤ v₂ + 1) (by omega)
      have h25q : 25 * ((2 * w + 1 + b) / 25) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 25
      rw [h1] at hE2_pos; omega
    · by_cases h2 : v₂ = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 25 ≤ u₂ + 1) (by omega)
        have h25q : 25 * ((2 * w + 1 + b) / 25) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 25
        rw [h2] at hE2_pos; omega
      · have h13 : 13 ≤ u₂ ∨ 13 ≤ v₂ := by omega
        have h14q : 14 * ((2 * w + 1 + b) / 14) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 14
        rcases h13 with h13 | h13
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 14 ≤ u₂ + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₂ + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₂ + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 14 ≤ v₂ + 1) (by omega); omega
  -- Case split on `u_t ≥ 3` vs `V ≥ 3` vs `(u_t = 2 ∧ V = 2)`:
  by_cases hbig : 3 ≤ u_t ∨ 3 ≤ V
  · right
    have hE2_ub : (2 * w + 1 + b) / (u₂ + 1) + (2 * w + 1 + b) / (v₂ + 1) ≤
        (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6 := by
      by_cases h1 : u₂ = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v₂ + 1) (by omega)
        rw [h1]; omega
      · by_cases h2 : v₂ = 2
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u₂ + 1) (by omega)
          rw [h2]; omega
        · rcases (show 4 ≤ u₂ ∨ 4 ≤ v₂ by omega) with h4 | h4
          · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₂ + 1) (by omega)
            have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₂ + 1) (by omega); omega
          · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₂ + 1) (by omega)
            have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₂ + 1) (by omega); omega
    have hsum_q : (2 * w + 1 + b) / (u_t + 1) + (2 * w + 1 + b) / (V + 1) ≤
        (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 4 := by
      rcases hbig with hu3 | hV3
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u_t + 1) (by omega); omega
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ V + 1) (by omega); omega
    by_cases hM7 : M ≤ 7
    · have hl3 : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_of_lt_pow (by norm_num) (k := 3) (by norm_num; omega)
      split_ifs <;> omega
    · have hl5 : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_of_lt_pow (by norm_num) (k := 5) (by norm_num; omega)
      -- When `M ≥ 8`, `u₂ + v₂ ≥ 11`, so `E₂ ≤ q_2 + q_8 - 1 - w`!
      have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
      have hE2_8 : (2 * w + 1 + b) / (u₂ + 1) + (2 * w + 1 + b) / (v₂ + 1) ≤
          (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 9 := by
        by_cases h1 : u₂ = 2
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ v₂ + 1) (by omega)
          rw [h1]; omega
        · by_cases h2 : v₂ = 2
          · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ u₂ + 1) (by omega)
            rw [h2]; omega
          · have h7 : 6 ≤ u₂ ∨ 6 ≤ v₂ := by omega
            rcases h7 with h7 | h7
            · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u₂ + 1) (by omega)
              have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₂ + 1) (by omega); omega
            · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₂ + 1) (by omega)
              have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ v₂ + 1) (by omega); omega
      split_ifs <;> omega
  · -- `u_t = 2 ∧ V = 2` (so `V - 1 = 1`, `if ... = 0`!)
    have hut_eq : u_t = 2 := by omega
    have hV_eq : V = 2 := by omega
    by_cases h25 : u₂ + v₂ = 7 ∧ (u₂ = 2 ∨ v₂ = 2)
    · exact Or.inl ⟨hut_eq, hV_eq, h25.1, h25.2, by omega⟩
    · right
      rw [hut_eq, hV_eq, if_pos ⟨by omega, Or.inr rfl⟩, add_zero]
      -- Either `u₂ + v₂ = 7` with `(3, 4)/(4, 3)`, OR `8 ≤ u₂ + v₂`!
      by_cases hs7 : u₂ + v₂ = 7
      · have hM4_eq : M = 4 := by omega
        have hl3 : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_of_lt_pow (by norm_num) (k := 3) (by norm_num; omega)
        have h34 : (u₂ = 3 ∧ v₂ = 4) ∨ (u₂ = 4 ∧ v₂ = 3) := by omega
        rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · -- `8 ≤ u₂ + v₂`
        by_cases hM7 : M ≤ 7
        · have hl3 : Nat.log 2 M + 1 ≤ 3 := nat_log2_le_of_lt_pow (by norm_num) (k := 3) (by norm_num; omega)
          by_cases h1 : u₂ = 2
          · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ v₂ + 1) (by omega)
            rw [h1]; omega
          · by_cases h2 : v₂ = 2
            · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u₂ + 1) (by omega)
              rw [h2]; omega
            · by_cases h44 : 4 ≤ u₂ ∧ 4 ≤ v₂
              · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₂ + 1) (by omega)
                have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₂ + 1) (by omega); omega
              · have h5 : 5 ≤ u₂ ∨ 5 ≤ v₂ := by omega
                rcases h5 with h5 | h5
                · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u₂ + 1) (by omega)
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₂ + 1) (by omega); omega
                · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₂ + 1) (by omega)
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v₂ + 1) (by omega); omega
        · -- `8 ≤ M ≤ 22`, so `11 ≤ u₂ + v₂`
          by_cases hM15 : M ≤ 15
          · have hl4 : Nat.log 2 M + 1 ≤ 4 := nat_log2_le_of_lt_pow (by norm_num) (k := 4) (by norm_num; omega)
            by_cases h1 : u₂ = 2
            · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 10 ≤ v₂ + 1) (by omega)
              have h10q : 10 * ((2 * w + 1 + b) / 10) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 10
              rw [h1]; omega
            · by_cases h2 : v₂ = 2
              · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 10 ≤ u₂ + 1) (by omega)
                have h10q : 10 * ((2 * w + 1 + b) / 10) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 10
                rw [h2]; omega
              · have h7 : 6 ≤ u₂ ∨ 6 ≤ v₂ := by omega
                rcases h7 with h7 | h7
                · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u₂ + 1) (by omega)
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₂ + 1) (by omega); omega
                · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₂ + 1) (by omega)
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ v₂ + 1) (by omega); omega
          · -- `16 ≤ M ≤ 22`, so `19 ≤ u₂ + v₂`
            have hl5 : Nat.log 2 M + 1 ≤ 5 := nat_log2_le_of_lt_pow (by norm_num) (k := 5) (by norm_num; omega)
            by_cases h1 : u₂ = 2
            · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 18 ≤ v₂ + 1) (by omega)
              have h18q : 18 * ((2 * w + 1 + b) / 18) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 18
              rw [h1] at hE2_pos ⊢; omega
            · by_cases h2 : v₂ = 2
              · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 18 ≤ u₂ + 1) (by omega)
                have h18q : 18 * ((2 * w + 1 + b) / 18) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 18
                rw [h2] at hE2_pos ⊢; omega
              · have h10 : 10 ≤ u₂ ∨ 10 ≤ v₂ := by omega
                have h11q : 11 * ((2 * w + 1 + b) / 11) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 11
                rcases h10 with h10 | h10
                · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 11 ≤ u₂ + 1) (by omega)
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₂ + 1) (by omega); omega
                · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₂ + 1) (by omega)
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 11 ≤ v₂ + 1) (by omega); omega

private lemma bRB_A2_25_fix_core {w b bR bB GR GB G4 x y T : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1) (hG4 : b ≤ 6 * G4 + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : 3 * (w + 1) + 6 * w + 3 * G4 ≤ 3 * (x + y) + 2 * (2 * w + 1 + b))
    (hT : 12 * (T + w + G4 + 2) ≤ 4 * (2 * w + 1 + b) + 3 * (2 * w + 1 + b))
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Case A2 `(2, 5)` fix at `h_trig = 4, h_rem = 5, s₂ = 6`:
when `E_6 ≥ (w - q_2) + (w + G₄ - q_2)`, `w₂ = (2, 5)` achieves `tgt := q_3 - (w + G₄ - q_2) - 2`. -/
lemma trig_A2_s2_25_fix_arith {w b bR bB GR GB G4 x y : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1) (hG4 : b ≤ 6 * G4 + 1)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / 6)
    (hE_lo : (w - (2 * w + 1 + b) / 3) + (w + G4 - (2 * w + 1 + b) / 3) ≤ x + y - 1 - w) :
    let tgt := (2 * w + 1 + b) / 4 - (w + G4 - (2 * w + 1 + b) / 3) - 2
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 6 < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 6 - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · right
    have h3q_hi : 2 * w + 1 + b ≤ 3 * ((2 * w + 1 + b) / 3) + 2 := by omega
    have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
    have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
    have hx_lin : 3 * x ≤ 2 * w + 1 + b := by omega
    have hy_lin : 6 * y ≤ 2 * w + 1 + b := by omega
    have hE_lin : 3 * (w + 1) + 6 * w + 3 * G4 ≤ 3 * (x + y) + 2 * (2 * w + 1 + b) := by omega
    have hT_lin : 12 * (tgt + w + G4 + 2) ≤ 4 * (2 * w + 1 + b) + 3 * (2 * w + 1 + b) := by
      dsimp only [tgt] at ht0 ⊢; omega
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    exact bRB_A2_25_fix_core (by omega) hbRB hG hG4 hx_lin hy_lin hE_lin hT_lin
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)

private lemma bRB_A31_peel2_36_core {w b bR bB GR GB G0 x y T : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1) (hG0 : b ≤ 6 * G0 + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE2 : 3 * (w + 1) + 3 * (w + G0) ≤ 3 * (x + y) + (2 * w + 1 + b))
    (hT : 9 * (T + 2) ≤ 4 * w)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Case A3.1 Peel 2 (`u₁ = 2, 5 ≤ v₁`, `6 ≤ s₁`):
when `E_{s₁} ≥ w + G₀ - q_2`, `w₁` achieves `tgt := (4 * w) / 9 - 2`. -/
lemma trig_A31_peel2_u2_arith {w b bR bB dB GR GB G0 x y : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hdB6 : 6 ≤ dB) (hG : b ≤ 6 * (GR + GB) + 1) (hG0 : b ≤ 6 * G0 + 1)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE2 : w + G0 - (2 * w + 1 + b) / 3 ≤ x + y - 1 - w) :
    let tgt := (4 * w) / 9 - 2
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · right
    have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
    have hy6 : y ≤ (2 * w + 1 + b) / 6 := le_trans hy_hi (Nat.div_le_div_left hdB6 (by norm_num))
    have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
    have hx_lin : 3 * x ≤ 2 * w + 1 + b := by linarith only [hx_hi, h3q]
    have hy_lin : 6 * y ≤ 2 * w + 1 + b := by linarith only [hy6, h6q]
    have hE2_lin : 3 * (w + 1) + 3 * (w + G0) ≤ 3 * (x + y) + (2 * w + 1 + b) := by
      have h1 : (w + G0 - (2 * w + 1 + b) / 3) + (w + 1) ≤ x + y := by
        clear hy_hi hy6 h6q hx_lin hy_lin hG hG0 hbRB ht0; omega
      have h2 : w + G0 ≤ (w + G0 - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
      linarith only [h1, h2, h3q]
    have hT_lin : 9 * (tgt + 2) ≤ 4 * w := by
      have h9q : 9 * ((4 * w) / 9) ≤ 4 * w := Nat.mul_div_le _ 9
      have hsub : tgt + 2 = (4 * w) / 9 := by
        dsimp only [tgt] at ht0 ⊢; clear hy_hi hy6 h6q h3q hx_hi hE2 hG hG0 hbRB hE2_lin; omega
      linarith only [h9q, hsub]
    have hbase := smart_div_bRB_choice (dR := 3) (dB := 6) (w := w) (bR := bR) (bB := bB)
      (GR := GR) (GB := GB) (x := x) (y := y) (tgt := tgt)
      (by norm_num) (by norm_num)
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by linarith only [hx_lo, Nat.zero_le GR]) (by linarith only [hy_lo, Nat.zero_le GB]) (fun hR hB =>
        bRB_A31_peel2_36_core (by linarith only [h3b]) hbRB hG hG0 hx_lin hy_lin hE2_lin hT_lin
          (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB))
    exact lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB6 hbase

private lemma bRB_A31_peel2_45_core {w b bR bB GR GB G0 x y T : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (_hbRB : bR + bB ≤ b)
    (_hG : b ≤ 6 * (GR + GB) + 1) (hG0 : b ≤ 6 * G0 + 1)
    (hx : 4 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE2 : 3 * (w + 1) + 3 * (w + G0) ≤ 3 * (x + y) + (2 * w + 1 + b))
    (_hT : 9 * (T + 2) ≤ 4 * w)
    (hR : BRBFailLin w bR 4 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Case A3.1 Peel 2 (`3 ≤ u₁, 4 ≤ v₁`, `6 ≤ s₁`):
when `E_{s₁} ≥ w + G₀ - q_2`, `w₁` achieves `tgt := (4 * w) / 9 - 2`. -/
lemma trig_A31_peel2_ge3_arith {w b bR bB dR dB GR GB G0 x y : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hdR4 : 4 ≤ dR) (hdB5 : 5 ≤ dB) (hG : b ≤ 6 * (GR + GB) + 1) (hG0 : b ≤ 6 * G0 + 1)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE2 : w + G0 - (2 * w + 1 + b) / 3 ≤ x + y - 1 - w) :
    let tgt := (4 * w) / 9 - 2
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · right
    have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
    have hx4 : x ≤ (2 * w + 1 + b) / 4 := le_trans hx_hi (Nat.div_le_div_left hdR4 (by norm_num))
    have hy5 : y ≤ (2 * w + 1 + b) / 5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by norm_num))
    have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
    have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
    have hx_lin : 4 * x ≤ 2 * w + 1 + b := by linarith only [hx4, h4q]
    have hy_lin : 5 * y ≤ 2 * w + 1 + b := by linarith only [hy5, h5q]
    have hE2_lin : 3 * (w + 1) + 3 * (w + G0) ≤ 3 * (x + y) + (2 * w + 1 + b) := by
      have h1 : (w + G0 - (2 * w + 1 + b) / 3) + (w + 1) ≤ x + y := by
        clear hx_hi hy_hi hx4 hy5 h4q h5q hx_lin hy_lin hG hG0 hbRB ht0; omega
      have h2 : w + G0 ≤ (w + G0 - (2 * w + 1 + b) / 3) + (2 * w + 1 + b) / 3 := le_tsub_add
      linarith only [h1, h2, h3q]
    have hT_lin : 9 * (tgt + 2) ≤ 4 * w := by
      have h9q : 9 * ((4 * w) / 9) ≤ 4 * w := Nat.mul_div_le _ 9
      have hsub : tgt + 2 = (4 * w) / 9 := by
        dsimp only [tgt] at ht0 ⊢; clear hx_hi hy_hi hx4 hy5 h4q h5q h3q hE2 hG hG0 hbRB hE2_lin; omega
      linarith only [h9q, hsub]
    have hbase := smart_div_bRB_choice (dR := 4) (dB := 5) (w := w) (bR := bR) (bB := bB)
      (GR := GR) (GB := GB) (x := x) (y := y) (tgt := tgt)
      (by norm_num) (by norm_num)
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by linarith only [hbRB, h3b, Nat.zero_le bR, Nat.zero_le bB])
      (by linarith only [hx_lo, Nat.zero_le GR]) (by linarith only [hy_lo, Nat.zero_le GB]) (fun hR hB =>
        bRB_A31_peel2_45_core (by linarith only [h3b]) hbRB hG hG0 hx_lin hy_lin hE2_lin hT_lin
          (brbFail_to_lin (Nat.mul_div_le _ 4) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB))
    exact lift_bRB_div (by norm_num) (by norm_num) hdR4 hdB5 hbase

private lemma bRB_A31_peel1_v3_core {w b bR bB GR GB x y T : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 2 * w + 2 + b ≤ 3 * x) (hy : 4 * w + 10 ≤ 9 * y) (hT : 2 * T + 3 ≤ b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 4 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Case A3.1 Peel 1 (`v_t = 3`, `h_trig = 4`, `sl = 1`):
when `q_2 < x`, `(4 * w) / 9 + 2 ≤ y`, and `E_{s₁} ≤ (b - 1) / 2`, `w_trig` achieves `E_{s₁} - 1`. -/
lemma trig_A31_peel1_v3_arith {w b bR bB GR GB x y E : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1)
    (hx_gt : (2 * w + 1 + b) / 3 < x) (hy_lo : (4 * w) / 9 + 2 ≤ y)
    (hE_hi : E ≤ (b - 1) / 2) :
    let tgt := E - 1
    tgt = 0 ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 4 < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 4 - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  · right
    have hx_lin : 2 * w + 2 + b ≤ 3 * x := by omega
    have hy_lin : 4 * w + 10 ≤ 9 * y := by omega
    have hT_lin : 2 * tgt + 3 ≤ b := by dsimp only [tgt] at ht0 ⊢; omega
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    exact bRB_A31_peel1_v3_core (by omega) hbRB hG hx_lin hy_lin hT_lin
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 4) hB)

private lemma bRB_A31_peel1_v4_core {w b bR bB GR GB x y T : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 2 * w + 2 + b ≤ 3 * x) (hy : 4 * w + 10 ≤ 9 * y) (hT : 2 * T ≤ b + 1)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Case A3.1 Peel 1 (`v_t = 4`, `h_trig = 5`, `sl = 3`):
when `q_2 < x`, `(4 * w) / 9 + 2 ≤ y`, and `E_{s₁} ≤ (b - 1) / 2`, `w_trig` achieves `E_{s₁} + 1`. -/
lemma trig_A31_peel1_v4_arith {w b bR bB GR GB x y E : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1)
    (hx_gt : (2 * w + 1 + b) / 3 < x) (hy_lo : (4 * w) / 9 + 2 ≤ y)
    (hE_hi : E ≤ (b - 1) / 2) :
    let tgt := E + 1
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 5 < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 5 - t) := by
  intro tgt
  have hx_lin : 2 * w + 2 + b ≤ 3 * x := by omega
  have hy_lin : 4 * w + 10 ≤ 9 * y := by omega
  have hT_lin : 2 * tgt ≤ b + 1 := by dsimp only [tgt]; omega
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_A31_peel1_v4_core (by omega) hbRB hG hx_lin hy_lin hT_lin
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

/-- For `v_t ≥ 5`, `(2 * w + 1 + b) / (v_t + 1) < (4 * w) / 9 + 2`, so Peel 2 covers 100% of `v_t ≥ 5`. -/
lemma trig_A31_vge5_lt_C {w b v_t : ℕ} (h3b : 3 * b < 2 * w) (hv5 : 5 ≤ v_t) :
    (2 * w + 1 + b) / (v_t + 1) < (4 * w) / 9 + 2 := by
  have hq : (2 * w + 1 + b) / (v_t + 1) ≤ (2 * w + 1 + b) / 6 :=
    Nat.div_le_div_left (by omega) (by norm_num)
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  omega

/-- Peel 2 closure arithmetic when `u_t = 2, y_t ≤ q_{v_t} ≤ q_3` and `5 ≤ z₁`:
`q_{v_t} - 1 ≤ (w + G - q_{z₁}) + bonus`. -/
lemma trig_A_peel2_zge5_arith {w b v_t z₁ G bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hv3 : 3 ≤ v_t) (hz5 : 5 ≤ z₁)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) (hbG : b = 0 ∨ b ≤ 6 * G + 1) :
    (2 * w + 1 + b) / (v_t + 1) - 1 ≤ (w + G - (2 * w + 1 + b) / (z₁ + 1)) + bonus := by
  have hqv : (2 * w + 1 + b) / (v_t + 1) ≤ (2 * w + 1 + b) / 4 :=
    Nat.div_le_div_left (by omega) (by norm_num)
  have hqz : (2 * w + 1 + b) / (z₁ + 1) ≤ (2 * w + 1 + b) / 6 :=
    Nat.div_le_div_left (by omega) (by norm_num)
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  rcases hbG with hb0 | hG
  · subst hb0; omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have hbon := hbon2 (by omega); omega

/-- Case A3.1 Peel 1 direct closure for `v_t ≥ 8` (`s₁ ≥ v_t + 3`, `u₁ + v₁ ≥ v_t + 4`):
`E₁ + (Nat.log 2 v_t + 1) ≤ (w + G0 - q_2) + 2` holds unconditionally! -/
lemma trig_A31_vge8_peel1_arith {w b G0 v_t u₁ v₁ E₁ : ℕ}
    (h3b : 3 * b < 2 * w) (hG0 : b ≤ 6 * G0 + 1)
    (hv8 : 8 ≤ v_t) (hu2 : 2 ≤ u₁) (hv2 : 2 ≤ v₁) (hsum : v_t + 4 ≤ u₁ + v₁)
    (hqvt : 2 ≤ (2 * w + 1 + b) / (v_t + 1)) (hE1_pos : 1 ≤ E₁)
    (hE1_ub : E₁ ≤ (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) - 1 - w) :
    E₁ + (Nat.log 2 v_t + 1) ≤ (w + G0 - (2 * w + 1 + b) / 3) + 2 := by
  have hqv_mul : 2 * (v_t + 1) ≤ 2 * w + 1 + b := by
    have := Nat.mul_div_le (2 * w + 1 + b) (v_t + 1); nlinarith
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  -- First show `u₁ = 2 ∨ v₁ = 2` (since `u₁, v₁ ≥ 3` with `u₁ + v₁ ≥ 12` forces `q_{u₁} + q_{v₁} ≤ w + 1`).
  have h2_or : u₁ = 2 ∨ v₁ = 2 := by
    by_contra hno; push Not at hno
    have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
    have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
    have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
    have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
    have h10q : 10 * ((2 * w + 1 + b) / 10) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 10
    have hq_sum_le : (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) ≤ w + 1 := by
      by_cases hu3 : u₁ = 3
      · have h1 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by norm_num)
        have h2 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 10 ≤ v₁ + 1) (by norm_num)
        linarith only [h1, h2, h4q, h10q, h3b]
      · by_cases hv3 : v₁ = 3
        · have h1 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 10 ≤ u₁ + 1) (by norm_num)
          have h2 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by norm_num)
          linarith only [h1, h2, h4q, h10q, h3b]
        · by_cases hu4 : u₁ = 4
          · have h1 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by norm_num)
            have h2 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ v₁ + 1) (by norm_num)
            linarith only [h1, h2, h5q, h9q, h3b]
          · by_cases hv4 : v₁ = 4
            · have h1 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ u₁ + 1) (by norm_num)
              have h2 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by norm_num)
              linarith only [h1, h2, h5q, h9q, h3b]
            · have h1 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u₁ + 1) (by norm_num)
              have h2 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v₁ + 1) (by norm_num)
              linarith only [h1, h2, h6q, h3b]
    omega
  have hE1_le : E₁ ≤ (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / (v_t + 3) - 1 - w := by
    rcases h2_or with rfl | rfl
    · have h2 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : v_t + 3 ≤ v₁ + 1) (by omega)
      omega
    · have h1 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : v_t + 3 ≤ u₁ + 1) (by omega)
      omega
  by_cases h16 : v_t < 16
  · have hl : Nat.log 2 v_t + 1 ≤ 4 := nat_log2_le_of_lt_pow (by norm_num) (by omega)
    have hq11 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 11 ≤ v_t + 3) (by norm_num)
    have h11q : 11 * ((2 * w + 1 + b) / 11) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 11
    omega
  · by_cases h32 : v_t < 32
    · have hl : Nat.log 2 v_t + 1 ≤ 5 := nat_log2_le_of_lt_pow (by norm_num) (by omega)
      have hq19 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 19 ≤ v_t + 3) (by norm_num)
      have h19q : 19 * ((2 * w + 1 + b) / 19) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 19
      omega
    · by_cases h64 : v_t < 64
      · have hl : Nat.log 2 v_t + 1 ≤ 6 := nat_log2_le_of_lt_pow (by norm_num) (by omega)
        have hq35 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 35 ≤ v_t + 3) (by norm_num)
        have h35q : 35 * ((2 * w + 1 + b) / 35) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 35
        omega
      · by_cases h128 : v_t < 128
        · have hl : Nat.log 2 v_t + 1 ≤ 7 := nat_log2_le_of_lt_pow (by norm_num) (by omega)
          have hq67 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 67 ≤ v_t + 3) (by norm_num)
          have h67q : 67 * ((2 * w + 1 + b) / 67) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 67
          omega
        · have hl_lin := nat_log2_add2_lin_6w (M := v_t) (w := w) (by omega) (by omega)
          have hq131 := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 131 ≤ v_t + 3) (by norm_num)
          have h131q : 131 * ((2 * w + 1 + b) / 131) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 131
          omega

end Erdos561
