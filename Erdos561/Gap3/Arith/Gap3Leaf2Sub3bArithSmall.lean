module

public import Erdos561.Gap3.Arith.Gap3Leaf2Sub3RegimeBounds

@[expose] public section

set_option linter.unusedVariables false

namespace Erdos561

/-- Subgoal 3b, `smallU`, `C_T = ∅`. -/
theorem sub3b_arith_CT_empty_smallU
    {w r sp t c2 c3 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EA ET UA Sca W2 W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1)) :
    (EA + UA + Dm2 + w + r ≤ t + Sca → U ≤ UA → w + r + U + 2 ≤ c3 + t →
      sp + t + W2 + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 → W3 ≤ w + r + U →
      sp + t + W2 + W3 + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1) := by
  constructor
  · intro h1 h2 h3
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
  · intro h1 h2
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith

/-- Subgoal 3b, `smallU`, Case B (`3 ∈ C_T`, `3 ∈ T_A`, `3 ∉ C_T ∪ T_A`). -/
theorem sub3b_arith_caseB_smallU
    {w r sp t c2 c3 g U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 Sca W2 W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hcaseB : r + g + U + nu + 2 ≤ w)
    (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1)) :
    (g + r + U + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu →
      EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 →
      sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (g + r + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu →
      EA + UA + Dm2 + w + r ≤ t + Sca → U ≤ UA → w + r + U + 2 ≤ c3 + t →
      sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (3 ≤ Dm2 → g + r + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu →
      EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 → W3 ≤ w + r + U →
      (W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) →
      sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2 h3
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
  · intro h1 h2 h3 h4 h5
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
  · intro hD3 h1 h2 h3 h4 hW3
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> rcases hW3 with h3' | h3' | h3' <;> linarith

/-- Subgoal 3b, `smallU`, Case 1+A, `3 ∈ C_T`. -/
theorem sub3b_arith_case1A_smallU_3inCT
    {w r sp t c2 c3 g U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 Sca W2 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + U + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (hHCLOSE : sp + t + tau1 + EC + g ≤ U + e)
    (hHCLOSE_nu : sp + t + EC + g ≤ U + nu + 1)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3)
    (hmb_R23 : w ≤ g + r + U → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3TrappedRegimeBounds w r sp t g U nu_out b2 EC) :
    sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  · have hM := hmb_R23 hR2
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  · have hM := hmb_R23 (by linarith only [hR1])
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith

/-- Subgoal 3b, `smallU`, Case 1+A, `3 ∉ C_T` and `3 ∈ T_A`. -/
theorem sub3b_arith_case1A_smallU_3inTA
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hax1 : ax1 + g + 1 = w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3) (heb3_ub : eb3 ≤ 2 * g + 2)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + w + r ≤ t + Sca) (hU_UA : U ≤ UA) (h3_TA : w + r + U + 2 ≤ c3 + t)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith

set_option maxHeartbeats 400000 in
/-- Helper for `smallU` Case 1+A `3out` (`hatop` branch 1: `full`). -/
private lemma sub3b_arith_case1A_smallU_3out_full
    {w r sp t c2 c3 g ax1 U e tau1 nu_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hax1 : ax1 + g + 1 = w)
    (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hcb3_lo : g + r + 2 ≤ cb3)
    (heb3_1 : cb3 ≤ r + U + eb3)
    (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hA1 : c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith

set_option maxHeartbeats 400000 in
/-- Helper for `smallU` Case 1+A `3out` (`hatop` branch 2: `match`). -/
private lemma sub3b_arith_case1A_smallU_3out_match
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hax1 : ax1 + g + 1 = w)
    (hc3_c2 : c3 ≤ c2)
    (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hnt : nu + tau1 ≤ e)
    (hnu_out_le : nu_out ≤ nu)
    (he_lo_out : nu_out + b2 ≤ e)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hcb3_lo : g + r + 2 ≤ cb3)
    (heb3_1 : cb3 ≤ r + U + eb3)
    (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hA1 : c2 + Sca + sp + t ≤ r + 2 * U + e + 1)
    (hA3 : 2 * c2 + Sca ≤ 2 * w + 1)
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · obtain ⟨hM1, hM2⟩ := hmb_R1 hR1; rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · obtain ⟨hM1, hM2⟩ := hmb_R2 hR1 hR2; rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · have hM := hmb_R3 hR1; rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith

/-- Subgoal 3b, `smallU`, Case 1+A, `3 ∉ C_T ∪ T_A`. -/
theorem sub3b_arith_case1A_smallU_3out
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hax1 : ax1 + g + 1 = w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3) (heb3_ub : eb3 ≤ 2 * g + 2)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1) (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩
  · exact sub3b_arith_case1A_smallU_3out_full hDm2 hsp hax1 hc3_c2 hc2_hi ht_hi hc3t hW2_max hW3_le
      hW3_max hb2_bdef hbdef_Dm2 hnuG hcb3_lo heb3_1 hEA_ET hTA_sum hET3 hU_le hma1 hA1 hreg
  · exact sub3b_arith_case1A_smallU_3out_match hDm2 hsp hax1 hc3_c2 ht_hi hc3t hW2_tau hW2_max
      hW3_le hW3_max hnt hnu_out_le he_lo_out hb2_bdef hbdef_Dm2 hnuG hcb3_lo heb3_1 hEA_ET hTA_sum
      hET1 hET3 hU_le hma1 hA1 hA3 hmb_R1 hmb_R2 hmb_R3 hreg

end Erdos561
