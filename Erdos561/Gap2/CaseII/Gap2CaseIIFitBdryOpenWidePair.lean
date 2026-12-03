module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetComponents

public section

open Finset
open scoped Classical

namespace Erdos561

/-- A triggered blue packing retains the savings on every other component. -/
theorem fitBdry_open_wide_gain_at {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ U V L : ℕ} (w : TrappedWitness ctx h₀) (hL : 2 ≤ L) (hU : L ≤ U) (hV : 2 ≤ V)
    (hB : L ≤ V ∨ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁=∅)
    (hy : gap2Q w.w_star w.b_star V < countGe w.b' V) (hx : 1 ≤ countGe w.a' U) :
    countGe w.a' U+countGe w.b' V+(w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+
      ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card/2-(K.card+bdryDef ctx.G ctx.D K)/(L+1))) ≤
      w.w_star+1+tauAB ctx.H (U-1) (V-1) := by
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/(L+1)
  let rest := ctx.Ks.toFinset.erase w.K_star
  let B := rest \ w.Ks₁
  let p := (w.K_star.card + noTrigBCap w.b_star U V)/(V+1)
  let m := starPackCapGe (w.b.drop ctx.X.card) V (w.K_star.card + noTrigBCap w.b_star U V)
  have hm : m ≤ p := starPackCapGe_le_div ..
  let R := ∑ K ∈ w.Ks₁, q K
  let Q := ∑ K ∈ B, q K
  have qle (K : Finset (Fin ctx.N)) (hm : K ∈ ctx.Ks) : q K ≤ K.card/2 :=
    (Nat.div_le_div_left (by omega : 3 ≤ L+1) (by decide)).trans (fitBdry_budget_q_other hm)
  have Rle : R ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    qle _ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))))
  have Qle : Q ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    qle _ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)))
  have hsum : (∑ K ∈ rest, (K.card/2 - q K))+R+Q = w.W₁+w.W₂ := by
    have hparts := Finset.sum_sdiff (f := q) w.hKs₁
    have hparts' := Finset.sum_sdiff (f := fun K => K.card/2) w.hKs₁
    change Q+R = ∑ K ∈ rest, q K at hparts
    change w.W₂+w.W₁ = ∑ K ∈ rest, K.card/2 at hparts'
    rw [Nat.add_assoc, Nat.add_comm R Q, hparts, ← Finset.sum_add_distrib]
    calc ∑ K ∈ rest, (K.card/2-q K+q K) = ∑ K ∈ rest, K.card/2 :=
      Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel
        (qle _ (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))))
      _ = w.W₁+w.W₂ := by rw [← hparts', Nat.add_comm]
  have hqfull : p ≤ gap2Q w.w_star w.b_star V := by
    change (w.K_star.card+noTrigBCap w.b_star U V)/(V+1) ≤ (2*w.w_star+1+w.b_star)/(V+1)
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have hw : p ≤ w.w_star := by
    have hq := gap2Q_mul_le w.w_star w.b_star 2
    have hb := fitBdry_bstar_lt_wstar htop w
    linarith only [hqfull,gap2Q_anti w.w_star w.b_star hV,hq,hb]
  have hca : countGe w.a U = w.W₁ + countGe w.a' U := by
    have hd := ns_countGe_drop_antitone w.ha.2.2 w.W₁ U
    change countGe w.a' U = countGe w.a U-w.W₁ at hd
    have hp : w.W₁ ≤ countGe w.a U := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hx,hd]
    linarith only [hd,Nat.sub_add_cancel hp]
  have hcb : countGe (w.b.drop ctx.X.card) V = w.W₂ + countGe w.b' V := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) V
    change countGe w.b' V = countGe w.b V-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b V := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hy,hd,Nat.zero_le (gap2Q w.w_star w.b_star V)]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card V]
    have hpX : ctx.X.card ≤ countGe w.b V := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hK => sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  let C := ∑ K ∈ B, (K.card+bdryDef ctx.G ctx.D K)/(V+1)
  have hCQ : C ≤ Q := by
    rcases hB with hv | he
    · exact Finset.sum_le_sum (fun K _ => Nat.div_le_div_left (Nat.succ_le_succ hv) (Nat.succ_pos L))
    · change B=∅ at he
      simp only [C,Q,he,sum_empty,le_refl]
  have hB : m+C < countGe (w.b.drop ctx.X.card) V := by linarith only [hm,hqfull,hy,hcb,hCQ,Qle]
  let A := ∑ K ∈ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(U+1)
  have hAR : A ≤ R := Finset.sum_le_sum (fun K _ => Nat.div_le_div_left (Nat.succ_le_succ hU) (Nat.succ_pos L))
  have hA : A < countGe w.a U := by linarith only [hAR,Rle,hca,hx]
  have hτ := lemma43_multi_smart_symm w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁
    (X := ctx.X) hbf (le_trans (by omega : 1 ≤ L) hU) hV (Nat.zero_le w.K_star.card)
    (by simpa only [Nat.sub_zero, m, C, B, rest, TrappedWitness.b_star, Nat.reduceAdd] using hB)
    (by simpa only [Nat.add_zero] using hA)
  change countGe w.a U + countGe (w.b.drop ctx.X.card) V ≤ m+A+C+0+1+tauAB ctx.H (U-1) (V-1) at hτ
  change countGe w.a' U+countGe w.b' V+(w.w_star-p+∑ K ∈ rest, (K.card/2-q K)) ≤ _
  linarith only [hτ,hca,hcb,hsum,hAR,hCQ,hm,Nat.sub_add_cancel hw]

/-- A triggered blue packing retains the savings on every other component. -/
theorem fitBdry_open_wide_gain {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ U V : ℕ} (w : TrappedWitness ctx h₀) (hU : 2 ≤ U) (hV : 2 ≤ V)
    (hy : gap2Q w.w_star w.b_star V < countGe w.b' V) (hx : 1 ≤ countGe w.a' U) :
    countGe w.a' U+countGe w.b' V+(w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+fitBdry_budget_other_credit w) ≤
      w.w_star+1+tauAB ctx.H (U-1) (V-1)  :=
  fitBdry_open_wide_gain_at htop w (L := 2) le_rfl hU hV (Or.inl hV) hy hx

/-- The balanced `(2,2)` split also saves half of the distinguished boundary. -/
theorem fitBdry_open_wide_pair_gain {ctx : CaseIICtx} (top : CaseIITopData ctx)
    {j : ℕ} (w : TrappedWitness ctx j) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hx : 1 ≤ countGe w.a' 2) : countGe w.a' 2+countGe w.b' 2+fitBdry_budget_component_credit w ≤
      w.w_star+1+tauAB ctx.H 1 1 :=
  fitBdry_open_wide_gain top w (U := 2) le_rfl le_rfl hy hx

end Erdos561
