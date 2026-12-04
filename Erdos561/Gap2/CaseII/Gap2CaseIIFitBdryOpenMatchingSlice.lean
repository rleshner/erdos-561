module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingObstruction
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenDoubleTop

public section

namespace Erdos561

private lemma three_mass {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (hn : ¬IsZOCovered c h)
    (bound : layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (hu : 2 ≤ U) (three : 3≤V) : w.a'.length+6+2*(w.W₂+c.X.card) ≤ w.W₁ := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have x2 : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  have budget : countGe w.a' U+w.a'.length ≤ w.w_star := by
    linarith only [countGe_antitone_nat w.a' hu,x2,fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO,
      Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
  have hd : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun q =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,q.trans (Nat.le_add_right ..)⟩)
  have ypos : w.a'.length+2 ≤ countGe w.b' V := by
    have both : 1 ≤ countGe w.a' U+countGe w.b' V := by
      by_contra hn
      have ze := Nat.eq_zero_of_not_pos hn
      have bad := bound
      rw [ze,Nat.zero_sub,Nat.add_zero] at bad
      linarith only [bad,hd,Nat.zero_le w.w_star]
    linarith only [budget,hd,bound,Nat.sub_add_cancel both]
  have y3 : w.a'.length+2 ≤ countGe w.b' 3 := ypos.trans (countGe_antitone_nat w.b' three)
  let P := w.W₂+c.X.card
  have drop : countGe w.b' 3 + P=countGe w.b 3 := by
    change w.a'.length+2 ≤ countGe (w.b.drop P) 3 at y3
    change countGe (w.b.drop P) 3+P=countGe w.b 3
    rw [ns_countGe_drop_antitone w.hb.2.2] at y3 ⊢
    exact Nat.sub_add_cancel (by omega)
  have len : w.a'.length+w.W₁=w.a.length := by
    have pos := isValidSeq_length_pos w.ha'
    change 1 ≤ (w.a.drop w.W₁).length at pos
    change (w.a.drop w.W₁).length+w.W₁=w.a.length
    rw [List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have cpw := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at cpw
  change w.a'.length+6+2*P ≤ w.W₁
  linarith only [y3,drop,len,cpw]

/-- If both thresholds of a violating slice are at least two and the blue
threshold is at least three, the original matching bound requires substantial
component mass preceding the short red list. -/
theorem fitBdry_violating_three_mass {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h)
    (three : 3 ≤ z.V) : w.a'.length+6+2*(w.W₂+c.X.card) ≤ w.W₁ := by
  exact three_mass top w o z.hnotZO z.hbound z.hU three

/-- With one distinguished component, every violating slice has blue degree
threshold one or two, independently of its trapped height and the red threshold. -/
theorem fitBdry_single_violating_blue_le_two {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h)
    (single : c.Ks.length=1) : z.V ≤ 2 := by
  by_contra! high
  have req := fitBdry_violating_three_mass top w o z high
  rw [(fitBdry_single_rest_zero w single).1] at req
  linarith only [req,Nat.zero_le w.a'.length,Nat.zero_le (w.W₂+c.X.card)]

end Erdos561
