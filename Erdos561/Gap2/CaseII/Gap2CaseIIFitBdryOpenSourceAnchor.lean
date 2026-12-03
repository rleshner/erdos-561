module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingExtremeTail
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointPay
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree

public section

open Finset

namespace Erdos561

private theorem source_overflow {c : CaseIICtx} {j : ℕ}
    {w z : TrappedWitness c j} (o : FitBdryOneFitOverflow w)
    (k : z.K_star = w.K_star) (hu : z.u = 1) (long : z.w_star < z.b'.length) :
    FitBdryOneFitOverflow z := by
  have vj : z.v = j := by linarith only [hu, z.huv]
  have anchor := fitBdry_open_mixed_anchor_eq z hu
  have fit : excessSum z.a' + 2 * z.a'.length ≤ z.K_star.card := by
    by_contra! nf
    have yp := z.hyv_lo
    change 2 ≤ countGe z.b' z.v at yp
    rw [vj] at yp
    have ob := caseII_u43_m_obstruction_symm z.ha z.hb z.hArr z.hK z.hKs₁ z.hh_bounds.1
      (by omega : 1 ≤ countGe z.b' j) nf
    change z.a'.length + countGe z.b' j ≤ starPackCap z.a' z.K_star.card + 1 + tauAB c.H 0 (j - 1) at ob
    rw [z.hK_card] at ob
    have pack := starPackCap_le_half z.ha' z.w_star
    exact o.hnotZO ⟨0, j - 1, Nat.zero_add _, Or.inl rfl, by omega⟩
  have large : z.K_star.card < 2 * z.b'.length + excessSum z.b' := by
    linarith only [z.hK_card, long, Nat.zero_le (excessSum z.b')]
  exact ⟨hu, fit, o.hnotZO, fun t ht => k ▸ o.hK_max t ht, large, long⟩

/-- Transfer the trapped boundary to a source carrying the required red
threshold. The transfer preserves the anchor width and can only improve
the pure blue bound above the anchor. -/
theorem fitBdry_extreme_supported_anchor {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length = 1)
    (hj : 3 ≤ j) (big : w.w_star + 2 ≤ countGe w.b' 2) :
    ∀ {U : ℕ}, (∃ A B : List ℕ, (A, B) ∈ c.F ∧ 1 ≤ countGe A U ∧ A.length ≤ w.w_star) →
    ∃ z : TrappedWitness c j, z.K_star = w.K_star ∧ FitBdryOneFitOverflow z ∧ 1 ≤ countGe z.a' U ∧
      gap2Q z.w_star z.b_star 2 < countGe z.b' 2 ∧
      (∀ h, w.a'.length + countGe w.b' h ≤ z.a'.length + countGe z.b' h) ∧
      (∀ h, h ≤ j → w.a'.length + countGe w.b' h = z.a'.length + countGe z.b' h) := by
  intro U src
  have bz := fitBdry_single_boundary_zero top w single
  have trig : gap2Q w.w_star w.b_star 2 < countGe w.b' 2 := by
    rw [bz, gap2Q]; omega
  by_cases pos : 1 ≤ countGe w.a' U
  · exact ⟨w, rfl, o, pos, trig, fun _ => le_rfl, fun _ _ => rfl⟩
  obtain ⟨A, B, mem, ap, alen⟩ := src
  obtain ⟨z1, z2⟩ := fitBdry_single_rest_zero w single
  obtain ⟨i, hi, wa, wb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t, ht, at', bt⟩ := fitBdry_source_drops top.hk0 mem
  have adef : w.a' = c.n.drop i := by
    change w.a.drop w.W₁=_; rw [z1, List.drop_zero, wa]
  have bdef : w.b' = c.m.drop ((c.d - i) + c.X.card) := by
    change w.b.drop (w.W₂ + c.X.card)=_; rw [z2, Nat.zero_add, wb, List.drop_drop]
  have order : t ≤ i := by
    rw [at', ns_countGe_drop_antitone c.hn.2.2] at ap
    rw [adef, ns_countGe_drop_antitone c.hn.2.2] at pos
    omega
  let e := i - t
  have dif : i = t + e := by dsimp only [e]; omega
  have lens : A.length = w.a'.length + e := by
    have p := isValidSeq_length_pos w.ha'
    rw [at', adef, List.length_drop, List.length_drop]
    rw [adef, List.length_drop] at p
    omega
  have bd : B.drop c.X.card = w.b'.drop e := by
    rw [bt, bdef, List.drop_drop, List.drop_drop]
    congr 1
    have h := c.hS i hi
    omega
  have counts (h) : countGe (B.drop c.X.card) h = countGe w.b' h - e := by
    rw [bd, ns_countGe_drop_antitone w.hb'.2.2]
  have vj : w.v = j := by linarith only [w.huv, o.hu1]
  have xp : c.X.card + 2 ≤ w.a'.length := by
    have p := w.hxu_lo
    change c.X.card + 2 ≤ countGe w.a' w.u at p
    rwa [o.hu1, countGe_one_eq_length w.ha'] at p
  have yp : countGe w.b' j ≤ w.w_star - c.X.card := by
    have p := w.hyv_hi
    change countGe w.b' w.v ≤ w.w_star - c.X.card at p
    rwa [vj] at p
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have needed : w.w_star + 2 ≤ w.a'.length + countGe w.b' j := by
    have p := isValidSeq_length_pos w.ha'
    omega
  have eql : A.length + countGe (B.drop c.X.card) j = w.a'.length + countGe w.b' j := by
    rw [counts, lens]
    omega
  have ad := (c.hF_val _ mem).1
  have xa : countGe (A.drop w.W₁) w.u = A.length := by rw [z1, List.drop_zero, o.hu1, countGe_one_eq_length ad]
  have yb (h) : countGe (B.drop (w.W₂ + c.X.card)) h = countGe (B.drop c.X.card) h := by rw [z2, Nat.zero_add]
  have olda : countGe w.a' w.u = w.a'.length := by rw [o.hu1, countGe_one_eq_length w.ha']
  let z : TrappedWitness c j := {
    w with a := A, b := B, hmem := mem,
           hxu_lo := by change _ ≤ countGe (A.drop w.W₁) w.u; rw [xa]; omega
           hxu_hi := by change countGe (A.drop w.W₁) w.u ≤ w.w_star; rwa [xa]
           hyv_lo := by change _ ≤ countGe (B.drop (w.W₂ + c.X.card)) w.v; rw [yb, vj]; omega
           hyv_hi := by change countGe (B.drop (w.W₂ + c.X.card)) w.v ≤ w.w_star - c.X.card; rw [yb, vj, counts]; omega
           hWh := by
             change _ = _ + (countGe (A.drop w.W₁) w.u + countGe (B.drop (w.W₂ + c.X.card)) w.v - 1)
             rw [xa, yb, vj, eql]
             have h := w.hWh
             change _ = _ + (countGe w.a' w.u + countGe w.b' w.v - 1) at h
             rwa [olda, vj] at h
           hW'_lt := by
             change _ < countGe (A.drop w.W₁) w.u + countGe (B.drop (w.W₂ + c.X.card)) w.v - 1
             rw [xa, yb, vj, eql]
             have h := w.hW'_lt
             change _ < countGe w.a' w.u + countGe w.b' w.v - 1 at h
             rwa [olda, vj] at h }
  have az : z.a' = A := by change A.drop w.W₁ = A; rw [z1, List.drop_zero]
  have byz : z.b' = B.drop c.X.card := by change B.drop (w.W₂ + c.X.card)=_; rw [z2, Nat.zero_add]
  have bpack := (fitBdry_open_anchor_large top w o (by omega)).2.1
  have pack := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans bpack
  have huge : gap2Q z.w_star z.b_star 2 < countGe z.b' 2 := by
    change gap2Q w.w_star w.b_star 2 < _
    rw [bz, gap2Q, byz, counts]
    omega
  have long := fitBdry_match_counts_single top w o hj (big.trans (Nat.le_add_left ..))
    (fitBdry_open_anchor_large top w o (by omega)).2.2.1 single
  have remaining : z.w_star < z.b'.length := by
    change w.w_star < z.b'.length
    rw [byz, bd, List.length_drop]
    omega
  refine ⟨z, rfl, source_overflow o rfl o.hu1 remaining, az ▸ ap, huge, ?_, ?_⟩
  · intro h
    rw [az, byz, counts, lens]
    omega
  · intro h hh
    rw [az, byz, counts, lens]
    have le := countGe_antitone_nat w.b' hh
    omega

/-- The mixed third layer and a pure higher tail close even when the original
red residual has no two-star. The top source supplies another anchor. -/
theorem fitBdry_extreme_single_pure_tail {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length = 1)
    (hj : 3 ≤ j) (big : w.w_star + 2 ≤ countGe w.b' 2)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (bad : FitBdryViolatingSlice w 3)
    (tail : ∀ h ∈ Icc 4 c.D, ¬IsZOCovered c h →
      layerW c.F h + w.w_star ≤ c.Δ+(w.a'.length + countGe w.b' h - 1)) : c.Goal := by
  obtain ⟨A, B, mem, ap, _, _, alen, _⟩ := fitBdry_extreme_top_shape top w o single hj big
  obtain ⟨z, k, oz, hx, hit, pure, eqlo⟩ := fitBdry_extreme_supported_anchor top w o single hj big
    ⟨A, B, mem, ap, alen⟩
  have same : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) k
  have purez (h : ℕ) (hh : h ∈ Icc 4 c.D) (hn : ¬IsZOCovered c h) :
      layerW c.F h + z.w_star ≤ c.Δ+(z.a'.length + countGe z.b' h - 1) := by
    rw [same]
    exact (tail h hh hn).trans (Nat.add_le_add_left (Nat.sub_le_sub_right (pure h) 1) _)
  obtain ⟨U, V, up, vp, eq, bound⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 z hno bad.hh bad.hnotZO
  rcases (show U = 1 ∧ V = 3 ∨ U = 2 ∧ V = 2 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [countGe_one_eq_length z.ha'] at bound
    rw [same, ←eqlo 3 hj] at bound
    have hs' : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
    have small := (fitBdry_open_multi_anchor_bound w hs' bad.hnotZO bound).1
    have gt := bad.hgt
    omega
  · exact fitBdry_open_joint_close top z oz hit hx
      (fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top z hno hit)) bound purez

lemma fitBdry_tau_after_isolate {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N)) (a b : ℕ) :
    tauAB G a b ≤ tauAB (deleteVertsEdges G X) a b + X.card := by
  obtain ⟨Y, col, eq⟩ := exists_min_tauAB (deleteVertsEdges G X) a b
  have union : deleteVertsEdges (deleteVertsEdges G X) Y = deleteVertsEdges G (X∪Y) := by
    ext u v
    simp only [deleteVertsEdges, mem_union, not_or]
    tauto
  rw [union] at col
  have bound := tauAB_le_of_coloring col
  linarith only [bound, card_union_le X Y, eq]

/-- A source with more red stars than can fit in the component at the
mixed threshold leaves half the component weight available for the tail. -/
theorem fitBdry_extreme_red_gain {c : CaseIICtx} {j M r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (single : c.Ks.length = 1) (high : 3 ≤ M)
    {A B : List ℕ} (source : (A, B) ∈ c.F) (blue : 1 ≤ countGe B 2)
    (red : gap2Q w.w_star 0 M < countGe A M)
    (raw : layerW c.F r + c.d + 1 ≤ countGe c.n M + countGe c.m 2) :
    2 * layerW c.F r + w.w_star ≤ 2 * (c.Δ+tauAB c.H (M - 1) 1) := by
  obtain ⟨s, hs, aa, bb⟩ := fitBdry_source_drops top.hk0 source
  obtain ⟨zeroA, zeroB⟩ := fitBdry_single_rest_zero w single
  have bz := fitBdry_single_boundary_zero top w single
  have rawA : countGe A M = countGe c.n M - s := by rw [aa, ns_countGe_drop_antitone c.hn.2.2]
  have rawB : countGe B 2 = countGe c.m 2 - (c.d - s) := by rw [bb, ns_countGe_drop_antitone c.hm.2.2]
  have sd := c.hS s hs
  have hits : layerW c.F r + 1 ≤ countGe A M + countGe B 2 := by omega
  have ga : countGe (A.drop w.W₁) M = countGe A M := by rw [zeroA, List.drop_zero]
  have gb : countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 = countGe B 2 := by
    rw [zeroB, card_empty, Nat.zero_add, List.drop_zero]
  have est := lemma43_q_obstruction (c.hF_val _ source).1 (c.hF_val _ source).2
    (c.hG _ source) w.hK w.hKs₁ (X:=∅) w.hbstar_deg ((by decide : 2 ≤ 3).trans high)
    (by decide : 1 ≤ 2) (ga ▸ bz ▸ red) (gb ▸ blue)
  change countGe (A.drop w.W₁) M + countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 ≤ gap2Q w.w_star w.b_star M + 1 + tauAB (deleteVertsEdges (delIntEdgesList c.G c.Ks) ∅) (M - 1) 1 at est
  rw [ga, gb, bz, deleteVertsEdges_empty] at est
  have delta := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at delta
  rw [zeroA, zeroB, Nat.zero_add, Nat.add_zero] at delta
  have step := fitBdry_tau_after_isolate (delIntEdgesList c.G c.Ks) c.X (M - 1) 1
  change _ ≤ tauAB c.H (M - 1) 1 + c.X.card at step
  have q := gap2Q_mul_le w.w_star 0 M
  have p := (Nat.mul_le_mul_right (gap2Q w.w_star 0 M) (show 4 ≤ M + 1 by omega)).trans q
  omega

/-- At a mixed source one trigger pays a third of the half - size. If neither
color triggers, the red threshold is three or four and the row exceeds
the component budget by at most a sixth of the half - size. -/
theorem fitBdry_extreme_pivot_gain {c : CaseIICtx} {j M r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (single : c.Ks.length = 1) (high : 3 ≤ M)
    {A B : List ℕ} (source : (A, B) ∈ c.F) (red : 1 ≤ countGe A M) (blue : 1 ≤ countGe B 2)
    (raw : layerW c.F r + c.d + 1 ≤ countGe c.n M + countGe c.m 2)
    (hn : ¬IsZOCovered c r) :
    3 * layerW c.F r + w.w_star ≤ 3 * (c.Δ+tauAB c.H (M - 1) 1) + 1 ∨
    (M ≤ 4 ∧ countGe A M ≤ gap2Q w.w_star 0 M ∧ countGe B 2 ≤ gap2Q w.w_star 0 2 ∧
      6 * layerW c.F r ≤ 6 * c.Δ+w.w_star) := by
  obtain ⟨i, hi, aa, bb⟩ := fitBdry_source_drops top.hk0 source
  have a : countGe A M = countGe c.n M - i := by rw [aa, ns_countGe_drop_antitone c.hn.2.2]
  have b : countGe B 2 = countGe c.m 2 - (c.d - i) := by rw [bb, ns_countGe_drop_antitone c.hm.2.2]
  have il := c.hS i hi
  have used : layerW c.F r + 1 ≤ countGe A M + countGe B 2 := by omega
  obtain ⟨za, zb⟩ := fitBdry_single_rest_zero w single
  have bound := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at bound
  rw [za, zb, Nat.zero_add, Nat.add_zero] at bound
  have bz := fitBdry_single_boundary_zero top w single
  have qm := gap2Q_mul_le w.w_star 0 M
  have qtwo := gap2Q_mul_le w.w_star 0 2
  by_cases rlarge : gap2Q w.w_star 0 M < countGe A M
  · have gain := fitBdry_extreme_red_gain top w single high source blue rlarge raw
    left
    omega
  by_cases blarge : gap2Q w.w_star 0 2 < countGe B 2
  · left
    have ga : countGe (A.drop w.W₁) M = countGe A M := by rw [za, List.drop_zero]
    have gb : countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 = countGe B 2 := by
      rw [zb, card_empty, Nat.zero_add, List.drop_zero]
    have estimate := caseII_lemma43_q_obstruction_symm (c.hF_val _ source).1 (c.hF_val _ source).2
      (c.hG _ source) w.hK w.hKs₁ (X:=∅) w.hbstar_deg ((by decide : 1 ≤ 3).trans high)
      (by decide : 2 ≤ 2) (ga ▸ red) (gb ▸ bz ▸ blarge)
    change countGe (A.drop w.W₁) M + countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 ≤ gap2Q w.w_star w.b_star 2 + 1 + tauAB (deleteVertsEdges (delIntEdgesList c.G c.Ks) ∅) (M - 1) 1 at estimate
    rw [ga, gb, bz, deleteVertsEdges_empty] at estimate
    have step := fitBdry_tau_after_isolate (delIntEdgesList c.G c.Ks) c.X (M - 1) 1
    change _ ≤ tauAB c.H (M - 1) 1 + c.X.card at step
    omega
  right
  have strict : c.Δ < layerW c.F r := Nat.lt_of_not_ge (fun le =>
    hn ⟨0, r - 1, Nat.zero_add _, Or.inl rfl, le.trans (Nat.le_add_right ..)⟩)
  refine ⟨?_, Nat.le_of_not_gt rlarge, Nat.le_of_not_gt blarge, ?_⟩
  · by_contra! large
    have p := (Nat.mul_le_mul_right (gap2Q w.w_star 0 M) (show 6 ≤ M + 1 by omega)).trans qm
    omega
  · have p := (Nat.mul_le_mul_right (gap2Q w.w_star 0 M) (show 4 ≤ M + 1 by omega)).trans qm
    omega

end Erdos561
