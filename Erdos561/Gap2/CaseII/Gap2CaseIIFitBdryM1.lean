module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryBounds
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelTight

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. `k = 0` Shift-Cancellation Upper Bounds via `w.a', w.b'` -/

lemma fitBdry_k0_UV_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0)
    {h : ℕ} (hh : 1 ≤ h) (hpos : 1 ≤ layerW ctx.F h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh hpos
  have hx₀d := ctx.hS x₀ hx₀S
  have hx₁d := ctx.hS x₁ hx₁S
  have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
  have ha'U : countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
    omega
  have hsumΔ := w.hsumΔ
  have h1 : countGe ctx.n U + countGe ctx.m V - ctx.d =
      (countGe ctx.n U - x₁) + (countGe ctx.m V - (ctx.d - x₁)) := by omega
  change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V ⊢
  refine ⟨U, V, hU1, hV1, by omega, ?_⟩
  omega

lemma fitBdry_k0_W1_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0) :
    layerW ctx.F 1 + w.w_star ≤ ctx.Δ + w.a'.length + w.b'.length - 1 := by
  by_cases hpos : 1 ≤ layerW ctx.F 1
  · obtain ⟨U, V, hU1, hV1, hUV, hle⟩ := fitBdry_k0_UV_le w hk0 le_rfl hpos
    have hU : U = 1 := by omega
    have hV : V = 1 := by omega
    subst hU; subst hV
    rw [ns_countGe_one_eq_length w.ha', ns_countGe_one_eq_length w.hb'] at hle
    have ha1 := isValidSeq_length_pos w.ha'
    have hb1 := isValidSeq_length_pos w.hb'
    omega
  · have hsumΔ := w.hsumΔ
    have ha1 := isValidSeq_length_pos w.ha'
    have hb1 := isValidSeq_length_pos w.hb'
    dsimp only [TrappedWitness.w_star] at *
    omega

/-! ### 2. Unconditional Zero-`b*` Tight `M = 1` Closure -/

lemma fitBdry_M1_allFit_close {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hW1 : layerW ctx.F 1 + w.w_star ≤ ctx.Δ + w.a'.length + w.b'.length - 1)
    (hWh : ∀ h ∈ Finset.Icc 2 ctx.D,
      layerW ctx.F h ≤ ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length))) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le : w.a'.length ≤ w.w_star := by
    have := w.hxu_hi
    have hle : w.a'.length = countGe w.a' 1 := (ns_countGe_one_eq_length w.ha').symm
    have hge : countGe w.a' w.u ≤ countGe w.a' 1 := countGe_antitone_val w.a' w.hu1
    dsimp only [TrappedWitness.w_star]; omega
  set c := w.w_star + 1 - w.a'.length
  have hW₁_lt : w.W₁ < w.a.length := by
    have hpos := isValidSeq_length_pos w.ha'
    dsimp only [TrappedWitness.a'] at hpos; rw [List.length_drop] at hpos; omega
  have hpeel := peelDrop_M1_blue_tight (D := ctx.D) w.ha w.hb w.hArr w.hK w.hKs₁
    (X := ctx.X) hW₁_lt hb_notfit
  dsimp only at hpeel
  -- Rewrite `excessSum w.b'` as `∑ h ∈ Icc 2 D, countGe w.b' h` (since every entry of `w.b'` is `≤ D`!).
  have hb'_le_D : ∀ x ∈ w.b', x ≤ ctx.D := by
    intro x hx
    have hxb : x ∈ w.b := List.mem_of_mem_drop hx
    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hxb
    rcases w.hArr ⊥ (fun _ _ h => absurd h (by simp)) with ⟨⟨cR0⟩⟩ | ⟨⟨cB0⟩⟩
    · exact False.elim (cR0.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length)
        (n := fun r => w.a[r]) ⟨0, isValidSeq_length_pos w.ha⟩ ⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩))
    · have hinj : Function.Injective (fun l : Fin (w.b[j]'hj) => cB0 ⟨⟨j, hj⟩, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB0.injective heq)).2)
      have hsub : (Finset.univ : Finset (Fin (w.b[j]'hj))).image (fun l => cB0 ⟨⟨j, hj⟩, l.succ⟩) ⊆
          ctx.G.neighborFinset (cB0 ⟨⟨j, hj⟩, 0⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        exact (cB0.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length)
          (n := fun r => w.b[r]) ⟨j, hj⟩ l)).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          ctx.G.card_neighborFinset_eq_degree] at hc
      have hdeg := ctx.hdegG (cB0 ⟨⟨j, hj⟩, 0⟩)
      omega
  have hexc_eq : excessSum w.b' = ∑ h ∈ Finset.Icc 2 ctx.D, countGe w.b' h := by
    rw [← excessAbove_one_eq_excessSum]
    exact excessAbove_eq_sum_countGe w.b' 1 ctx.D hb'_le_D
  have hpeel' : 2 * w.b'.length + (∑ h ∈ Finset.Icc 2 ctx.D, countGe w.b' h) +
      2 * (w.a'.length - 1) + (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1)) ≤
      2 * w.w_star + 1 + 2 * ctx.H.edgeSet.ncard := by
    rw [← hexc_eq, ← hKcard]
    exact hpeel
  have hBonus : ctx.need + 1 ≤ ctx.E_const := by
    have := ctx.hneed; have := ctx.hKs_pos; omega
  have hU_all : ∀ h ∈ Finset.Icc 2 ctx.D,
      layerW ctx.F h ≤ ctx.Δ + (countGe w.b' h - c) ∧
      countGe w.b' h ≤ 2 * c + tauAB ctx.H 0 (h - 1) := by
    intro h hh
    refine ⟨hWh h hh, ?_⟩
    have hU := fitBdry_U_bound w hfit (Finset.mem_Icc.mp hh).1
    dsimp only [c] at *; omega
  have hgoal := fitBdry_peelM1_close (by omega : 1 ≤ ctx.D) hs_pos hs_le rfl hBonus
    (fun h => layerW ctx.F h) (fun h => countGe w.b' h) (fun h => tauAB ctx.H 0 (h - 1))
    hpeel' hW1 hU_all
  have he := ctx.he_tot
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

/-! ### 3. Universal Degree-`M` Peeling `E_Z` Bound & `dpZ` Closure -/

lemma layerW_shiftFam_drop_card_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hh : 1 ≤ h) :
    ∀ t : ℕ, layerW (shiftFam n m d S k) h ≤
      t + layerW (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) h := by
  intro t
  induction t generalizing d S with
  | zero =>
    have hrange : Finset.range 1 = {0} := by decide
    have hadd : finsetAdd S {0} = S := by
      ext z; simp [mem_finsetAdd_iff]
    rw [Nat.add_zero, zero_add, hrange, hadd]
  | succ t ih =>
    have hstep1 := layerW_shiftFam_drop1_le (k := k) hn hm hS h hh
    have hS1 : ∀ x ∈ finsetAdd S (Finset.range 2), x ≤ d + 1 := finsetAdd_range_le hS
    have hih := ih hS1
    have hset : finsetAdd (finsetAdd S (Finset.range 2)) (Finset.range (t + 1)) =
        finsetAdd S (Finset.range (t + 1 + 1)) := by
      ext z; simp only [mem_finsetAdd_iff, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, b, hb, rfl⟩
        exact ⟨x, hx, a + b, by omega, by ring⟩
      · rintro ⟨x, hx, c, hc, rfl⟩
        by_cases hc0 : c = 0
        · exact ⟨x, ⟨x, hx, 0, by omega, by omega⟩, 0, by omega, by omega⟩
        · exact ⟨x + 1, ⟨x, hx, 1, by omega, rfl⟩, c - 1, by omega, by omega⟩
    have hd_eq : d + 1 + t = d + (t + 1) := by omega
    rw [hset, hd_eq] at hih
    omega

lemma fitBdry_peel_deg_M_EZ (ctx : CaseIICtx) {M : ℕ} (Z : Finset (Fin ctx.N)) (E_Z : ℕ)
    (he_eq : (deleteVertsEdges ctx.H Z).edgeSet.ncard + M * Z.card + E_Z = ctx.H.edgeSet.ncard) :
    (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + E_Z ≤ ctx.H.edgeSet.ncard := by
  set H₀ := deleteVertsEdges ctx.H Z
  set d₀ := ctx.d + ctx.Δ + Z.card
  set S₀ := finsetAdd ctx.S' (Finset.range (Z.card + 1))
  have hS₀ : ∀ x ∈ S₀, x ≤ d₀ := by
    intro x hx; rcases mem_finsetAdd_iff.mp hx with ⟨a, ha, b, hb, rfl⟩
    have := ctx.hS' a ha; have := Finset.mem_range.mp hb; omega
  have hH₀_arr : ArrowsFam H₀ (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) :=
    arrowsFam_shiftFam_deleteVertsEdges ctx.hn ctx.hm ctx.hS' ctx.hH_arr Z
  have hL₀_lt : targetLFam (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) < ctx.L_bound :=
    lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le ctx.hn ctx.hm ctx.hS' Z.card) ctx.hF'_lt
  have he₀ : ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) h ≤ H₀.edgeSet.ncard :=
    le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam ctx.hn ctx.hm d₀ S₀ ctx.k) M)
      (ctx.hIH le_rfl ctx.hn ctx.hm hS₀ hH₀_arr hL₀_lt)
  have hdrop : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h ≤
      M * Z.card + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Z.card + layerW (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) h) :=
          Finset.sum_le_sum (fun h hh =>
            layerW_shiftFam_drop_card_le ctx.hn ctx.hm ctx.hS' (Finset.mem_Icc.mp hh).1 Z.card)
      _ = (Finset.Icc 1 M).card * Z.card +
            ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = M * Z.card + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam ctx.n ctx.m d₀ S₀ ctx.k) h := by
          rw [Nat.card_Icc]; simp
  omega

lemma fitBdry_dpZ_close (ctx : CaseIICtx) {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (htail : (∑ h ∈ Finset.Icc (M + 1) ctx.D, layerW ctx.F h) + ctx.need ≤
      (ctx.D - M) * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H 0 (h - 1)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_zeroOffset hM1 hMD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH
    ctx.hF'_lt (fun _ => 0) (fun h => h - 1) (fun h hh => ⟨by have := (Finset.mem_Icc.mp hh).1; omega, Or.inl rfl⟩)
  have hgoal := fitBdry_dpZ_sum_close hMD (fun h => layerW ctx.F h) (fun h => layerW ctx.F' h)
    (fun h => tauAB ctx.H 0 (h - 1)) hdp hlow htail
  have he := ctx.he_tot
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

end Erdos561
