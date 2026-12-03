module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArithA3
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCaseACore

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Swap-invariant summary of an `IsNoTrigBounded` trapped witness at layer `s` on either `c` or `c.swap`. -/
structure NoTrigSummary (c : CaseIICtx) (K_max : Finset (Fin c.N)) (s : ℕ) where
  u : ℕ
  v : ℕ
  hu2 : 2 ≤ u
  hv2 : 2 ≤ v
  huv : u + v = s + 1
  x : ℕ
  y : ℕ
  hx_lo : 2 ≤ x
  hy_lo : 2 ≤ y
  hx_hi : x ≤ (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / (u + 1)
  hy_hi : y ≤ (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / (v + 1)
  hE_eq : layerW c.F s - c.Δ = x + y - 1 - K_max.card / 2
  hE_pos : 1 ≤ layerW c.F s - c.Δ
  hbase : layerW c.F s ≤ c.Δ + tauAB c.H (u - 1) (v - 1)
  hself : 5 ≤ s → layerW c.F s + (layerW c.F s - c.Δ) ≤ c.Δ + tauAB c.H (u - 1) (v - 1)
  hE_halfb : 6 ≤ s →
    layerW c.F s - c.Δ ≤ (bdryDef c.G c.D K_max - 1) / 2 ∧
    (bdryDef c.G c.D K_max = 0 → layerW c.F s - c.Δ = 0)
  hbRB : ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ bdryDef c.G c.D K_max ∧
    (bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G_R + G_B) + 1) ∧
    (∀ t, t ≤ 2 * (K_max.card / 2) + 1 → t < y + G_B →
      (2 * (K_max.card / 2) + 1 - t + (b_R - t)) / (u + 1) < x + G_R →
      layerW c.F s + (K_max.card / 2 + G_R + G_B - (2 * (K_max.card / 2) + 1 - t + (b_R - t)) / (u + 1) - t) ≤
        c.Δ + tauAB c.H (u - 1) (v - 1)) ∧
    (∀ t, t ≤ 2 * (K_max.card / 2) + 1 → t < x + G_R →
      (2 * (K_max.card / 2) + 1 - t + (b_B - t)) / (v + 1) < y + G_B →
      layerW c.F s + (K_max.card / 2 + G_R + G_B - (2 * (K_max.card / 2) + 1 - t + (b_B - t)) / (v + 1) - t) ≤
        c.Δ + tauAB c.H (u - 1) (v - 1))

def NoTrigSummary.of_witness {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} {s : ℕ} (w : TrappedWitness c s)
    (hK : w.K_star = K_max) (hNT : IsNoTrigBounded w) : NoTrigSummary c K_max s :=
  have hw_eq : w.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK]
  have hb_eq : w.b_star = bdryDef c.G c.D K_max := by simp [TrappedWitness.b_star, hK]
  have ⟨hsub, hpos⟩ := w.hWh_sub_Δ
  have hx_lo : 2 ≤ w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  { u := w.u, v := w.v, hu2 := hNT.1, hv2 := hNT.2.1, huv := w.huv
    x := w.x_u, y := w.y_v, hx_lo := hx_lo, hy_lo := w.hyv_lo
    hx_hi := by have := hNT.2.2.1; rw [hw_eq, hb_eq] at this; exact this
    hy_hi := by have := hNT.2.2.2; rw [hw_eq, hb_eq] at this; exact this
    hE_eq := by rw [hw_eq] at hsub; exact hsub
    hE_pos := by omega
    hbase := noTrig_layerW_le_add_tauAB c w.hhT w hNT.1 hNT.2.1
    hself := fun hs5 => noTrig_ge5_surp_ge_E htop hs5 w hNT
    hE_halfb := fun hs6 => by
      have h := stage1_noTrig_ge6_E_le_halfb hs6 w hK hNT
      exact ⟨h.1, fun h0 => by have := h.2 h0; omega⟩
    hbRB := by
      obtain ⟨G_R, G_B, b_R, b_B, hbRB, hbG, _, hR, hB⟩ := witness_multi_smart_bRB_full htop w hNT.1 hNT.2.1
      rw [hb_eq] at hbRB hbG; rw [hw_eq] at hR hB
      exact ⟨G_R, G_B, b_R, b_B, hbRB, hbG, hR, hB⟩ }

def NoTrigSummary.swap {c : CaseIICtx} {K_max : Finset (Fin c.N)} {s : ℕ}
    (h : NoTrigSummary c K_max s) : NoTrigSummary c.swap K_max s :=
  have hW : layerW c.swap.F s = layerW c.F s := swap_layerW_F c s
  have hτ : tauAB c.swap.H (h.u - 1) (h.v - 1) = tauAB c.H (h.u - 1) (h.v - 1) := rfl
  { u := h.u, v := h.v, hu2 := h.hu2, hv2 := h.hv2, huv := h.huv
    x := h.x, y := h.y, hx_lo := h.hx_lo, hy_lo := h.hy_lo
    hx_hi := h.hx_hi, hy_hi := h.hy_hi
    hE_eq := by rw [hW]; exact h.hE_eq
    hE_pos := by rw [hW]; exact h.hE_pos
    hbase := by rw [hW, hτ]; exact h.hbase
    hself := fun hs5 => by rw [hW, hτ]; exact h.hself hs5
    hE_halfb := fun hs6 => by rw [hW]; exact h.hE_halfb hs6
    hbRB := by
      obtain ⟨G_R, G_B, b_R, b_B, hbRB, hbG, hR, hB⟩ := h.hbRB
      refine ⟨G_R, G_B, b_R, b_B, hbRB, hbG, ?_, ?_⟩
      · intro t ht1 ht2 ht3; rw [hW, hτ]; exact hR t ht1 ht2 ht3
      · intro t ht1 ht2 ht3; rw [hW, hτ]; exact hB t ht1 ht2 ht3 }

/-- Close a red remainder whose first trapped layer precedes the trigger. -/
abbrev EarlyRedRemainderClose (c : CaseIICtx) (K : Finset (Fin c.N)) (t : ℕ) : Prop :=
  ∀ (w : TrappedWitness c t) {r : ℕ}, w.K_star = K → 2 ≤ w.u → 2 ≤ w.v →
    gap2Q w.w_star w.b_star w.u < w.x_u →
    min w.u w.v + 1 ≤ r → r < t →
    c.Δ + layerW (c.F_red K) r < layerW c.F r →
    (∀ h ∈ Finset.Icc 1 (r - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K) h) →
    c.Δ + (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) +
      c.Bonus < layerW c.F r → c.Goal

lemma noTrigSummary_above_swap {c : CaseIICtx} {K : Finset (Fin c.N)} {t : ℕ}
    (above : ∀ h ∈ c.T, t < h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c K h)) :
    ∀ h ∈ c.swap.T, t < h → IsZOCovered c.swap h ∨ Nonempty (NoTrigSummary c.swap K h) := by
  intro h hh hgt
  exact (above h (swap_T_eq c ▸ hh) hgt).elim
    (fun hz => Or.inl ((isZOCovered_swap_iff c h).mpr hz))
    (fun hs => Or.inr (hs.map NoTrigSummary.swap))

lemma NoTrigSummary.notEE {c : CaseIICtx} {K_max : Finset (Fin c.N)} {s : ℕ}
    (h : NoTrigSummary c K_max s) (hnotZO : ¬ IsZOCovered c s) :
    ¬ (Even (h.u - 1) ∧ Even (h.v - 1)) := fun hEE =>
  hnotZO ⟨h.u - 1, h.v - 1, by have := h.hu2; have := h.hv2; have := h.huv; omega, Or.inr (Or.inr hEE), h.hbase⟩

/-- The early red continuation restricted to a fixed orientation. -/
abbrev EarlyRedCaseAt (c : CaseIICtx) : Prop :=
  ∀ (K : Finset (Fin c.N)) (t : ℕ),
      CaseIITopData c → ¬ HasFitBdry c → K ∈ c.Ks →
      (∀ L ∈ c.Ks, L.card ≤ K.card) → ¬ IsZOCovered c t →
      (∀ h ∈ c.T, t < h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c K h)) →
      EarlyRedRemainderClose c K t

/-- Upgraded `b = 0 ∨ b ≤ 2 * (G_R + G_B)` bound for `3 ≤ w.u ∧ 3 ≤ w.v` (`t = 0` Red and Blue). -/
lemma witness_multi_smart_bRB_ge3 {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu3 : 3 ≤ w.u) (hv3 : 3 ≤ w.v) :
    ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ w.b_star ∧
      (w.b_star = 0 ∨ w.b_star ≤ 2 * (G_R + G_B)) ∧
      ((2 * w.w_star + 1 + b_R) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 + b_R) / (w.u + 1)) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      ((2 * w.w_star + 1 + b_B) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 + b_B) / (w.v + 1)) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
  have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
    have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
    have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
  have hQ₁_le : Q₁ ≤ w.W₁ := Finset.sum_le_sum (fun K hKm =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hKm))) w.u (by omega))
  have hQ₂_le : Q₂ ≤ w.W₂ := Finset.sum_le_sum (fun K hKm =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hKm).1)) w.v (by omega))
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  have hbG : w.b_star = 0 ∨ w.b_star ≤ 2 * ((w.W₁ - Q₁) + (w.W₂ - Q₂)) := by
    by_cases hb0 : w.b_star = 0
    · exact Or.inl hb0
    · right
      have hKs2 : 2 ≤ ctx.Ks.length :=
        htop.hb_pos_Ks2 (le_trans (by omega : 1 ≤ w.b_star) (List.le_sum_of_mem (List.mem_map_of_mem w.hK)))
      have herase_pos : 1 ≤ (ctx.Ks.toFinset.erase w.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hbd2 := bdry_le_two_mul_w_sub_q4 ctx w.hK hK₂m
      by_cases h1 : K₂ ∈ w.Ks₁
      · have he1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) h1
        have he2 := Finset.add_sum_erase w.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) h1
        have hrest := Finset.sum_le_sum (s := w.Ks₁.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ (Finset.mem_of_mem_erase hKm)))) w.u (by omega))
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.u + 1) ≤ (K₂.card + bdryDef ctx.G ctx.D K₂) / 4 :=
          Nat.div_le_div_left (by omega) (by norm_num)
        dsimp only [TrappedWitness.b_star, TrappedWitness.W₁, Q₁] at hbd2 ⊢; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, h1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hKm)).1)) w.v (by omega))
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.v + 1) ≤ (K₂.card + bdryDef ctx.G ctx.D K₂) / 4 :=
          Nat.div_le_div_left (by omega) (by norm_num)
        dsimp only [TrappedWitness.b_star, TrappedWitness.W₂, Q₂, Ks₂] at hbd2 he1 he2 hrest ⊢; omega
  have hxu_lo : 2 ≤ w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w.y_v := w.hyv_lo
  have hca : countGe w.a w.u = w.W₁ + w.x_u := by
    have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
    change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
  have hcb : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
    have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
    change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
  have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
  obtain ⟨b_R, b_B, hbRB, hRed_all, hBlue_all⟩ :=
    lemma43_multi_smart_bRB (u := w.u) (v := w.v) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
      (by omega) (by omega)
  have hKcard := w.hK_card
  have ⟨hsub, hpos⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w (by omega) (by omega)
  refine ⟨w.W₁ - Q₁, w.W₂ - Q₂, b_R, b_B, hbRB, hbG, ?_, ?_⟩
  · intro hlt
    have hcap : starPackCapGe w.a w.u (w.K_star.card - 0 + (b_R - 0)) ≤ (2 * w.w_star + 1 + b_R) / (w.u + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div _ w.u _
    have h0 := hRed_all 0 (by omega) (Nat.zero_le _)
      (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
      (by change Q₂ + ctx.X.card + 0 < countGe w.b w.v; omega)
    change countGe w.a w.u + countGe w.b w.v ≤
      starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at h0
    omega
  · intro hlt
    have hcap : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - 0 + (b_B - 0)) ≤
        (2 * w.w_star + 1 + b_B) / (w.v + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div _ w.v _
    have h0 := hBlue_all 0 (by omega) (Nat.zero_le _)
      (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
      (by change Q₁ + 0 < countGe w.a w.u; omega)
    change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
      starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at h0
    omega

/-- Swap-invariant Case A1 (`4 ≤ h_trig < h_rem`, `s₁ = h_rem ∈ c.T`, `s₂ ∈ Icc (h_rem + 1) c.D`). -/
theorem caseA_close_A1_symm (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig h_rem s₂ : ℕ} (hht4 : 4 ≤ h_trig) (hh_lt : h_trig < h_rem) (hs₂_lo : h_rem + 1 ≤ s₂) (hs₂_hi : s₂ ≤ c.D)
    (w_trig : TrappedWitness c h_trig) (hK_eq : w_trig.K_star = K_max) (hu2 : 2 ≤ w_trig.u)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      c.Δ + layerW (c.F_red K_max) h_trig)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hskipA : c.Δ + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) + c.Bonus < layerW c.F h_rem)
    (hnotZO_rem : ¬ IsZOCovered c h_rem)
    (hNT₁ : NoTrigSummary c K_max h_rem)
    (hzo_mid2 : ∀ h ∈ Finset.Icc (h_rem + 1) (s₂ - 1), IsZOCovered c h) :
    c.Goal := by
  have hKb := c.hK_bounds hK_max
  set w := K_max.card / 2; set b := bdryDef c.G c.D K_max
  have hw_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hb_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have h3b : 3 * b < 2 * w := by dsimp only [w, b]; omega
  have hnotEE₁ := hNT₁.notEE hnotZO_rem
  have hself := hNT₁.hself (by omega : 5 ≤ h_rem)
  have hanti : layerW c.F s₂ ≤ layerW c.F h_rem :=
    layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (by omega)
  have hbon1 : 1 ≤ c.Bonus := le_trans (List.length_pos_of_mem hK_max) c.hBonus_ge
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb1 => bonus_ge2_of_bdry_pos c htop hK_max hb1
  have hE_gt : (w - (2 * w + 1 + b) / (w_trig.u + 1)) + c.Bonus <
      (2 * w + 1 + b) / (hNT₁.u + 1) + (2 * w + 1 + b) / (hNT₁.v + 1) - 1 - w := by
    have h1 := hNT₁.hE_eq; have h2 := hNT₁.hx_hi; have h3 := hNT₁.hy_hi
    rw [hw_eq, hb_eq] at hskipA; unfold gap2Q at hskipA; dsimp only [w, b] at hskipA ⊢; omega
  have hsl := trig_A1a_Mge4_arith hKb.2.2.1 h3b hu2 hNT₁.hu2 hNT₁.hv2 (by have := hNT₁.huv; omega)
    hnotEE₁ hbon1 hbon2 hE_gt
  have hM_eq : hNT₁.u + hNT₁.v - 2 = h_rem - 1 := by have := hNT₁.huv; omega
  rw [hM_eq] at hsl
  have hM1_eq : (h_rem - 1) + 1 = h_rem := by omega
  have hM2_eq : (h_rem - 1) + 2 = h_rem + 1 := by omega
  set S_rem := w - (2 * w + 1 + b) / (w_trig.u + 1)
  have htau_hi : ∀ h ∈ Finset.Icc (s₂ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h_rem - 1) (s := s₂)
    (α₀ := hNT₁.u - 1) (β₀ := hNT₁.v - 1) (by omega) (by omega) hs₂_hi
    (by have := hNT₁.hu2; omega) (by have := hNT₁.hv2; omega)
    (by have := hNT₁.hu2; have := hNT₁.hv2; have := hNT₁.huv; omega)
    (fun h => if h = h_trig then S_rem else 0)
    (fun h hh => by
      by_cases h1 : h = h_trig
      · subst h1; simp only [↓reduceIte]
        rw [hw_eq, hb_eq] at hrem_surp; unfold gap2Q at hrem_surp; exact hrem_surp
      · simp only [h1, ↓reduceIte, add_zero]; exact hlow_rem h hh)
    (by rwa [hM2_eq]) (fun _ => 0)
    (fun h hh => by rcases htau_hi h hh with ⟨α, β, hs, hle⟩; exact ⟨α, β, hs, by simpa only [add_zero] using hle⟩) ?_
  have hht_mem : h_trig ∈ Finset.Icc 1 (h_rem - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hM1_eq]; simp only [Finset.sum_ite_eq', hht_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hif_eq : (if 3 ≤ h_rem - 1 ∧ (hNT₁.u - 1 = 1 ∨ hNT₁.v - 1 = 1) then 0 else 1) =
      (if hNT₁.u = 2 ∨ hNT₁.v = 2 then 0 else 1) := by
    by_cases h2 : hNT₁.u = 2 ∨ hNT₁.v = 2
    · rw [if_pos ⟨by omega, by have := hNT₁.hu2; have := hNT₁.hv2; omega⟩, if_pos h2]
    · rw [if_neg (by have := hNT₁.hu2; have := hNT₁.hv2; omega), if_neg h2]
  rw [hif_eq]
  have h1 : layerW c.F h_rem + layerW c.F s₂ ≤ 2 * c.Δ + tauAB c.H (hNT₁.u - 1) (hNT₁.v - 1) := by
    linarith only [hself, hanti, (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]
  linarith only [h1, hsl]

set_option maxHeartbeats 350000 in
/-- Swap-invariant Case A2 (`s₁ = h_rem ∉ c.T`, `Bad₂.Nonempty`, `s₂ ∈ c.T`). -/
theorem caseA_close_A2_s2_inT_symm (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig h_rem s₂ U V G : ℕ} (hht4 : 4 ≤ h_trig) (hh_lt : h_trig < h_rem)
    (hs₂_lo : h_rem + 1 ≤ s₂) (hs₂_hi : s₂ ≤ c.D)
    (w_trig : TrappedWitness c h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u)
    (hsingle : 3 ≤ w_trig.u ∨ w_trig.y_v ≤ gap2Q w_trig.w_star w_trig.b_star w_trig.v)
    (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUV : U + V = h_rem + 1)
    (hbG : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * G + 1)
    (hS_hr : layerW c.F h_rem + (K_max.card / 2 + G - gap2Q (K_max.card / 2) (bdryDef c.G c.D K_max) V) ≤
      c.Δ + tauAB c.H (U - 1) (V - 1))
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      c.Δ + layerW (c.F_red K_max) h_trig)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hzo_mid2 : ∀ h ∈ Finset.Icc (h_rem + 1) (s₂ - 1), IsZOCovered c h)
    (hnotZO_s₂ : ¬ IsZOCovered c s₂) (hNT₂ : NoTrigSummary c K_max s₂) :
    c.Goal := by
  have hKb := c.hK_bounds hK_max
  set w := K_max.card / 2; set b := bdryDef c.G c.D K_max
  have hw_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hb_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have h3b : 3 * b < 2 * w := by dsimp only [w, b]; omega
  have hnotEE₂ := hNT₂.notEE hnotZO_s₂
  have hE2_ub : layerW c.F s₂ - c.Δ ≤ (2 * w + 1 + b) / (hNT₂.u + 1) + (2 * w + 1 + b) / (hNT₂.v + 1) - 1 - w := by
    have h1 := hNT₂.hE_eq; have h2 := hNT₂.hx_hi; have h3 := hNT₂.hy_hi; dsimp only [w, b]; omega
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have := (hNT₂.hE_halfb (by omega)).2 (by dsimp only [b] at h0; omega)
    have := hNT₂.hE_pos; omega
  have hbon2 : 2 ≤ c.Bonus := bonus_ge2_of_bdry_pos c htop hK_max hb1
  have hG : b ≤ 6 * G + 1 := hbG.resolve_left (by omega)
  have hE2_pos : 1 ≤ (2 * w + 1 + b) / (hNT₂.u + 1) + (2 * w + 1 + b) / (hNT₂.v + 1) - 1 - w := by
    have := hNT₂.hE_pos; omega
  set S_rem := w - (2 * w + 1 + b) / (w_trig.u + 1)
  have htau_hi : ∀ h ∈ Finset.Icc (s₂ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  set sl := Nat.log 2 (h_rem - 1) + 1 + if 3 ≤ h_rem - 1 ∧ (U - 1 = 1 ∨ V - 1 = 1) then 0 else 1
  by_cases hdir : (layerW c.F s₂ - c.Δ) + sl ≤ S_rem + (w + G - (2 * w + 1 + b) / (V + 1)) + c.Bonus
  · have hM1_eq : (h_rem - 1) + 1 = h_rem := by omega
    have hM2_eq : (h_rem - 1) + 2 = h_rem + 1 := by omega
    refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h_rem - 1) (s := s₂)
      (α₀ := U - 1) (β₀ := V - 1) (by omega) (by omega) hs₂_hi (by omega) (by omega) (by omega)
      (fun h => if h = h_trig then S_rem else 0)
      (fun h hh => by
        by_cases h1 : h = h_trig
        · subst h1; simp only [↓reduceIte]
          rw [hw_eq, hb_eq] at hrem_surp; unfold gap2Q at hrem_surp; exact hrem_surp
        · simp only [h1, ↓reduceIte, add_zero]; exact hlow_rem h hh)
      (by rwa [hM2_eq]) (fun _ => 0)
      (fun h hh => by rcases htau_hi h hh with ⟨α, β, hs, hle⟩; exact ⟨α, β, hs, by simpa only [add_zero] using hle⟩) ?_
    have hht_mem : h_trig ∈ Finset.Icc 1 (h_rem - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hM1_eq]; simp only [Finset.sum_ite_eq', hht_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
    have hS_hr' : layerW c.F h_rem + (w + G - (2 * w + 1 + b) / (V + 1)) ≤ c.Δ + tauAB c.H (U - 1) (V - 1) := hS_hr
    have hW2_le : layerW c.F s₂ ≤ c.Δ + (layerW c.F s₂ - c.Δ) := by omega
    dsimp only [sl] at hdir
    linarith only [hS_hr', hdir, hW2_le]
  · push Not at hdir
    have har := trig_A2_s2_inT_arith hKb.2.2.1 h3b hb1 hu2 hU2 hV2 (by omega : 4 ≤ h_rem - 1)
      hNT₂.hu2 hNT₂.hv2 (by have := hNT₂.huv; omega) hnotEE₂ (by have := hNT₂.huv; omega) hE2_pos hG
    have hex : w_trig.u = 2 ∧ V = 2 ∧ hNT₂.u + hNT₂.v = 7 ∧ (hNT₂.u = 2 ∨ hNT₂.v = 2) ∧ h_rem - 1 = 4 := by
      rcases har with hex | hok
      · exact hex
      · exfalso
        have hif : (if 3 ≤ h_rem - 1 ∧ (U - 1 = 1 ∨ V - 1 = 1) then 0 else 1) =
            (if U = 2 ∨ V = 2 then 0 else 1) := by
          by_cases h2 : U = 2 ∨ V = 2
          · rw [if_pos ⟨by omega, by omega⟩, if_pos h2]
          · rw [if_neg (by omega), if_neg h2]
        dsimp only [sl, S_rem] at hdir; rw [hif] at hdir; omega
    rcases hex with ⟨hut_eq, hV_eq, hs2_7, h2_w2, hM4⟩
    have hhrem5 : h_rem = 5 := by omega
    have hht4_eq : h_trig = 4 := by omega
    have hs₂6 : s₂ = 6 := by have := hNT₂.huv; omega
    have hvt3 : w_trig.v = 3 := by have := w_trig.huv; omega
    have hyt_le : w_trig.y_v ≤ (2 * w + 1 + b) / 4 := by
      have h1 := hsingle.resolve_left (by omega); rw [hw_eq, hb_eq, hvt3] at h1; exact h1
    have hE4_ub : layerW c.F 4 - c.Δ ≤ (2 * w + 1 + b) / 4 - 1 := by
      have ⟨hWt, _⟩ := w_trig.hWh_sub_Δ; have ⟨hx, _⟩ := trappedWitness_xy_le_wstar htop.hk0 w_trig
      have hW4_eq : layerW c.F 4 = layerW c.F h_trig := by rw [hht4_eq]
      rw [hw_eq] at hWt hx; omega
    have hE5_le_E4 : layerW c.F 5 ≤ layerW c.F 4 := layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (by omega)
    obtain ⟨G4R, G4B, b4R, b4B, hb4RB, hb4G, _, h4Red, _⟩ := witness_multi_smart_bRB_full htop w_trig hu2 hv2
    rw [hb_eq] at hb4RB hb4G; rw [hw_eq] at h4Red
    have hG4 : b ≤ 6 * (G4R + G4B) + 1 := hb4G.resolve_left (by omega)
    set Gmin := min G (G4R + G4B)
    have hGmin : b ≤ 6 * Gmin + 1 := by dsimp only [Gmin]; omega
    have hq4_le : (2 * w + 1 + b4R) / 3 ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_right (by omega)
    have hx_gt : (2 * w + 1 + b) / 3 < w_trig.x_u := by
      rw [hw_eq, hb_eq, hut_eq] at htrig_red; unfold gap2Q at htrig_red; exact htrig_red
    have h4_surp : layerW c.F 4 + (w + Gmin - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 2 := by
      have hy4_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
      have h0 := h4Red 0 (by omega) (by omega)
        (by rw [hut_eq]; simp only [Nat.sub_zero]; change (2 * w + 1 + b4R) / 3 < w_trig.x_u + G4R; omega)
      rw [hut_eq, hvt3] at h0; simp only [Nat.sub_zero] at h0
      have hW4_eq : layerW c.F 4 = layerW c.F h_trig := by rw [hht4_eq]
      have hmin_le : Gmin ≤ G4R + G4B := Nat.min_le_right _ _
      change layerW c.F h_trig + (w + G4R + G4B - (2 * w + 1 + b4R) / 3) ≤ c.Δ + tauAB c.H 1 2 at h0
      omega
    have hsl3 : sl = 3 := by
      dsimp only [sl]; rw [hM4, hV_eq, if_pos ⟨by omega, Or.inr (by omega)⟩]
      have : Nat.log 2 4 = 2 := by decide
      rw [this]
    have hE6_lo : (w - (2 * w + 1 + b) / 3) + (w + Gmin - (2 * w + 1 + b) / 3) ≤ hNT₂.x + hNT₂.y - 1 - w := by
      have hmin_le : Gmin ≤ G := Nat.min_le_left _ _
      dsimp only [S_rem] at hdir; rw [hut_eq, hV_eq, hsl3] at hdir
      have := hNT₂.hE_eq; omega
    obtain ⟨G2R, G2B, b2R, b2B, hb2RB, hb2G, h2Red, h2Blue⟩ := hNT₂.hbRB
    have hG2 : b ≤ 6 * (G2R + G2B) + 1 := hb2G.resolve_left (by omega)
    set tgt := (2 * w + 1 + b) / 4 - (w + Gmin - (2 * w + 1 + b) / 3) - 2
    have h6_surp : layerW c.F 6 + tgt ≤ c.Δ + tauAB c.H (hNT₂.u - 1) (hNT₂.v - 1) := by
      rw [← hs₂6]
      have hx2_hi := hNT₂.hx_hi; have hy2_hi := hNT₂.hy_hi
      rcases h2_w2 with hu2_eq | hv2_eq
      · have hv5_eq : hNT₂.v = 5 := by omega
        rw [hu2_eq] at hx2_hi; rw [hv5_eq] at hy2_hi
        have har2 := trig_A2_s2_25_fix_arith hKb.2.2.1 h3b hb1 hb2RB hG2 hGmin hNT₂.hx_lo hNT₂.hy_lo hx2_hi hy2_hi hE6_lo
        rcases har2 with ht0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · rw [show tgt = 0 from ht0, add_zero]; exact hNT₂.hbase
        · have h0 := h2Red t ht1 ht2 (by rw [hu2_eq]; exact ht3)
          rw [hu2_eq] at h0 ⊢; exact le_trans (Nat.add_le_add_left ht4 _) h0
        · have h0 := h2Blue t ht1 ht2 (by rw [hv5_eq]; exact ht3)
          rw [hv5_eq] at h0 ⊢; exact le_trans (Nat.add_le_add_left ht4 _) h0
      · have hu5_eq : hNT₂.u = 5 := by omega
        rw [hu5_eq] at hx2_hi; rw [hv2_eq] at hy2_hi
        have har2 := trig_A2_s2_25_fix_arith (GR := G2B) (GB := G2R) (bR := b2B) (bB := b2R)
          hKb.2.2.1 h3b hb1 (by omega : b2B + b2R ≤ b)
          (by omega : b ≤ 6 * (G2B + G2R) + 1) hGmin hNT₂.hy_lo hNT₂.hx_lo hy2_hi hx2_hi (by omega)
        rcases har2 with ht0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · rw [show tgt = 0 from ht0, add_zero]; exact hNT₂.hbase
        · have h0 := h2Blue t ht1 ht2 (by rw [hv2_eq]; exact ht3)
          rw [hv2_eq] at h0 ⊢
          exact le_trans (Nat.add_le_add_left (by rw [add_assoc, add_comm G2R G2B, ← add_assoc]; exact ht4) _) h0
        · have h0 := h2Red t ht1 ht2 (by rw [hu5_eq]; exact ht3)
          rw [hu5_eq] at h0 ⊢
          exact le_trans (Nat.add_le_add_left (by rw [add_assoc, add_comm G2R G2B, ← add_assoc]; exact ht4) _) h0
    refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := 5) (α₀ := 1) (β₀ := 2) (h_t := 1) (S_rem := 0)
      (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) le_rfl (by omega)
      (fun h hh => hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (by simpa only [add_zero] using hlow_rem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
      (fun h => if h = 6 then tgt else 0)
      (fun h hh => by
        by_cases h6 : h = 6
        · subst h6; simp only [↓reduceIte]; exact ⟨hNT₂.u - 1, hNT₂.v - 1, by have := hNT₂.hu2; have := hNT₂.hv2; omega, h6_surp⟩
        · simp only [h6, ↓reduceIte, add_zero]
          exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
    have h6_mem : 6 ∈ Finset.Icc 6 c.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    change layerW c.F 4 + layerW c.F 5 + (if (3 : ℕ) = 3 then 1 else 3 / 2 + 1) ≤
      2 * c.Δ + 0 + tauAB c.H 1 2 + (∑ h ∈ Finset.Icc 6 c.D, if h = 6 then tgt else 0) + c.Bonus
    simp only [↓reduceIte, Finset.sum_ite_eq', h6_mem, add_zero]; dsimp only [tgt]; omega

set_option maxHeartbeats 350000 in
/-- Case A3.1 (`4 ≤ h_trig < h_rem < s₁`, `s₁ ∈ c.T` with `NoTrigSummary`, `hsingle : 3 ≤ u_t ∨ y_t ≤ q_{v_t}`). -/
theorem caseA_close_A31_s0_eq_s1 (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig h_rem s₁ : ℕ} (hht4 : 4 ≤ h_trig) (hh_lt : h_trig < h_rem) (hhr_lt : h_rem < s₁) (hs₁_hi : s₁ ≤ c.D)
    (w_trig : TrappedWitness c h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u)
    (hsingle : 3 ≤ w_trig.u ∨ w_trig.y_v ≤ gap2Q w_trig.w_star w_trig.b_star w_trig.v)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hzo_mid : ∀ h ∈ Finset.Icc (h_trig + 1) (s₁ - 1), IsZOCovered c h)
    (hskipA : c.Δ + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) + c.Bonus < layerW c.F s₁)
    (hnotZO_s₁ : ¬ IsZOCovered c s₁) (hNT₁ : NoTrigSummary c K_max s₁) :
    c.Goal := by
  have hKb := c.hK_bounds hK_max
  set w := K_max.card / 2; set b := bdryDef c.G c.D K_max
  have hw_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hb_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have h3b : 3 * b < 2 * w := by dsimp only [w, b]; omega
  have hbon1 : 1 ≤ c.Bonus := le_trans (List.length_pos_of_mem hK_max) c.hBonus_ge
  have hE1_ub : layerW c.F s₁ - c.Δ ≤ (2 * w + 1 + b) / (hNT₁.u + 1) + (2 * w + 1 + b) / (hNT₁.v + 1) - 1 - w := by
    have h1 := hNT₁.hE_eq; have h2 := hNT₁.hx_hi; have h3 := hNT₁.hy_hi; dsimp only [w, b]; omega
  by_cases hut3 : 3 ≤ w_trig.u
  · exfalso
    have hle := trig_A1b_u3_le hKb.2.2.1 h3b hut3 hNT₁.hu2 hNT₁.hv2 (by have := hNT₁.huv; omega) hbon1
    rw [hw_eq, hb_eq] at hskipA; unfold gap2Q at hskipA; omega
  have hut2 : w_trig.u = 2 := by omega
  have hvt3 : 3 ≤ w_trig.v := by have := w_trig.huv; omega
  have hyt_le : w_trig.y_v ≤ (2 * w + 1 + b) / (w_trig.v + 1) := by
    have h1 := hsingle.resolve_left (by omega); rw [hw_eq, hb_eq] at h1; exact h1
  have hM_eq : h_trig - 1 = w_trig.v := by have := w_trig.huv; omega
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have := (hNT₁.hE_halfb (by omega)).2 (by dsimp only [b] at h0; omega)
    have := hNT₁.hE_pos; omega
  have hbon2 : 2 ≤ c.Bonus := bonus_ge2_of_bdry_pos c htop hK_max hb1
  have hE1_halfb : layerW c.F s₁ - c.Δ ≤ (b - 1) / 2 := (hNT₁.hE_halfb (by omega)).1
  have htau_hi : ∀ h ∈ Finset.Icc (s₁ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  have hlow_ht : ∀ h ∈ Finset.Icc 1 (h_trig - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h := fun h hh =>
    hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
  obtain ⟨G0R, G0B, b0R, b0B, hb0RB, hb0G, _, h0Red, h0Blue⟩ := witness_multi_smart_bRB_full htop w_trig hu2 hv2
  rw [hb_eq] at hb0RB hb0G; rw [hw_eq] at h0Red h0Blue
  have hG0 : b ≤ 6 * (G0R + G0B) + 1 := hb0G.resolve_left (by omega)
  have hq0_le : (2 * w + 1 + b0R) / 3 ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_right (by omega)
  have hx_gt : (2 * w + 1 + b) / 3 < w_trig.x_u := by
    rw [hw_eq, hb_eq, hut2] at htrig_red; unfold gap2Q at htrig_red; exact htrig_red
  have hS0_red : layerW c.F h_trig + (w + (G0R + G0B) - (2 * w + 1 + b) / 3) ≤
      c.Δ + tauAB c.H (w_trig.u - 1) (w_trig.v - 1) := by
    have hy0 := w_trig.hyv_lo
    have h0 := h0Red 0 (Nat.zero_le _) (lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans hy0 (Nat.le_add_right _ _)))
      (by rw [hut2]; simp only [Nat.sub_zero]; change (2 * w + 1 + b0R) / 3 < w_trig.x_u + G0R; omega)
    rw [hut2] at h0 ⊢; simp only [Nat.sub_zero] at h0
    change layerW c.F h_trig + (w + G0R + G0B - (2 * w + 1 + b0R) / 3) ≤ c.Δ + tauAB c.H (2 - 1) (w_trig.v - 1) at h0
    have hsub_le : w + (G0R + G0B) - (2 * w + 1 + b) / 3 ≤ w + G0R + G0B - (2 * w + 1 + b0R) / 3 := by
      rw [← add_assoc]; exact Nat.sub_le_sub_left hq0_le _
    exact le_trans (Nat.add_le_add_left hsub_le _) h0
  have hpeel1_of : ∀ S_t, layerW c.F h_trig + S_t ≤ c.Δ + tauAB c.H (w_trig.u - 1) (w_trig.v - 1) →
      (layerW c.F s₁ - c.Δ) + (Nat.log 2 w_trig.v + 1) ≤ S_t + c.Bonus → c.Goal := fun S_t hSt hok => by
    refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h_trig - 1) (s := s₁)
      (α₀ := w_trig.u - 1) (β₀ := w_trig.v - 1) (by omega) (by omega) hs₁_hi (by omega) (by omega) (by omega)
      (fun _ => 0) (fun h hh => by simpa only [add_zero] using hlow_ht h hh)
      (by rwa [show (h_trig - 1) + 2 = h_trig + 1 by omega]) (fun _ => 0)
      (fun h hh => by rcases htau_hi h hh with ⟨α, β, hs, hle⟩; exact ⟨α, β, hs, by simpa only [add_zero] using hle⟩) ?_
    rw [show (h_trig - 1) + 1 = h_trig by omega, hM_eq, if_pos ⟨hvt3, Or.inl (by omega)⟩]
    simp only [Finset.sum_const_zero, add_zero]
    have hW1_le : layerW c.F s₁ ≤ c.Δ + (layerW c.F s₁ - c.Δ) := by omega
    linarith only [hSt, hok, hW1_le]
  by_cases hv8 : 8 ≤ w_trig.v
  · have hqvt2 : 2 ≤ (2 * w + 1 + b) / (w_trig.v + 1) := le_trans w_trig.hyv_lo hyt_le
    have har8 := trig_A31_vge8_peel1_arith h3b hG0 hv8 hNT₁.hu2 hNT₁.hv2
      (by have := hNT₁.huv; omega) hqvt2 hNT₁.hE_pos hE1_ub
    exact hpeel1_of _ hS0_red (by linarith only [har8, hbon2])
  have hlog3 : Nat.log 2 w_trig.v + 1 ≤ 3 := by
    have hlt : Nat.log 2 w_trig.v < 3 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by norm_num; omega)
    omega
  by_cases hpeel1_dir : (layerW c.F s₁ - c.Δ) + 3 ≤ (w + (G0R + G0B) - (2 * w + 1 + b) / 3) + c.Bonus
  · exact hpeel1_of _ hS0_red (by omega)
  have hE1_ge : w + (G0R + G0B) - (2 * w + 1 + b) / 3 ≤ hNT₁.x + hNT₁.y - 1 - w := by
    have := hNT₁.hE_eq; omega
  by_cases hy_small : w_trig.y_v < (4 * w) / 9 + 2
  · have hEt_le : layerW c.F h_trig - c.Δ ≤ (4 * w) / 9 := by
      have ⟨hWt, _⟩ := w_trig.hWh_sub_Δ; have ⟨hx, _⟩ := trappedWitness_xy_le_wstar htop.hk0 w_trig
      rw [hw_eq] at hWt hx; omega
    obtain ⟨G1R, G1B, b1R, b1B, hb1RB, hb1G, h1Red, h1Blue⟩ := hNT₁.hbRB
    have hG1 : b ≤ 6 * (G1R + G1B) + 1 := hb1G.resolve_left (by omega)
    set tgt := (4 * w) / 9 - 2
    have hS1_surp : layerW c.F s₁ + tgt ≤ c.Δ + tauAB c.H (hNT₁.u - 1) (hNT₁.v - 1) := by
      have hx1_hi := hNT₁.hx_hi; have hy1_hi := hNT₁.hy_hi
      by_cases hu1_2 : hNT₁.u = 2
      · rw [hu1_2] at hx1_hi
        have har := trig_A31_peel2_u2_arith hKb.2.2.1 h3b hb1 hb1RB (by have := hNT₁.huv; omega : 6 ≤ hNT₁.v + 1)
          hG1 hG0 hNT₁.hx_lo hNT₁.hy_lo hx1_hi hy1_hi hE1_ge
        rcases har with ht0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · rw [show tgt = 0 from ht0, add_zero]; exact hNT₁.hbase
        · have h0 := h1Red t ht1 ht2 (by rw [hu1_2]; exact ht3)
          rw [hu1_2] at h0 ⊢; exact le_trans (Nat.add_le_add_left ht4 _) h0
        · have h0 := h1Blue t ht1 ht2 ht3
          exact le_trans (Nat.add_le_add_left ht4 _) h0
      · by_cases hv1_2 : hNT₁.v = 2
        · rw [hv1_2] at hy1_hi
          have har := trig_A31_peel2_u2_arith (GR := G1B) (GB := G1R) (bR := b1B) (bB := b1R)
            hKb.2.2.1 h3b hb1 (by omega : b1B + b1R ≤ b)
            (by have := hNT₁.huv; omega : 6 ≤ hNT₁.u + 1) (by omega) hG0 hNT₁.hy_lo hNT₁.hx_lo hy1_hi hx1_hi (by omega)
          rcases har with ht0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
          · rw [show tgt = 0 from ht0, add_zero]; exact hNT₁.hbase
          · have h0 := h1Blue t ht1 ht2 (by rw [hv1_2]; exact ht3)
            rw [hv1_2] at h0 ⊢
            exact le_trans (Nat.add_le_add_left (by rw [add_assoc, add_comm G1R G1B, ← add_assoc]; exact ht4) _) h0
          · have h0 := h1Red t ht1 ht2 ht3
            exact le_trans (Nat.add_le_add_left (by rw [add_assoc, add_comm G1R G1B, ← add_assoc]; exact ht4) _) h0
        · have hge : (4 ≤ hNT₁.u + 1 ∧ 5 ≤ hNT₁.v + 1) ∨ (4 ≤ hNT₁.v + 1 ∧ 5 ≤ hNT₁.u + 1) := by
            have := hNT₁.hu2; have := hNT₁.hv2; have := hNT₁.huv; omega
          rcases hge with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · have har := trig_A31_peel2_ge3_arith hKb.2.2.1 h3b hb1 hb1RB h4 h5 hG1 hG0
              hNT₁.hx_lo hNT₁.hy_lo hx1_hi hy1_hi hE1_ge
            rcases har with ht0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
            · rw [show tgt = 0 from ht0, add_zero]; exact hNT₁.hbase
            · have h0 := h1Red t ht1 ht2 ht3
              exact le_trans (Nat.add_le_add_left ht4 _) h0
            · have h0 := h1Blue t ht1 ht2 ht3
              exact le_trans (Nat.add_le_add_left ht4 _) h0
          · have har := trig_A31_peel2_ge3_arith (GR := G1B) (GB := G1R) (bR := b1B) (bB := b1R)
              hKb.2.2.1 h3b hb1 (by omega) h4 h5 (by omega) hG0
              hNT₁.hy_lo hNT₁.hx_lo hy1_hi hx1_hi (by omega)
            rcases har with ht0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
            · rw [show tgt = 0 from ht0, add_zero]; exact hNT₁.hbase
            · have h0 := h1Blue t ht1 ht2 ht3
              exact le_trans (Nat.add_le_add_left (by rw [add_assoc, add_comm G1R G1B, ← add_assoc]; exact ht4) _) h0
            · have h0 := h1Red t ht1 ht2 ht3
              exact le_trans (Nat.add_le_add_left (by rw [add_assoc, add_comm G1R G1B, ← add_assoc]; exact ht4) _) h0
    have hhi_all : ∀ h ∈ Finset.Icc (h_trig + 1) c.D,
        ∃ α β, α + β = h - 1 ∧ layerW c.F h + (if h = s₁ then tgt else 0) ≤ c.Δ + tauAB c.H α β := by
      intro h hh
      by_cases hs : h = s₁
      · subst hs; simp only [↓reduceIte]; exact ⟨hNT₁.u - 1, hNT₁.v - 1, by have := hNT₁.hu2; have := hNT₁.hv2; have := hNT₁.huv; omega, hS1_surp⟩
      · simp only [hs, ↓reduceIte, add_zero]
        exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (h_trig + 1) c.D then (hhi_all h hh).choose else 0
    let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (h_trig + 1) c.D then (hhi_all h hh).choose_spec.choose else 0
    refine remRed_close_skip_one_surp c hK_max hnt (M := h_trig - 1) (s := h_trig)
      (by omega) (by omega) (by omega) (fun _ => 0) (fun h => if h = s₁ then tgt else 0)
      (fun h hh => by simpa only [add_zero] using hlow_ht h hh) αf βf
      (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
      (fun h hh => by
        simp only [αf, βf, dif_pos hh]; exact (hhi_all h hh).choose_spec.choose_spec) ?_
    have hs1_mem : s₁ ∈ Finset.Icc (h_trig + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₁_hi⟩
    have hmid_emp : Finset.Icc ((h_trig - 1) + 1) (h_trig - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hmid_emp, Finset.sum_empty]
    simp only [Finset.sum_const_zero, Finset.sum_ite_eq', hs1_mem, ↓reduceIte, add_zero]
    dsimp only [tgt]; omega
  · push Not at hy_small
    have hv_le4 : w_trig.v ≤ 4 := by
      by_contra hv5; push Not at hv5
      have := trig_A31_vge5_lt_C h3b hv5; omega
    by_cases hv3 : w_trig.v = 3
    · have har := trig_A31_peel1_v3_arith hKb.2.2.1 h3b hb1 hb0RB hG0 hx_gt hy_small hE1_halfb
      have hSt : layerW c.F h_trig + (layerW c.F s₁ - c.Δ - 1) ≤ c.Δ + tauAB c.H (w_trig.u - 1) (w_trig.v - 1) := by
        rcases har with ht0 | hch
        · rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w_trig.hhT w_trig hu2 hv2
        · refine apply_bRB_choice w_trig (by rw [hw_eq]; exact h0Red) (by rw [hw_eq]; exact h0Blue) ?_
          rw [hw_eq, hut2, hv3]; exact hch
      have hht4_eq : h_trig = 4 := by have := w_trig.huv; omega
      refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := s₁) (α₀ := 1) (β₀ := 2) (h_t := 1) (S_rem := 0)
        (by omega) (by omega) hs₁_hi (by omega) (Or.inl rfl) le_rfl (by omega)
        (fun h hh => hlow_ht h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        (by simpa only [add_zero] using hlow_ht 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
        (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
        (fun _ => 0)
        (fun h hh => by rcases htau_hi h hh with ⟨α, β, hs, hle⟩; exact ⟨α, β, hs, by simpa only [add_zero] using hle⟩) ?_
      change layerW c.F 4 + layerW c.F s₁ + (if (3 : ℕ) = 3 then 1 else 3 / 2 + 1) ≤
        2 * c.Δ + 0 + tauAB c.H 1 2 + (∑ _h ∈ Finset.Icc (s₁ + 1) c.D, (0 : ℕ)) + c.Bonus
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [hut2, hv3] at hSt; rw [hht4_eq] at hSt
      change layerW c.F 4 + (layerW c.F s₁ - c.Δ - 1) ≤ c.Δ + tauAB c.H 1 2 at hSt
      have hE1_pos := hNT₁.hE_pos
      have hW1_le : layerW c.F s₁ ≤ c.Δ + (layerW c.F s₁ - c.Δ) := by omega
      omega
    · have hv4 : w_trig.v = 4 := by omega
      have har := trig_A31_peel1_v4_arith hKb.2.2.1 h3b hb1 hb0RB hG0 hx_gt hy_small hE1_halfb
      have hSt : layerW c.F h_trig + ((layerW c.F s₁ - c.Δ) + 1) ≤ c.Δ + tauAB c.H (w_trig.u - 1) (w_trig.v - 1) := by
        refine apply_bRB_choice w_trig (by rw [hw_eq]; exact h0Red) (by rw [hw_eq]; exact h0Blue) ?_
        rw [hw_eq, hut2, hv4]; exact har
      exact hpeel1_of _ hSt (by linarith only [hlog3, hbon2])

end

end Erdos561
