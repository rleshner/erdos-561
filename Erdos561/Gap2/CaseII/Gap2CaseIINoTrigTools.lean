module

public import Erdos561.Gap2.Arith.Gap2CaseIINoTrigLowArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIM1PeelExt
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigSingle
public import Erdos561.Gap2.CaseII.Gap2CaseIITransfer

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Unified Multi-Smart + Two-Tier Surplus Bridge -/

/-- Unified smart-`U_K` surplus bridge for any interior `TrappedWitness w` (`2 ≤ w.u, 2 ≤ w.v`):
works for BOTH `|Ks| = 1` (where `htop.hb_pos_Ks2` forces `w.b_star = 0`) and `2 ≤ |Ks|`,
exposing `(G_R, G_B)` with single-tier AND two-tier Red/Blue surplus bounds plus the exact
gap bound `K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef K₂) / 3 ≤ G_R + G_B` for every
`K₂ ∈ ctx.Ks` with `K₂ ≠ w.K_star`. -/
lemma witness_multi_smart_full {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ G_R G_B : ℕ,
      (w.b_star = 0 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.u ≤ v' → 1 ≤ countGe w.a' v' → t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.u) * (w.x_u - countGe w.a' v') < (v' + 1) * (w.x_u + G_R) →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
            (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.v ≤ v' → 1 ≤ countGe w.b' v' → t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.v) * (w.y_v - countGe w.b' v') < (v' + 1) * (w.y_v + G_B) →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
            (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
    have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
      intro K hKm d hd
      have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
      have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
        rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
      have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3
      omega
    have hQ₁_le : Q₁ ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))) w.u hu2)
    have hQ₂_le : Q₂ ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) w.v hv2)
    let G_R := w.W₁ - Q₁
    let G_B := w.W₂ - Q₂
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := by
      intro K₂ hK₂m hne
      have hK₂e : K₂ ∈ ctx.Ks.toFinset.erase w.K_star := Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂m⟩
      have hodd2 := ctx.hodd K₂ hK₂m
      by_cases hK₂1 : K₂ ∈ w.Ks₁
      · have he1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase w.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := w.Ks₁.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ (Finset.mem_of_mem_erase hK)))) w.u hu2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.u + 1) ≤
            (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G_R, TrappedWitness.W₁, Q₁]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) w.v hv2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.v + 1) ≤
            (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G_B, TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
    have hb_G : w.b_star ≤ 6 * (G_R + G_B) + 1 := by
      have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase w.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hne : K₂ ≠ w.K_star := (Finset.mem_erase.mp hK₂e).1
      have hKb1 := ctx.hK_bounds w.hK; have hKb2 := ctx.hK_bounds hK₂m
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
      have hgap := hK₂_gap K₂ hK₂m hne
      dsimp only [TrappedWitness.b_star] at *; omega
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    have hca : countGe w.a w.u = w.W₁ + w.x_u := by
      have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
      have h2 : 2 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
      change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
    have hcb : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
      have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
      have h2 : 2 ≤ w.y_v := w.hyv_lo
      change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
    have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
      rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
    refine ⟨G_R, G_B, Or.inr hb_G, hK₂_gap, ?_, ?_, ?_, ?_⟩
    · intro t ht hty hlt
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a w.u _
      have hobs := lemma43_multi_smart (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        hu2 w.hv1 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe w.b w.v ≤ starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t ht htx hlt
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
      have hobs := lemma43_multi_smart_symm (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        w.hu1 hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
        (by change Q₁ + t < countGe w.a w.u; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' huv' hv1 ht hty hlt
      have hca_v' : countGe w.a v' = w.W₁ + countGe w.a' v' := by
        have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ v'
        change countGe w.a' v' = countGe w.a v' - w.W₁ at h1; omega
      have hdiff : countGe w.a w.u - countGe w.a v' = w.x_u - countGe w.a' v' := by omega
      have htier := starPackCapGe_two_tier w.a huv' (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t))
      rw [hdiff] at htier
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hdiv_lt : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) < w.x_u + G_R := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_multi_smart (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        hu2 w.hv1 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe w.b w.v ≤ starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' hvv' hv1 ht htx hlt
      have hcb_v' : countGe (w.b.drop ctx.X.card) v' = w.W₂ + countGe w.b' v' := by
        have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) v'
        have h2 := ns_countGe_drop_antitone w.hb.2.2 ctx.X.card v'
        change countGe w.b' v' = countGe w.b v' - (w.W₂ + ctx.X.card) at h1; omega
      have hdiff : countGe (w.b.drop ctx.X.card) w.v - countGe (w.b.drop ctx.X.card) v' = w.y_v - countGe w.b' v' := by omega
      have htier := starPackCapGe_two_tier (w.b.drop ctx.X.card) hvv'
        (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t))
      rw [hdiff] at htier
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v
          (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hdiv_lt : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) < w.y_v + G_B := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_multi_smart_symm (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        w.hu1 hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
        (by change Q₁ + t < countGe w.a w.u; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
  · -- `ctx.Ks.length ≤ 1`: `w.b_star = 0` by `htop.hb_pos_Ks2`!
    have hb0 : w.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w.K_star := by
      intro K₂ hK₂
      by_contra hne
      have hsub2 : ({K₂, w.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    have hcap0 : noTrigBCap w.b_star w.u w.v = 0 := by
      unfold noTrigBCap; rw [hb0]; split_ifs <;> simp
    refine ⟨0, 0, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_, ?_, ?_, ?_⟩
    · intro t ht hty hlt
      simp only [add_zero] at hty hlt ⊢
      have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a' w.u _
      have hobs := lemma43_split_pack_obstruction_smart (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg hu2 w.hv1 (by omega) (lt_of_le_of_lt hcap_le hlt) hty
      change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t ht htx hlt
      simp only [add_zero] at htx hlt ⊢
      have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.b' w.v _
      have hobs := lemma43_split_pack_obstruction_smart_symm (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg w.hu1 hv2 (by omega) (lt_of_le_of_lt hcap_le hlt) htx
      change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' huv' _ ht hty hlt
      simp only [add_zero] at hty hlt ⊢
      have htier := starPackCapGe_two_tier w.a' huv' (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t))
      have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hcap_lt : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.x_u := by
        refine lt_of_le_of_lt hcap_le ?_; rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_split_pack_obstruction_smart (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg hu2 w.hv1 (by omega) hcap_lt hty
      change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' hvv' _ ht htx hlt
      simp only [add_zero] at htx hlt ⊢
      have htier := starPackCapGe_two_tier w.b' hvv' (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t))
      have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hcap_lt : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.y_v := by
        refine lt_of_le_of_lt hcap_le ?_; rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_split_pack_obstruction_smart_symm (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg w.hu1 hv2 (by omega) hcap_lt htx
      change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega

/-! ### 2. Every `IsNoTrigBounded` Witness at `h ≥ 5` Self-Pays (`surp(h) ≥ E_h`) -/

/-- For any `IsNoTrigBounded` witness `w` at `h ≥ 5`, `layerW ctx.F h + (layerW ctx.F h - ctx.Δ) ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)`. -/
lemma noTrig_ge5_surp_ge_E {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (hh5 : 5 ≤ h) (w : TrappedWitness ctx h) (hNT : IsNoTrigBounded w) :
    layerW ctx.F h + (layerW ctx.F h - ctx.Δ) ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hu2 := hNT.1; have hv2 := hNT.2.1; have huv := w.huv
  obtain ⟨G_R, G_B, hG, _, hRed, hBlue, _, _⟩ := witness_multi_smart_full htop w hu2 hv2
  by_cases h33 : 3 ≤ w.u ∧ 3 ≤ w.v
  · have htrig := noTrig_trigger_surplus (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (x := w.x_u) (y := w.y_v) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hu2 hv2 w.hxu_hi
      (by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.b', TrappedWitness.W₂]; omega)
      hsum_xy hNT.2.2.1 hNT.2.2.2
    have hsurp : w.x_u + w.y_v - 1 - w.w_star ≤
        noTrigSurplus w.w_star w.b_star w.u w.v (w.x_u + w.y_v - 1 - w.w_star) := by
      have h1 := noTrigSurplus_ge_E_of_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        h33.1 h33.2 hNT.2.2.1 hNT.2.2.2
      unfold noTrigSurplus; rw [if_pos h33]; exact le_trans h1 (le_max_right _ _)
    rcases htrig with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
    · have hs := hRed t ht2 (by omega) (by omega)
      exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; omega) _) hs
    · have hs := hBlue t ht2 (by omega) (by omega)
      exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; omega) _) hs
  have hG1 : w.b_star ≤ 1 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1 := by rcases hG with h0 | h1; exact Or.inl (by omega); exact Or.inr h1
  by_cases hu2eq : w.u = 2
  · have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by unfold noTrigBCap; rw [if_neg (by omega)]
    have hx3 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
    by_cases hv4eq : w.v = 4
    · have hy5 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 5 := by simpa [hv4eq] using hNT.2.2.2
      rcases multi_smart_exists_t_ge_E_u2_v4 hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hx3 hy5 hsum_xy hG1 with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq, hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hu2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq, hv4eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 5 := by rw [hcap_eq, hv4eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
    · rcases multi_smart_exists_t_ge_E_u2_vge5 (v := w.v) (G_R := G_R) (G_B := G_B) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) (by omega)
        hx3 hNT.2.2.2 hsum_xy with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq, hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hu2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq]; exact ht3)
        rw [hcap_eq] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
  · have hv2eq : w.v = 2 := by omega
    have hu4 : 4 ≤ w.u := by omega
    have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by unfold noTrigBCap; rw [if_neg (by omega)]
    have hy3 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
    by_cases hu4eq : w.u = 4
    · have hx5 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 5 := by simpa [hu4eq] using hNT.2.2.1
      rcases multi_smart_exists_t_ge_E_u2_v4 (G_R := G_B) (G_B := G_R) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hy3 hx5 (Nat.le_trans hsum_xy (le_of_eq (add_comm _ _))) (by rwa [add_comm G_B G_R]) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq, hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hv2eq]
        rw [hd] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq, hu4eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 5 := by rw [hcap_eq, hu4eq]
        rw [hd] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
    · rcases multi_smart_exists_t_ge_E_u2_vge5 (v := w.u) (G_R := G_B) (G_B := G_R) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) (by omega)
        hy3 hNT.2.2.1 (Nat.le_trans hsum_xy (le_of_eq (add_comm _ _))) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq, hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hv2eq]
        rw [hd] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq]; exact ht3)
        rw [hcap_eq] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs

/-! ### 3. Cross-Layer `countGe` Identity & Triggered Witness Transfer on `w₁.K_star` -/

/-- Golden cross-layer `countGe` identity (for `ctx.k = 0`): for ANY two trapped witnesses
`w₁` (at `h₁`) and `w₂` (at `h₂`), evaluating `(w₂.u, w₂.v)` on `(w₁.a', w₁.b')` yields
`countGe w₁.a' w₂.u + countGe w₁.b' w₂.v + w₂.w_star ≥ w₂.x_u + w₂.y_v + w₁.w_star`! -/
lemma witness_cross_countGe_sum_ge {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₁ h₂ : ℕ}
    (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂) :
    w₂.x_u + w₂.y_v + w₁.w_star ≤ countGe w₁.a' w₂.u + countGe w₁.b' w₂.v + w₂.w_star := by
  have hm1 := w₁.hmem; rw [CaseIICtx.F, mem_shiftFam_iff] at hm1
  obtain ⟨_, x₁, hx₁, c₁, hc₁, ha₁, hb₁⟩ := hm1
  have hc10 : c₁ = 0 := by omega
  rw [hc10, dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))] at ha₁
  rw [hk0, hc10, Nat.sub_zero, dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))] at hb₁
  have hm2 := w₂.hmem; rw [CaseIICtx.F, mem_shiftFam_iff] at hm2
  obtain ⟨_, x₂, hx₂, c₂, hc₂, ha₂, hb₂⟩ := hm2
  have hc20 : c₂ = 0 := by omega
  rw [hc20, dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))] at ha₂
  rw [hk0, hc20, Nat.sub_zero, dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))] at hb₂
  dsimp only at ha₁ hb₁ ha₂ hb₂
  have h1a : countGe w₁.a' w₂.u = countGe ctx.n w₂.u - (x₁ + w₁.W₁) := by
    dsimp only [TrappedWitness.a']
    rw [ha₁, List.drop_drop, add_comm x₁ w₁.W₁, ns_countGe_drop_antitone ctx.hn.2.2]
  have h1b : countGe w₁.b' w₂.v = countGe ctx.m w₂.v - ((ctx.d - x₁) + w₁.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb₁, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    congr 1; omega
  have h2a : w₂.x_u = countGe ctx.n w₂.u - (x₂ + w₂.W₁) := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a']
    rw [ha₂, List.drop_drop, add_comm x₂ w₂.W₁, ns_countGe_drop_antitone ctx.hn.2.2]
  have h2b : w₂.y_v = countGe ctx.m w₂.v - ((ctx.d - x₂) + w₂.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.y_v, TrappedWitness.b']
    rw [hb₂, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    congr 1; omega
  have hΔ1 : w₁.W₁ + w₁.w_star + w₁.W₂ + ctx.X.card = ctx.Δ := w₁.hsumΔ
  have hΔ2 : w₂.W₁ + w₂.w_star + w₂.W₂ + ctx.X.card = ctx.Δ := w₂.hsumΔ
  have hx1_le := ctx.hS x₁ hx₁
  have hx2_le := ctx.hS x₂ hx₂
  have h2a_pos : 1 ≤ w₂.x_u := by have := w₂.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have h2b_pos : 1 ≤ w₂.y_v := by have := w₂.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  omega

/-- Re-indexes `(w₁.a, w₁.b)` at `(u₂, v₂)` (`u₂ + v₂ = h₂ + 1`) when `1 ≤ countGe w₁.a' u₂`,
`1 ≤ countGe w₁.b' v₂`, and `countGe w₁.b' v₂ > q_{v₂}(w₁.K_star)`, extracting Blue-triggered
surplus at `h₂` (with `G_R + G_B` from `w₁`!). -/
lemma witness_cross_trig_blue {ctx : CaseIICtx} (htop : CaseIITopData ctx) (hk0 : ctx.k = 0)
    {h₁ h₂ u₂ v₂ : ℕ} (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂)
    (hu2 : 2 ≤ u₂) (hv2 : 2 ≤ v₂) (huv2 : u₂ = w₂.u ∧ v₂ = w₂.v)
    (hxa : 1 ≤ countGe w₁.a' u₂) (hyb : (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) < countGe w₁.b' v₂) :
    ∃ G : ℕ, (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G) ∧
      layerW ctx.F h₂ + (w₁.w_star + G - (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1)) ≤
        ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
  have hsum := witness_cross_countGe_sum_ge hk0 w₁ w₂
  rw [← huv2.1, ← huv2.2] at hsum
  have ⟨hW2_sub, hW2_le⟩ := w₂.hWh_sub_Δ
  have hKcard := w₁.hK_card
  have hy1 : 1 ≤ countGe w₁.b' v₂ := lt_of_le_of_lt (Nat.zero_le _) hyb
  have hcap_le_b : noTrigBCap w₁.b_star u₂ v₂ ≤ w₁.b_star := by unfold noTrigBCap; split_ifs <;> omega
  have hc_le_w : (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) ≤ w₁.w_star := by
    have hKb := ctx.hK_bounds w₁.hK
    have h1 : (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
      Nat.div_le_div_left (by omega) (by omega)
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at h1 ⊢; omega
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w₁.K_star) \ w₁.Ks₁
    let Q₁ := ∑ K ∈ w₁.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)
    have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
      intro K hKm d hd
      have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
      have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
        rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
      have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
    have hQ₁_le : Q₁ ≤ w₁.W₁ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₁.hKs₁ hK))) u₂ hu2)
    have hQ₂_le : Q₂ ≤ w₁.W₂ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) v₂ hv2)
    let G := (w₁.W₁ - Q₁) + (w₁.W₂ - Q₂)
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G := by
      intro K₂ hK₂m hne
      have hK₂e : K₂ ∈ ctx.Ks.toFinset.erase w₁.K_star := Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂m⟩
      have hodd2 := ctx.hodd K₂ hK₂m
      by_cases hK₂1 : K₂ ∈ w₁.Ks₁
      · have he1 := Finset.add_sum_erase w₁.Ks₁ (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase w₁.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := w₁.Ks₁.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₁.hKs₁ (Finset.mem_of_mem_erase hK)))) u₂ hu2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (u₂ + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, TrappedWitness.W₁, Q₁]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) v₂ hv2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (v₂ + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
    have hb_G : w₁.b_star ≤ 6 * G + 1 := by
      have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase w₁.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w₁.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w₁.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hne : K₂ ≠ w₁.K_star := (Finset.mem_erase.mp hK₂e).1
      have hKb1 := ctx.hK_bounds w₁.hK; have hKb2 := ctx.hK_bounds hK₂m
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
      have hgap := hK₂_gap K₂ hK₂m hne
      dsimp only [TrappedWitness.b_star] at *; omega
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    have hca : countGe w₁.a u₂ = w₁.W₁ + countGe w₁.a' u₂ := by
      have h1 := ns_countGe_drop_antitone w₁.ha.2.2 w₁.W₁ u₂
      change countGe w₁.a' u₂ = countGe w₁.a u₂ - w₁.W₁ at h1; omega
    have hcbX : countGe (w₁.b.drop ctx.X.card) v₂ = w₁.W₂ + countGe w₁.b' v₂ := by
      have h1 := ns_countGe_drop_antitone w₁.hb.2.2 (w₁.W₂ + ctx.X.card) v₂
      have h2 := ns_countGe_drop_antitone w₁.hb.2.2 ctx.X.card v₂
      change countGe w₁.b' v₂ = countGe w₁.b v₂ - (w₁.W₂ + ctx.X.card) at h1; omega
    have hcap_le : starPackCapGe (w₁.b.drop ctx.X.card) v₂ (w₁.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w₁.K_star) u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div (w₁.b.drop ctx.X.card) v₂ _)
        (Nat.div_le_div_right (by dsimp only [TrappedWitness.b_star] at hcap_le_b ⊢; omega))
    have hobs := lemma43_multi_smart_symm (t := 0) (u := u₂) (v := v₂) w₁.ha w₁.hb w₁.hArr ctx.hdisj
      w₁.hK w₁.hKs₁ (X := ctx.X) hbf (by omega) hv2 (Nat.zero_le _)
      (by change starPackCapGe (w₁.b.drop ctx.X.card) v₂ _ + Q₂ < countGe (w₁.b.drop ctx.X.card) v₂; omega)
      (by change Q₁ + 0 < countGe w₁.a u₂; omega)
    dsimp only at hobs
    change countGe w₁.a u₂ + countGe (w₁.b.drop ctx.X.card) v₂ ≤
      starPackCapGe (w₁.b.drop ctx.X.card) v₂ _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨G, Or.inr hb_G, hK₂_gap, ?_⟩
    dsimp only [G] at *; omega
  · have hb0 : w₁.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w₁.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w₁.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w₁.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w₁.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    have hcap_le : starPackCapGe w₁.b' v₂ (w₁.K_star.card - 0 + (noTrigBCap w₁.b_star u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div w₁.b' v₂ _)
        (Nat.div_le_div_right (by omega))
    have hobs := lemma43_split_pack_obstruction_smart_symm (t := 0) (u := u₂) (v := v₂)
      w₁.ha w₁.hb w₁.hArr w₁.hK w₁.hKs₁ (X := ctx.X) w₁.hbstar_deg (by omega) hv2 (Nat.zero_le _)
      (lt_of_le_of_lt hcap_le hyb) hxa
    change countGe w₁.a' u₂ + countGe w₁.b' v₂ ≤ starPackCapGe w₁.b' v₂ _ + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨0, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_⟩
    omega

/-- Red-side dual of `witness_cross_trig_blue` (when `countGe w₁.a' u₂ > q_{u₂}(w₁.K_star)`). -/
lemma witness_cross_trig_red {ctx : CaseIICtx} (htop : CaseIITopData ctx) (hk0 : ctx.k = 0)
    {h₁ h₂ u₂ v₂ : ℕ} (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂)
    (hu2 : 2 ≤ u₂) (hv2 : 2 ≤ v₂) (huv2 : u₂ = w₂.u ∧ v₂ = w₂.v)
    (hyb : 1 ≤ countGe w₁.b' v₂) (hxa : (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) < countGe w₁.a' u₂) :
    ∃ G : ℕ, (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G) ∧
      layerW ctx.F h₂ + (w₁.w_star + G - (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1)) ≤
        ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
  have hsum := witness_cross_countGe_sum_ge hk0 w₁ w₂
  rw [← huv2.1, ← huv2.2] at hsum
  have ⟨hW2_sub, hW2_le⟩ := w₂.hWh_sub_Δ
  have hKcard := w₁.hK_card
  have hx1 : 1 ≤ countGe w₁.a' u₂ := lt_of_le_of_lt (Nat.zero_le _) hxa
  have hcap_le_b : noTrigBCap w₁.b_star u₂ v₂ ≤ w₁.b_star := by unfold noTrigBCap; split_ifs <;> omega
  have hc_le_w : (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) ≤ w₁.w_star := by
    have hKb := ctx.hK_bounds w₁.hK
    have h1 : (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
      Nat.div_le_div_left (by omega) (by omega)
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at h1 ⊢; omega
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w₁.K_star) \ w₁.Ks₁
    let Q₁ := ∑ K ∈ w₁.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)
    have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
      intro K hKm d hd
      have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
      have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
        rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
      have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
    have hQ₁_le : Q₁ ≤ w₁.W₁ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₁.hKs₁ hK))) u₂ hu2)
    have hQ₂_le : Q₂ ≤ w₁.W₂ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) v₂ hv2)
    let G := (w₁.W₁ - Q₁) + (w₁.W₂ - Q₂)
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G := by
      intro K₂ hK₂m hne
      have hK₂e : K₂ ∈ ctx.Ks.toFinset.erase w₁.K_star := Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂m⟩
      have hodd2 := ctx.hodd K₂ hK₂m
      by_cases hK₂1 : K₂ ∈ w₁.Ks₁
      · have he1 := Finset.add_sum_erase w₁.Ks₁ (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase w₁.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := w₁.Ks₁.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₁.hKs₁ (Finset.mem_of_mem_erase hK)))) u₂ hu2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (u₂ + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, TrappedWitness.W₁, Q₁]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) v₂ hv2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (v₂ + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
    have hb_G : w₁.b_star ≤ 6 * G + 1 := by
      have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase w₁.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w₁.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w₁.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hne : K₂ ≠ w₁.K_star := (Finset.mem_erase.mp hK₂e).1
      have hKb1 := ctx.hK_bounds w₁.hK; have hKb2 := ctx.hK_bounds hK₂m
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
      have hgap := hK₂_gap K₂ hK₂m hne
      dsimp only [TrappedWitness.b_star] at *; omega
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    have hca : countGe w₁.a u₂ = w₁.W₁ + countGe w₁.a' u₂ := by
      have h1 := ns_countGe_drop_antitone w₁.ha.2.2 w₁.W₁ u₂
      change countGe w₁.a' u₂ = countGe w₁.a u₂ - w₁.W₁ at h1; omega
    have hcb : countGe w₁.b v₂ = w₁.W₂ + ctx.X.card + countGe w₁.b' v₂ := by
      have h1 := ns_countGe_drop_antitone w₁.hb.2.2 (w₁.W₂ + ctx.X.card) v₂
      change countGe w₁.b' v₂ = countGe w₁.b v₂ - (w₁.W₂ + ctx.X.card) at h1; omega
    have hcap_le : starPackCapGe w₁.a u₂ (w₁.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w₁.K_star) u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div w₁.a u₂ _)
        (Nat.div_le_div_right (by dsimp only [TrappedWitness.b_star] at hcap_le_b ⊢; omega))
    have hobs := lemma43_multi_smart (t := 0) (u := u₂) (v := v₂) w₁.ha w₁.hb w₁.hArr ctx.hdisj
      w₁.hK w₁.hKs₁ (X := ctx.X) hbf hu2 (by omega) (Nat.zero_le _)
      (by change starPackCapGe w₁.a u₂ _ + Q₁ < countGe w₁.a u₂; omega)
      (by change Q₂ + ctx.X.card + 0 < countGe w₁.b v₂; omega)
    dsimp only at hobs
    change countGe w₁.a u₂ + countGe w₁.b v₂ ≤
      starPackCapGe w₁.a u₂ _ + Q₁ + Q₂ + ctx.X.card + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨G, Or.inr hb_G, hK₂_gap, ?_⟩
    dsimp only [G] at *; omega
  · have hb0 : w₁.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w₁.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w₁.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w₁.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w₁.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    have hcap_le : starPackCapGe w₁.a' u₂ (w₁.K_star.card - 0 + (noTrigBCap w₁.b_star u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div w₁.a' u₂ _)
        (Nat.div_le_div_right (by omega))
    have hobs := lemma43_split_pack_obstruction_smart (t := 0) (u := u₂) (v := v₂)
      w₁.ha w₁.hb w₁.hArr w₁.hK w₁.hKs₁ (X := ctx.X) w₁.hbstar_deg hu2 (by omega) (Nat.zero_le _)
      (lt_of_le_of_lt hcap_le hxa) hyb
    change countGe w₁.a' u₂ + countGe w₁.b' v₂ ≤ starPackCapGe w₁.a' u₂ _ + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨0, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_⟩
    omega

/-! ### 4. Clean `M = 1` + `tau_{1,1}` Skip Wrapper -/

/-- Clean `CaseIICtx` wrapper around `degree_peel_sum_M1_plus_tau11_skip` (`M ∈ {1, 2}`,
`h = 1` in `W'₁`, `h = 2` via `(α₂, β₂)` with `α₂ + β₂ = 1`, `h = 3` via `tauAB H 1 1`,
`h = s ≥ 4` skipped, `Icc 4 (s - 1)` ZO, `Icc (s + 1) D` arbitrary with per-layer surplus `surpHi`). -/
theorem trig_close_M1_plus_tau11_skip (ctx : CaseIICtx) {s α₂ β₂ : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D) (hsum2 : α₂ + β₂ = 1)
    (hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi_surp : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 2 + layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      3 * ctx.Δ + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if hm : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h hm).choose
    else if hh : h ∈ Finset.Icc (s + 1) ctx.D then (hhi_surp h hh).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if hm : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h hm).choose_spec.choose
    else if hh : h ∈ Finset.Icc (s + 1) ctx.D then (hhi_surp h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hm => by
      simp only [αf, βf, dif_pos hm]
      have r := (hzo_mid h hm).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hnot : h ∉ Finset.Icc 4 (s - 1) := by
        simp only [Finset.mem_Icc] at hh ⊢; omega
      simp only [αf, βf, dif_neg hnot, dif_pos hh]
      exact (hhi_surp h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hmid_sum : ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hm => by simp only [αf, βf, dif_pos hm]; exact (hzo_mid h hm).choose_spec.choose_spec.2.2)
      _ = (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - 4 = s - 4 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
          (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h)
        = ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h) := (Finset.sum_add_distrib ..).symm
      _ ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hnot : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc] at hh ⊢; omega
            simp only [αf, βf, dif_neg hnot, dif_pos hh]
            exact (hhi_surp h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := s) (D := ctx.D) (by omega) hs4 hsD
    have h13 : Finset.Icc 1 3 = {1, 2, 3} := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h13, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    change _ = _ + (∑ h ∈ Finset.Icc 4 (s - 1), _) + _ + _ at h1
    omega
  have hΔsum : ctx.Δ + 3 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 4 + (s - 4) + (ctx.D - s) = ctx.D := by omega
    calc ctx.Δ + 3 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ =
        (4 + (s - 4) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

end Erdos561
