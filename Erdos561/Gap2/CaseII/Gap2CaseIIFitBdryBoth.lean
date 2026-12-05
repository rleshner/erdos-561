module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryM1
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryAux
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitNoD

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Tight `+ 3` version of `gap2_thm33_close`: `Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3`. -/
lemma gap2_thm33_tight {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 5 ≤ D) (hs : s ≤ w) (ht : t ≤ w) :
    (hst : w + 2 ≤ s + t) →
    (hSa : Sa + s ≤ 2 * w + 1) → (hSb : Sb + t ≤ 2 * w + 1) →
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) → (hSb_e : Sb + s + t ≤ 2 * w + 2 + e) →
    (hMa : Ma ≤ D - 2) → (hMb : Mb ≤ D - 2) → (hMsum : Ma + Mb ≤ D - 1) →
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + 3 := by
  intro _ hSa hSb hSa_e hSb_e hMa hMb hMsum
  exact gap2_thm33_of_four_le (by omega) hs ht hSa hSb hSa_e hSb_e hMa hMb hMsum

/-- The most rows by which any positive prefix of the chosen coordinates exceeds its length. -/
private def gap2PrefixExcess (J : Finset ℕ) (u : ℕ → ℕ) : ℕ :=
  (Finset.Icc 1 J.card).sup (fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)

/-- Each list entry of size `x` contributes at most `x + gap2PrefixExcess J u` times. -/
private lemma gap2_sum_countGe_le_prefixExcess (J : Finset ℕ) (u : ℕ → ℕ) (hu : ∀ h ∈ J, 1 ≤ u h)
    (a : List ℕ) : ∑ h ∈ J, countGe a (u h) ≤ gap2PrefixExcess J u * a.length + a.sum := by
  induction a with
  | nil => simp [countGe]
  | cons x xs ih =>
    have hprefix : (J.filter (fun h => u h ≤ x)).card ≤ gap2PrefixExcess J u + x := by
      rcases lt_or_ge J.card x with hx | hx
      · have := Finset.card_filter_le J (fun h => u h ≤ x)
        omega
      · have filt : J.filter (fun h => u h ≤ x) = J.filter (fun h => 1 ≤ u h ∧ u h ≤ x) := by
          exact Finset.filter_congr fun h hh => (and_iff_right (hu h hh)).symm
        rw [filt]
        cases x with
        | zero =>
          have empty (h : ℕ) : ¬ (1 ≤ u h ∧ u h ≤ 0) := by omega
          simp only [empty, Finset.filter_false, Finset.card_empty, Nat.zero_le]
        | succ x =>
          have := Finset.le_sup (s := Finset.Icc 1 J.card)
            (f := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
            (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 x, hx⟩)
          unfold gap2PrefixExcess
          omega
    have cons (h : ℕ) : countGe (x :: xs) (u h) = (if u h ≤ x then 1 else 0) + countGe xs (u h) := by
      by_cases hx : u h ≤ x <;> simp [countGe, hx, Nat.add_comm]
    simp only [cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, List.length_cons,
      List.sum_cons, Nat.mul_succ]
    omega

private lemma gap2_prefixExcess_add_le {J : Finset ℕ} {D : ℕ} {u v : ℕ → ℕ}
    (sub : J ⊆ Finset.Icc 1 D) (row : ∀ h ∈ J, h + 1 ≤ u h + v h) :
    gap2PrefixExcess J u + gap2PrefixExcess J v ≤ J.card - 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [gap2PrefixExcess]
  have ne : (Finset.Icc 1 J.card).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ.card_pos⟩⟩
  unfold gap2PrefixExcess
  obtain ⟨k, hk, ek⟩ :=
    Finset.exists_mem_eq_sup _ ne (fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
  obtain ⟨l, hl, el⟩ :=
    Finset.exists_mem_eq_sup _ ne (fun l => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ l)).card - l)
  rw [ek, el]
  obtain ⟨hk1, hkc⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hl1, hlc⟩ := Finset.mem_Icc.mp hl
  have := gap2_prefix_sum_le (δ := 0) J sub u v (fun h hh => Or.inr (Or.inr (row h hh))) hkc hlc
  have := Finset.card_filter_le J (fun h => 1 ≤ u h ∧ u h ≤ k)
  have := Finset.card_filter_le J (fun h => 1 ≤ v h ∧ v h ≤ l)
  omega

/-- Omitting a row at coordinate one improves the individual excess bound by one. -/
private lemma gap2_prefixExcess_le_of_missed {J : Finset ℕ} {D r : ℕ} {u : ℕ → ℕ}
    (sub : J ⊆ Finset.Icc 1 D) (hr : r ∈ Finset.Icc 1 D) (miss : r ∈ J → u r ≠ 1) :
    gap2PrefixExcess J u ≤ D - 2 := by
  refine Finset.sup_le fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  by_cases one : k = 1
  · subst k
    have smaller : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ (Finset.Icc 1 D).erase r := by
      intro h hh
      obtain ⟨hj, ulo, uhi⟩ := Finset.mem_filter.mp hh
      refine Finset.mem_erase.mpr ⟨?_, sub hj⟩
      rintro rfl
      exact miss hj (by omega)
    have := Finset.card_le_card smaller
    rw [Finset.card_erase_of_mem hr, Nat.card_Icc] at this
    omega
  · have := Finset.card_filter_le J (fun h => 1 ≤ u h ∧ u h ≤ k)
    have bound := Finset.card_le_card sub
    rw [Nat.card_Icc] at bound
    omega

/-- Sum the fitting bounds on the rows in `J`. Each coordinate must miss one row at value one. -/
lemma fitBdry_sum_chosen_rows {D d w e : ℕ} {J : Finset ℕ} {W u v : ℕ → ℕ} {a b : List ℕ}
    (hD : 4 ≤ D) (sub : J ⊆ Finset.Icc 1 D)
    (row : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      W h + w + 1 ≤ d + countGe a (u h) + countGe b (v h))
    (missA : ∃ r ∈ Finset.Icc 1 D, r ∈ J → u r ≠ 1)
    (missB : ∃ r ∈ Finset.Icc 1 D, r ∈ J → v r ≠ 1)
    (hs : a.length ≤ w) (ht : b.length ≤ w) (hst : w + 2 ≤ a.length + b.length)
    (hSa : a.sum + a.length ≤ 2 * w + 1) (hSb : b.sum + b.length ≤ 2 * w + 1)
    (hSa_e : a.sum + a.length + b.length ≤ 2 * w + 2 + e)
    (hSb_e : b.sum + a.length + b.length ≤ 2 * w + 2 + e) :
    (∑ h ∈ J, W h) + J.card * w + J.card ≤
      J.card * d + (if J.card ≤ 2 then 4 * w else D * w + e + 3) := by
  have hA := gap2_sum_countGe_le_prefixExcess J u (fun h hh => (row h hh).1) a
  have hB := gap2_sum_countGe_le_prefixExcess J v (fun h hh => (row h hh).2.1) b
  have htotal := gap2_prefixExcess_add_le sub (fun h hh => (row h hh).2.2.1.ge)
  have widths := Finset.sum_le_sum fun h hh => (row h hh).2.2.2
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at widths
  split_ifs with small
  · have charge : gap2PrefixExcess J u * a.length + gap2PrefixExcess J v * b.length ≤ w :=
      calc _ ≤ gap2PrefixExcess J u * w + gap2PrefixExcess J v * w :=
               Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
           _ = (gap2PrefixExcess J u + gap2PrefixExcess J v) * w := (Nat.add_mul ..).symm
           _ ≤ 1 * w := Nat.mul_le_mul_right _ (by omega)
           _ = w := one_mul _
    omega
  · obtain ⟨r, hr, hu⟩ := missA
    obtain ⟨s, hs', hv⟩ := missB
    have rows := Finset.card_le_card sub
    rw [Nat.card_Icc] at rows
    have := gap2_thm33_of_four_le hD hs ht hSa hSb hSa_e hSb_e
      (gap2_prefixExcess_le_of_missed sub hr hu) (gap2_prefixExcess_le_of_missed sub hs' hv) (by omega)
    omega

/-- Reinsert the rows with width at most `d - w`. -/
lemma fitBdry_sum_with_outside {D d w e : ℕ} {J : Finset ℕ} {W : ℕ → ℕ}
    (hD : 4 ≤ D) (sub : J ⊆ Finset.Icc 1 D)
    (chosen : (∑ h ∈ J, W h) + J.card * w + J.card ≤
      J.card * d + (if J.card ≤ 2 then 4 * w else D * w + e + 3))
    (outside : ∀ h ∈ Finset.Icc 1 D \ J, W h + w ≤ d) :
    ∑ h ∈ Finset.Icc 1 D, W h ≤ D * d + e := by
  have out := Finset.sum_le_sum outside
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at out
  have split := Finset.sum_sdiff (f := W) sub
  have card := Finset.card_sdiff_add_card_eq_card sub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at card
  have hd := congrArg (· * d) card
  have hw := congrArg (· * w) card
  simp only [Nat.add_mul] at hd hw
  split_ifs at chosen
  · have := Nat.mul_le_mul_right w hD
    omega
  · omega

lemma TrappedWitness.add_two_le_lengths {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    w.w_star + 2 ≤ w.a'.length + w.b'.length := by
  obtain ⟨gap, pos⟩ := w.hWh_sub_Δ
  have red : w.x_u ≤ w.a'.length := List.length_filter_le ..
  have blue : w.y_v ≤ w.b'.length := List.length_filter_le ..
  omega

lemma fitBdry_k0_bothFit_on_subset {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (J : Finset ℕ) (hJ_sub : J ⊆ Finset.Icc 1 ctx.D)
    (hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
      (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0)) :
    (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (if J.card ≤ 2 then 4 * w.w_star else ctx.D * w.w_star + ctx.H.edgeSet.ncard + 3) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ t := isValidSeq_length_pos w.hb'
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_left w hfitA; rw [hKcard] at this; omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_right w hfitB; rw [hKcard] at this; omega
  have hst : w.w_star + 2 ≤ s + t := w.add_two_le_lengths
  choose! u v source using hJ_spec
  apply fitBdry_sum_chosen_rows (by omega) hJ_sub
    (fun h hh => ⟨(source h hh).1, (source h hh).2.1, (source h hh).2.2.1, (source h hh).2.2.2.2.1⟩)
    ?_ ?_ hs_le ht_le hst (by omega) (by omega) hSa_e hSb_e
  · exact ⟨ctx.D, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      fun hh => Nat.ne_of_gt (((source ctx.D hh).2.2.2.2.2 rfl).1)⟩
  · exact ⟨ctx.D, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      fun hh => Nat.ne_of_gt (((source ctx.D hh).2.2.2.2.2 rfl).2)⟩

/-- Bound any set of rows when every active source at the top is mixed. -/
lemma fitBdry_k0_sum_of_mixed_top {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    {I : Finset ℕ} (sub : I ⊆ Finset.Icc 1 ctx.D)
    (top : ctx.D ∈ I → ctx.Δ < layerW ctx.F ctx.D + w.w_star →
      ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u + v = ctx.D + 1 →
        layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u + countGe w.b' v →
        2 ≤ u ∧ 2 ≤ v) :
    ∑ h ∈ I, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  let J := I.filter (fun h => ctx.Δ < layerW ctx.F h + w.w_star)
  have hJI : J ⊆ I := Finset.filter_subset ..
  have hJD := hJI.trans sub
  have hw : w.w_star ≤ ctx.Δ := by have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  have chosen := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJD (by
    intro h hh
    obtain ⟨mem, active⟩ := Finset.mem_filter.mp hh
    obtain ⟨u, v, hu, hv, eq, pos, bound⟩ := fitBdry_k0_active_source w hk0 w.hmem (Finset.mem_Icc.mp (sub mem)).1 active
    refine ⟨u, v, hu, hv, eq, pos, bound, ?_⟩
    rintro rfl
    exact top mem active u v hu hv eq bound)
  let W (h : ℕ) := if h ∈ I then layerW ctx.F h else 0
  have onJ : (∑ h ∈ J, layerW ctx.F h) = ∑ h ∈ J, W h :=
    Finset.sum_congr rfl fun h hh => (if_pos (hJI hh)).symm
  rw [onJ] at chosen
  have onI : (∑ h ∈ I, layerW ctx.F h) = ∑ h ∈ Finset.Icc 1 ctx.D, W h := calc
    _ = ∑ h ∈ I, W h := Finset.sum_congr rfl fun h hh => (if_pos hh).symm
    _ = _ := Finset.sum_subset sub fun h _ hn => if_neg hn
  rw [onI]
  apply fitBdry_sum_with_outside (by have := ctx.hD5; omega) hJD chosen
  intro h hh
  have hnot := (Finset.mem_sdiff.mp hh).2
  by_cases mem : h ∈ I
  · have bound : ¬ ctx.Δ < layerW ctx.F h + w.w_star := fun active => hnot (Finset.mem_filter.mpr ⟨mem, active⟩)
    simpa only [W, if_pos mem] using Nat.le_of_not_gt bound
  · simpa only [W, if_neg mem, Nat.zero_add] using hw

/-- **Below-Top `bothFit` Closure (`k = 0`)**: sums `Icc 1 (ctx.D - 1)` unconditionally with zero
`E_const` used (needed by `Gap2CaseIIBelowTop`). -/
theorem fitBdry_k0_bothFit_below_top_sum_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    ∑ h ∈ Finset.Icc 1 (ctx.D - 1), layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  apply fitBdry_k0_sum_of_mixed_top w hk0 hfitA hfitB (Finset.Icc_subset_Icc_right (Nat.sub_le ..))
  intro mem
  have := (Finset.mem_Icc.mp mem).2
  have := ctx.hD5
  omega

/-- Full-range `bothFit` closure (`k = 0`) whenever `W_D = 0` or `Δ < W_D` (zero `E_const` used). -/
theorem fitBdry_k0_bothFit_sum_le_of_D_ne_mid {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hD_case : layerW ctx.F ctx.D = 0 ∨ ctx.Δ < layerW ctx.F ctx.D) :
    ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  have hD5 := ctx.hD5
  rcases hD_case with hD0 | hDgt
  · have hsplit : Finset.Icc 1 ctx.D = insert ctx.D (Finset.Icc 1 (ctx.D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hD0, zero_add]
    exact fitBdry_k0_bothFit_below_top_sum_le w hk0 hfitA hfitB
  · have hKcard := w.hK_card
    set s := w.a'.length; set t := w.b'.length; set Sa := w.a'.sum; set Sb := w.b'.sum
    have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
    have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
    have hs_le : s ≤ w.w_star := by omega
    have ht_le : t ≤ w.w_star := by omega
    have hdeg_in := (fitBdry_K_deg_props ctx w.hK).2.1
    have hD_no_bdry : ∀ u0 v0 : ℕ, 1 ≤ u0 → 1 ≤ v0 → u0 + v0 = ctx.D + 1 →
        layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 →
        2 ≤ u0 ∧ 2 ≤ v0 := fun u0 v0 hu1 hv1 huv hle => by
      constructor
      · by_contra hlt; push Not at hlt
        have hu_eq : u0 = 1 := by omega
        have hv_eq : v0 = ctx.D := by omega
        rw [hu_eq, hv_eq, ns_countGe_one_eq_length w.ha'] at hle
        set Y := countGe w.b' ctx.D
        have hY_mul : (ctx.D + 1) * Y ≤ Sb + t := by
          have h1 : ctx.D * Y ≤ Sb := by
            have hfin : Sb = ∑ i : Fin w.b'.length, w.b'[i] := by
              dsimp only [Sb]; conv_lhs => rw [← List.ofFn_getElem (xs := w.b')]
              rw [List.sum_ofFn]; rfl
            rw [hfin]
            have hYeq : Y = (Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i])).card :=
              countGe_eq_card_fin w.b' ctx.D
            calc ctx.D * Y = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i]), ctx.D := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm, hYeq]
              _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i]), w.b'[i] :=
                    Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i : Fin w.b'.length, w.b'[i] := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : Y ≤ t := by
            dsimp only [Y, t]; rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' (by omega)
          have : (ctx.D + 1) * Y = ctx.D * Y + Y := by ring
          omega
        have hY_fifth : Y ≤ w.K_star.card / 5 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5)]
          have h6 : 6 * Y ≤ (ctx.D + 1) * Y := Nat.mul_le_mul_right Y (by omega)
          omega
        obtain ⟨U, hUK, hU_card, hunc⟩ := exists_partial_dom_set ctx.G w.K_star hdeg_in (by omega) hY_fifth
        have hU_lt : U.card < w.a'.length := by omega
        exact partial_dom_kills_top_star_blue (by omega) ctx.hdegG w.ha w.hb w.hArr ctx.hdegH hUK hU_lt hunc
      · by_contra hlt; push Not at hlt
        have hv_eq : v0 = 1 := by omega
        have hu_eq : u0 = ctx.D := by omega
        rw [hu_eq, hv_eq, ns_countGe_one_eq_length w.hb'] at hle
        set Xd := countGe w.a' ctx.D
        have hX_mul : (ctx.D + 1) * Xd ≤ Sa + s := by
          have h1 : ctx.D * Xd ≤ Sa := by
            have hfin : Sa = ∑ i : Fin w.a'.length, w.a'[i] := by
              dsimp only [Sa]; conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
              rw [List.sum_ofFn]; rfl
            rw [hfin]
            have hXeq : Xd = (Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i])).card :=
              countGe_eq_card_fin w.a' ctx.D
            calc ctx.D * Xd = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i]), ctx.D := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm, hXeq]
              _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i]), w.a'[i] :=
                    Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i : Fin w.a'.length, w.a'[i] := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : Xd ≤ s := by
            dsimp only [Xd, s]; rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' (by omega)
          have : (ctx.D + 1) * Xd = ctx.D * Xd + Xd := by ring
          omega
        have hX_fifth : Xd ≤ w.K_star.card / 5 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5)]
          have h6 : 6 * Xd ≤ (ctx.D + 1) * Xd := Nat.mul_le_mul_right Xd (by omega)
          omega
        obtain ⟨U, hUK, hU_card, hunc⟩ := exists_partial_dom_set ctx.G w.K_star hdeg_in (by omega) hX_fifth
        have hU_lt : U.card < w.b'.length := by omega
        exact partial_dom_kills_top_star_red (by omega) ctx.hdegG w.ha w.hb w.hArr w.hKs₁ ctx.hdegH hUK hU_lt hunc
    exact fitBdry_k0_sum_of_mixed_top w hk0 hfitA hfitB (Finset.Subset.refl _)
      (fun _ _ => hD_no_bdry)

end Erdos561
