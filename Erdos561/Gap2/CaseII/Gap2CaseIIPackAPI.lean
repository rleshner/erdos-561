module

public import Erdos561.Gap2.Core.Gap2Tools2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Exact packing capacity of stars of size `≥ u` from `a` into `V` vertices. -/
def starPackCapGe (a : List ℕ) (u V : ℕ) : ℕ :=
  starPackCap (a.filter (fun x => decide (u ≤ x))) V

lemma filter_ge_length (a : List ℕ) (u : ℕ) :
    (a.filter (fun x => decide (u ≤ x))).length = countGe a u := rfl

lemma filter_ge_eq_take {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (u : ℕ) :
    a.filter (fun x => decide (u ≤ x)) = a.take (countGe a u) := by
  induction a with
  | nil => simp [countGe]
  | cons x xs ih =>
    have hpx : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha).2
    have hge_all : ∀ y ∈ xs, x ≥ y := (List.pairwise_cons.mp ha).1
    by_cases hux : u ≤ x
    · simp only [countGe, List.filter_cons, decide_eq_true_eq.mpr hux, ↓reduceIte,
        List.length_cons, List.take_succ_cons]
      congr 1; exact ih hpx
    · have hnil_f : xs.filter (fun y => decide (u ≤ y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy; have := hge_all y hy; simp; omega
      simp [countGe, hux, hnil_f]

lemma starPackCapGe_le_countGe (a : List ℕ) (u V : ℕ) :
    starPackCapGe a u V ≤ countGe a u := by
  simpa [starPackCapGe, filter_ge_length] using
    (starPackCap_mem_spec (a.filter (fun x => decide (u ≤ x))) V).1

lemma starPackCapGe_le_gap2Q {a : List ℕ} (u w bstar : ℕ) :
    starPackCapGe a u (2 * w + 1 + bstar) ≤ gap2Q w bstar u := by
  let fl := a.filter (fun x => decide (u ≤ x))
  let m := starPackCap fl (2 * w + 1 + bstar)
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl (2 * w + 1 + bstar)
  have hge_u : ∀ x ∈ fl.drop (fl.length - m), u ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hsum_ge : u * m ≤ (fl.drop (fl.length - m)).sum := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, u ≤ x) → u * l.length ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        have hx := h x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp [Nat.mul_succ]; omega
    have h2 := h1 (fl.drop (fl.length - m)) hge_u
    rwa [hlen] at h2
  unfold gap2Q starPackCapGe
  change m ≤ (2 * w + 1 + bstar) / (u + 1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hmul : m * (u + 1) = u * m + m := by ring
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ 2 * w + 1 + bstar := hmsum
  omega

/-- For any antitone list `a`, any `J ⊆ {i : Fin a.length | u ≤ a[i]}` with
`∑ i ∈ J, (a[i] + 1) ≤ V` has `J.card ≤ starPackCapGe a u V`. -/
lemma card_le_starPackCapGe_of_sum_le {a : List ℕ} (ha : a.Pairwise (· ≥ ·))
    {u V : ℕ} {J : Finset (Fin a.length)}
    (hJu : ∀ i ∈ J, u ≤ a[i])
    (hsum : ∑ i ∈ J, (a[i] + 1) ≤ V) :
    J.card ≤ starPackCapGe a u V := by
  let fl := a.filter (fun x => decide (u ≤ x))
  have hfl_eq : fl = a.take (countGe a u) := filter_ge_eq_take ha u
  have hfl_len : fl.length = countGe a u := rfl
  have hfl_le_a : fl.length ≤ a.length := List.length_filter_le ..
  have hJ_lt : ∀ i ∈ J, i.val < countGe a u := by
    intro i hi
    have hux : u ≤ a[i.val]'i.isLt := hJu i hi
    by_contra hge; push Not at hge
    have hsub : (Finset.univ.filter (fun j : Fin a.length => j.val ≤ i.val)) ⊆
        (Finset.univ.filter (fun j : Fin a.length => u ≤ a[j])) := by
      intro j hj
      have hjle := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases heq : j.val = i.val
      · have : j = i := Fin.ext heq; subst this; exact hux
      · have hlt : j.val < i.val := by omega
        have hpw : a[j.val]'j.isLt ≥ a[i.val]'i.isLt :=
          List.pairwise_iff_getElem.mp ha j.val i.val j.isLt i.isLt hlt
        change u ≤ a[j.val]'j.isLt; omega
    have hc := Finset.card_le_card hsub
    rw [← countGe_eq_card_fin] at hc
    have hc1 : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin a.length => j.val ≤ i.val)).card := by
      let f : Fin (i.val + 1) → Fin a.length := fun t => ⟨t.val, by omega⟩
      have hinj : Function.Injective f := fun _ _ h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hsub2 : (Finset.univ : Finset (Fin (i.val + 1))).image f ⊆
          Finset.univ.filter (fun j : Fin a.length => j.val ≤ i.val) := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega⟩
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc2
      exact hc2
    omega
  have hJ_le : J.card ≤ fl.length := by
    have hsub : J ⊆ Finset.univ.filter (fun i : Fin a.length => u ≤ a[i]) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJu i hi⟩
    have := Finset.card_le_card hsub
    rw [← countGe_eq_card_fin] at this
    omega
  have hdrop_le : (fl.drop (fl.length - J.card)).sum ≤ ∑ i ∈ J, a[i] := by
    let k := J.card
    let e := J.orderEmbOfFin (rfl : J.card = k)
    have hmono : ∀ (r s : Fin k), r.val ≤ s.val → (e r).val + (s.val - r.val) ≤ (e s).val := by
      intro r s hrs
      obtain ⟨d, hd⟩ : ∃ d, s.val = r.val + d := ⟨s.val - r.val, by omega⟩
      induction d generalizing s with
      | zero =>
        have : s = r := Fin.ext (by omega); subst this; omega
      | succ d ih =>
        have hs' : r.val + d < k := by omega
        let s' : Fin k := ⟨r.val + d, hs'⟩
        have h1 := ih s' (by dsimp [s']; omega) rfl
        have hlt : e s' < e s := e.strictMono (show s' < s by simp [Fin.lt_def, s']; omega)
        have hlt' : (e s').val < (e s).val := hlt
        change (e r).val + (s'.val - r.val) ≤ (e s').val at h1
        have hs'val : s'.val = r.val + d := rfl
        omega
    have he_bound : ∀ r : Fin k, (e r).val + (k - 1 - r.val) < fl.length := by
      intro r
      have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      let last : Fin k := ⟨k - 1, by omega⟩
      have h1 := hmono r last (by dsimp [last]; omega)
      have hmem_last : e last ∈ J := Finset.orderEmbOfFin_mem J rfl last
      have h2 : (e last).val < fl.length := by rw [hfl_len]; exact hJ_lt (e last) hmem_last
      have hlast_val : last.val = k - 1 := rfl
      omega
    have hsum_J : ∑ i ∈ J, a[i] = ∑ r : Fin k, a[e r] := by
      rw [← Finset.sum_image (f := fun i : Fin a.length => a[i]) (g := fun r : Fin k => e r)
        (fun _ _ _ _ h => e.injective h)]
      congr 1; ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have hrg : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact hrg
      · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem J rfl r
    have hdrop_sum : (fl.drop (fl.length - k)).sum =
        ∑ r : Fin k, (fl.drop (fl.length - k))[r.val]'(by simp; omega) := by
      have hdl : (fl.drop (fl.length - k)).length = k := by simp; omega
      have hof := List.ofFn_getElem (xs := fl.drop (fl.length - k))
      conv_lhs => rw [← hof]
      rw [List.sum_ofFn]
      refine Finset.sum_bij (fun (i : Fin (fl.drop (fl.length - k)).length) _ => ⟨i.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hsum_J, hdrop_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hidx_lt : fl.length - k + r.val < fl.length := by omega
    have hidx : (fl.drop (fl.length - k))[r.val]'(by simp; omega) =
        a[fl.length - k + r.val]'(by omega) := by
      rw [List.getElem_drop]
      have htake : fl[fl.length - k + r.val]'hidx_lt =
          (a.take (countGe a u))[fl.length - k + r.val]'(by rw [← hfl_eq]; exact hidx_lt) := by
        simp only [hfl_eq]
      rw [htake, List.getElem_take]
    rw [hidx]
    have hle_idx : (e r).val ≤ fl.length - k + r.val := by have := he_bound r; omega
    by_cases heq : (e r).val = fl.length - k + r.val
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp ha (e r).val (fl.length - k + r.val) (e r).isLt
        (by omega) (by omega)
  have hsum_split : ∑ i ∈ J, (a[i] + 1) = (∑ i ∈ J, a[i]) + J.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  exact starPackCap_ge_of_le (b' := fl) hJ_le (by omega)

/-- When `starPackCapGe (a.drop W) u V < countGe (a.drop W) u`, dropping the `W` largest
elements of antitone `a` does not shrink the `≥ u` packing capacity below `starPackCapGe a u V`. -/
lemma starPackCapGe_le_of_drop {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) {W u V : ℕ}
    (hlt : starPackCapGe (a.drop W) u V < countGe (a.drop W) u) :
    starPackCapGe a u V ≤ starPackCapGe (a.drop W) u V := by
  let a' := a.drop W
  let fl := a.filter (fun x => decide (u ≤ x))
  let fl' := a'.filter (fun x => decide (u ≤ x))
  let mR := starPackCap fl' V
  let k0 := starPackCap fl V
  have hcg_a' : countGe a' u = countGe a u - W := ns_countGe_drop_antitone ha W u
  have hfl_drop : fl' = fl.drop W := by
    dsimp only [fl', fl, a']
    rw [filter_ge_eq_take (List.Pairwise.drop ha) u, filter_ge_eq_take ha u, hcg_a', List.drop_take]
  have ⟨hk0_le, hk0_sum⟩ := starPackCap_mem_spec fl V
  have hfl'_len : fl'.length = countGe a' u := rfl
  have hfl_len : fl.length = countGe a u := rfl
  by_contra hgt; push Not at hgt
  have hgt_mk : mR < k0 := hgt
  have hm1_le : mR + 1 ≤ fl'.length := by rw [hfl'_len]; exact hlt
  have hdrop_eq : fl'.drop (fl'.length - (mR + 1)) = fl.drop (fl.length - (mR + 1)) := by
    rw [hfl_drop, List.drop_drop, List.length_drop]
    congr 1; rw [hfl'_len] at hm1_le; omega
  have hdrop_le2 : (fl.drop (fl.length - (mR + 1))).sum ≤ (fl.drop (fl.length - k0)).sum := by
    have : fl.drop (fl.length - (mR + 1)) =
        (fl.drop (fl.length - k0)).drop ((fl.length - (mR + 1)) - (fl.length - k0)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this]
    exact List.Sublist.sum_le_sum (List.drop_sublist ..) (fun _ _ => Nat.zero_le _)
  have hk0_sum' : (fl.drop (fl.length - k0)).sum + k0 ≤ V := hk0_sum
  have hsub_sum : (fl'.drop (fl'.length - (mR + 1))).sum + (mR + 1) ≤ V := by
    rw [hdrop_eq]; omega
  have hge_m1 : mR + 1 ≤ mR := starPackCap_ge_of_le (b' := fl') hm1_le hsub_sum
  omega

end Erdos561
