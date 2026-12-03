module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset

namespace Erdos561

/-- Helper: split `∑ h ∈ Icc 1 D, f h` at `M` (`M ≤ D`). -/
lemma sum_Icc_split_at {D M : ℕ} (hMD : M ≤ D) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + ∑ h ∈ Finset.Icc (M + 1) D, f h := by
  have hunion : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Case C1 (`dpZ` at `M`): every `h ∈ Icc 1 M` has `W h ≤ Δ + W' h`, and every `h ∈ Icc (M + 1) D`
has `W h ≤ Δ + tau h`. -/
lemma trig_C1_dpZ_arith {D M Δ E_const need eH : ℕ} (hMD : M ≤ D)
    (hBonus : need ≤ E_const) (W W' tau : ℕ → ℕ)
    (hdpZ : (∑ h ∈ Finset.Icc 1 M, W' h) + ∑ h ∈ Finset.Icc (M + 1) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hhi : ∀ h ∈ Finset.Icc (M + 1) D, W h ≤ Δ + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  rw [sum_Icc_split_at hMD W]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have h2 : ∑ h ∈ Finset.Icc (M + 1) D, W h ≤ (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, W h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tau h) := Finset.sum_le_sum hhi
      _ = (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : D + 1 - (M + 1) = D - M := by omega
          rw [this]
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  omega

/-- Case C2 (`T = {D}`): every `h ∈ Icc 1 (D - 1)` has `W h ≤ Δ + W' h`, and `W D ≤ Δ + tauD`. -/
lemma trig_C2_top_arith {D Δ E_const need tauD eH : ℕ} (hD1 : 1 ≤ D)
    (hBonus : need ≤ E_const) (W W' : ℕ → ℕ)
    (hbase : (∑ h ∈ Finset.Icc 1 (D - 1), W' h) + tauD ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 (D - 1), W h ≤ Δ + W' h)
    (hWD : W D ≤ Δ + tauD) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsplit : ∑ h ∈ Finset.Icc 1 D, W h = (∑ h ∈ Finset.Icc 1 (D - 1), W h) + W D := by
    have h1 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega), add_comm]
  have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), W h ≤ (D - 1) * Δ + ∑ h ∈ Finset.Icc 1 (D - 1), W' h := by
    calc ∑ h ∈ Finset.Icc 1 (D - 1), W h
        ≤ ∑ h ∈ Finset.Icc 1 (D - 1), (Δ + W' h) := Finset.sum_le_sum hlow
      _ = (D - 1) * Δ + ∑ h ∈ Finset.Icc 1 (D - 1), W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmul : (D - 1) * Δ + Δ = D * Δ := by
    have : (D - 1) + 1 = D := by omega
    nlinarith
  omega

/-- Case C3 (`topTau_zero` at `M < D`): `Icc 1 M` untrapped, `M + 1` bounded by `tau0`,
`Icc (M + 2) D` bounded by `tau`. -/
lemma trig_C3_topTau_zero_arith {D M Δ E_const need tau0 eH : ℕ} (hMD : M + 1 ≤ D)
    (hBonus : need ≤ E_const) (W W' tau : ℕ → ℕ)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, W' h) + tau0 + ∑ h ∈ Finset.Icc (M + 2) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hM1 : W (M + 1) ≤ Δ + tau0)
    (hhi : ∀ h ∈ Finset.Icc (M + 2) D, W h ≤ Δ + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsp1 := sum_Icc_split_at (by omega : M ≤ D) W
  have hsp2 : ∑ h ∈ Finset.Icc (M + 1) D, W h = W (M + 1) + ∑ h ∈ Finset.Icc (M + 2) D, W h := by
    have h1 : Finset.Icc (M + 1) D = insert (M + 1) (Finset.Icc (M + 2) D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have h2 : ∑ h ∈ Finset.Icc (M + 2) D, W h ≤ (D - (M + 1)) * Δ + ∑ h ∈ Finset.Icc (M + 2) D, tau h := by
    calc ∑ h ∈ Finset.Icc (M + 2) D, W h
        ≤ ∑ h ∈ Finset.Icc (M + 2) D, (Δ + tau h) := Finset.sum_le_sum hhi
      _ = (D - (M + 1)) * Δ + ∑ h ∈ Finset.Icc (M + 2) D, tau h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : D + 1 - (M + 2) = D - (M + 1) := by omega
          rw [this]
  have hmul : M * Δ + Δ + (D - (M + 1)) * Δ = D * Δ := by
    have : M + 1 + (D - (M + 1)) = D := by omega
    nlinarith
  omega

/-- Case C4 (`dpAB` at `M`): skips `M + 1`, closes whenever the skipped layer `W (M + 1)`
is paid for by `Bonus` plus the net surplus on `Icc (M + 2) D`. -/
lemma trig_C4_dpAB_arith {D M Δ E_const need eH : ℕ} (hMD : M + 1 ≤ D)
    (W W' tau : ℕ → ℕ)
    (hdpAB : (∑ h ∈ Finset.Icc 1 M, W' h) + ∑ h ∈ Finset.Icc (M + 2) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hpay : W (M + 1) + (∑ h ∈ Finset.Icc (M + 2) D, W h) + need ≤
      (D - M) * Δ + E_const + ∑ h ∈ Finset.Icc (M + 2) D, tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsp1 := sum_Icc_split_at (by omega : M ≤ D) W
  have hsp2 : ∑ h ∈ Finset.Icc (M + 1) D, W h = W (M + 1) + ∑ h ∈ Finset.Icc (M + 2) D, W h := by
    have h1 : Finset.Icc (M + 1) D = insert (M + 1) (Finset.Icc (M + 2) D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    have : M + (D - M) = D := by omega
    nlinarith
  omega

/-- Case C4 (`topTau_skip` at `M`): keeps `M + 1`, skips `M + 2`, keeps `Icc (M + 3) D`. -/
lemma trig_C4_topTau_skip_arith {D M Δ E_const need tau0 eH : ℕ} (hMD : M + 2 ≤ D)
    (W W' tau : ℕ → ℕ)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, W' h) + tau0 + ∑ h ∈ Finset.Icc (M + 3) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hpay : W (M + 1) + W (M + 2) + (∑ h ∈ Finset.Icc (M + 3) D, W h) + need ≤
      (D - M) * Δ + E_const + tau0 + ∑ h ∈ Finset.Icc (M + 3) D, tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsp1 := sum_Icc_split_at (by omega : M ≤ D) W
  have hsp2 : ∑ h ∈ Finset.Icc (M + 1) D, W h =
      W (M + 1) + W (M + 2) + ∑ h ∈ Finset.Icc (M + 3) D, W h := by
    have h1 : Finset.Icc (M + 1) D = insert (M + 1) (insert (M + 2) (Finset.Icc (M + 3) D)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    have : M + (D - M) = D := by omega
    nlinarith
  omega

/-- Pure `ℕ` bound: for `3 ≤ w`, `3 * b < 2 * w`, `4 ≤ u`, `Q := (2 * w + 1 + b) / (u + 1)`
satisfies `3 * (w - Q) ≥ w` (and `2 * (w - Q) + 1 ≥ w` whenever `5 * b ≤ 2 * w`). -/
lemma trig_Q4_surplus_bounds {w b u : ℕ} (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hu : 4 ≤ u) :
    let Q := (2 * w + 1 + b) / (u + 1)
    Q < w ∧ w ≤ 3 * (w - Q) ∧ (3 * b ≤ w → w - 1 ≤ 2 * (w - Q)) := by
  intro Q
  have hQ_le : Q ≤ (2 * w + 1 + b) / 5 := Nat.div_le_div_left (by omega) (by omega)
  have h5Q : 5 * Q ≤ 2 * w + 1 + b := by
    have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
  refine ⟨by omega, by omega, fun hb' => by omega⟩

/-- The only two thresholds at which a half-shift can lower a count. -/
def balancedCountLoss (p e j : ℕ) := if j=1 then p+e else if j=2 then (p+1+2*e)/3 else 0

private theorem sum_successive_excess (f : ℕ → ℕ) (anti : Antitone f) (k d : ℕ) :
    (∑ h ∈ Icc 1 k, (f (h-1) - f h - d)) ≤ f 0 - f k - d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_split_at (Nat.le_succ k), Icc_self, sum_singleton, Nat.add_sub_cancel]
    have mono := anti (Nat.le_succ k)
    have zero := anti (Nat.zero_le k)
    change f (k+1) ≤ f k at mono
    omega

set_option maxHeartbeats 700000 in
/-- The mixed remainder at offset zero or half of the component size pays every
row except the quantified losses at heights one, two, the trigger, and the top. -/
theorem sum_balanced_widths (active : Prop) {p e A B D t : ℕ} (hp : 1 ≤ p) (he : e ≤ 1)
    (heads : A+B=D+2) (ha : 3 ≤ A) (hb : 3 ≤ B) (hB : ¬active → 4 ≤ B) (ht : 3 < t) (htD : t < D)
    {n m x y L M : ℕ → ℕ} (lastA : n A=1) (lastB : m B=1)
    (top : L (D+1) ≤ 1) (trapped : 2*p < L t)
    (attain : ∀ h ∈ Icc 1 D, ∃ i j, 1 ≤ i ∧ i ≤ A ∧ 1 ≤ j ∧ j ≤ B ∧ i+j=h+1 ∧
      L h ≤ n i + m j - 1)
    (inside : ∃ i j, 2 ≤ i ∧ i ≤ A ∧ 2 ≤ j ∧ j ≤ B ∧ i+j=t+1 ∧ L t ≤ n i + m j - 1 ∧ (¬active → 3 ≤ j))
    (left : ∀ i, 1 ≤ i → n i ≤ x i + balancedCountLoss p e i)
    (right : ∀ j, 1 ≤ j → m j ≤ y j + balancedCountLoss p e j)
    (anti : ¬active → Antitone n) (wide : ¬active → 2*p+e < m 1)
    (support : ∀ i j, 1 ≤ i → i ≤ A → 1 ≤ j → j ≤ B → p < n i ∨ p < m j →
      x i + y j ≤ M (i+j-1) + p+1 ∨ (¬active ∧ j=2 ∧ 3 ≤ i ∧ n i ≤ p ∧ m 2 ≤ p+(p+1+2*e)/3))
    (alternate : ¬active → ∀ i, 3 ≤ i → i < A → n (i+1) + m 1 ≤ M (i+1) + (2*p+e)+1) :
    (∑ h ∈ Icc 1 (D+1), L h) ≤ (∑ h ∈ Icc 1 (D+1), M h) + D*(2*p+e)+3 := by
  classical
  let a := (p+1+2*e)/3
  have small : 2*a ≤ p+e := by dsimp [a]; omega
  let f (i : ℕ) := min p (n i)
  let charge (h : ℕ) := if active ∨ A=3 ∨ p+a < m 2 then 0 else f (h-1) - f h - (m 1 - m 2)
  let penCost := if active ∨ A=3 then p+a else p
  let gain := fun h => if h=1 then 3*p+2*e else if h=2 then 2*p+e+a else if h=t then p+a
    else if h=D then penCost else 2*p+e
  have h2t : 2 < t := by omega
  have cost (h) (hh : h∈Icc 1 D) : L h ≤ M h + charge h + gain h := by
    obtain ⟨i,j,hi,hiA,hj,hjB,eq,ach,htIJ⟩ :
        ∃ i j, 1 ≤ i ∧ i ≤ A ∧ 1 ≤ j ∧ j ≤ B ∧ i+j=h+1 ∧ L h ≤ n i + m j-1 ∧
          (h=t → 2 ≤ i ∧ 2 ≤ j ∧ (¬active → 3 ≤ j)) := by
      by_cases eq : h=t
      · subst h
        obtain ⟨i,j,hi,hiA,hj,hjB,hs,hw,hjweak⟩ := inside
        exact ⟨i,j,by omega,hiA,by omega,hjB,hs,hw,fun _ => ⟨hi,hj,hjweak⟩⟩
      · obtain ⟨i,j,hi,hiA,hj,hjB,hs,hw⟩ := attain h hh
        exact ⟨i,j,hi,hiA,hj,hjB,hs,hw,fun he => (eq he).elim⟩
    have leI := left i hi
    have leJ := right j hj
    have dIJ : h=D → (i=A ∧ j=B-1) ∨ (i=A-1 ∧ j=B) := by omega
    have ijh : i+j-1=h := by omega
    have ij1 : h=1 → i=1 ∧ j=1 := by omega
    have ij2 : h=2 → (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by omega
    have general : 3 ≤ h → balancedCountLoss p e i + balancedCountLoss p e j ≤ p + e := by
      intro high
      unfold balancedCountLoss
      split_ifs <;> dsimp [a] at small <;> omega
    by_cases high : p < n i ∨ p < m j
    · rcases support i j hi hiA hj hjB high with support' | ⟨weak, j2, i3, ni, m2⟩
      swap
      · have ir : h=i+1 := by omega
        have h1 : h≠1 := by omega
        have h2 : h≠2 := by omega
        have ht' : h≠t := fun e => by have := (htIJ e).2.2 weak; omega
        have hd' : h≠D := by have := hB weak; omega
        simp only [gain,if_neg h1,if_neg h2,if_neg ht',if_neg hd']
        rw [j2] at ach
        by_cases last : i=A
        · rw [last,lastA] at ach
          dsimp only [a] at small
          omega
        have mw := wide weak
        have hi' : i<A := by omega
        have cnt := alternate weak i i3 hi'
        rw [← ir] at cnt
        rw [show n h = n (i+1) from congrArg n ir] at cnt
        have drop : f (h-1)=n i := by simp only [ir,Nat.add_sub_cancel,f,min_eq_right ni]
        have next : f h = n (i+1) := by
          simp only [ir,f,min_eq_right ((anti weak (Nat.le_succ i)).trans ni)]
        simp only [charge,if_neg (show ¬(active ∨ A=3 ∨ p+a < m 2) by rintro (ha | h | hm); exact weak ha; omega; dsimp only [a] at hm; omega),drop,next]
        omega
      have pay : L h ≤ M h + p + balancedCountLoss p e i + balancedCountLoss p e j := by
        rw [ijh] at support'
        omega
      by_cases one : h=1
      · obtain ⟨ei,ej⟩ := ij1 one
        rw [ei,ej] at pay
        norm_num [balancedCountLoss] at pay
        simp only [gain, if_pos one]
        omega
      by_cases two : h=2
      · simp only [gain,if_neg one,if_pos two]
        rcases ij2 two with ⟨ei,ej⟩ | ⟨ei,ej⟩ <;> rw [ei,ej] at pay <;> norm_num [balancedCountLoss] at pay <;>
          dsimp only [a] <;> omega
      by_cases trig : h=t
      · obtain ⟨i2,j2,_⟩ := htIJ trig
        have ij : 3 ≤ i ∨ 3 ≤ j := by omega
        have bond : balancedCountLoss p e i + balancedCountLoss p e j ≤ a := by
          unfold balancedCountLoss
          split_ifs <;> dsimp [a] <;> omega
        simp only [gain, if_neg one,if_neg two,if_pos trig]
        omega
      by_cases pen : h=D
      · have ij := dIJ pen
        have pi : 2 ≤ i := by omega
        have pj : 2 ≤ j := by omega
        have oneHigh : 3 ≤ i ∨ 3 ≤ j := by omega
        simp only [gain,if_neg one,if_neg two,if_neg trig,if_pos pen]
        by_cases lowA : active ∨ A=3
        · simp only [penCost,if_pos lowA]
          have loss : balancedCountLoss p e i + balancedCountLoss p e j ≤ a := by
            unfold balancedCountLoss; split_ifs <;> dsimp only [a] <;> omega
          omega
        · have pi' : 3 ≤ i := by have : A ≠ 3 := fun h => lowA (Or.inr h); omega
          have pj' : 3 ≤ j := by have := hB (fun a => lowA (Or.inl a)); omega
          simp only [penCost,if_neg lowA]
          have losses : balancedCountLoss p e i + balancedCountLoss p e j = 0 := by
            simp [balancedCountLoss,show i≠1 by omega,show i≠2 by omega,show j≠1 by omega,show j≠2 by omega]
          omega
      have := general (by have := mem_Icc.mp hh; omega)
      simp only [gain,if_neg one,if_neg two,if_neg trig,if_neg pen]
      omega
    · push Not at high
      by_cases pen : h=D
      · have i1 : h≠1 := by omega
        have i2 : h≠2 := by omega
        have it : h≠t := by omega
        simp only [gain,if_neg i1,if_neg i2,if_neg it,if_pos pen]
        have bound : p ≤ penCost := by dsimp [penCost]; split_ifs <;> omega
        rcases dIJ pen with ⟨ei,_⟩ | ⟨_,ej⟩
        · rw [ei,lastA] at ach
          omega
        · rw [ej,lastB] at ach
          omega
      have ht' : h≠t := fun eq' => by subst eq'; omega
      simp only [gain,if_neg ht', if_neg pen]
      split_ifs <;> omega
  have s := sum_le_sum cost
  simp only [sum_add_distrib] at s
  have Dhi : 4 ≤ D := by omega
  have gsum : (∑ h ∈ Icc 1 D, charge h) + (∑ h ∈ Icc 1 D, gain h) ≤ D*(2*p+e)+2 := by
    have row (h) (_ : h∈Icc 1 D) : gain h + (if h=t then p+e-a else 0) + (if h=D then 2*p+e-penCost else 0) =
        2*p+e + (if h=1 then p+e else 0) + (if h=2 then a else 0) := by
      dsimp only [gain]
      simp only [penCost]
      split_ifs <;> omega
    have z := sum_congr rfl row
    simp only [sum_add_distrib,sum_ite_eq',if_pos (mem_Icc.mpr ⟨by omega,by omega⟩ : t ∈ Icc 1 D),
      if_pos (mem_Icc.mpr ⟨by omega,le_rfl⟩ : D ∈ Icc 1 D),
      if_pos (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 D),
      if_pos (mem_Icc.mpr ⟨by omega,by omega⟩ : 2 ∈ Icc 1 D),
      sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.cast_id,Nat.add_sub_cancel] at z
    rw [Nat.mul_add]
    by_cases low : active ∨ A=3
    · simp only [charge,if_pos (by tauto : active ∨ A=3 ∨ p+a < m 2),sum_const_zero,zero_add]
      simp only [penCost,if_pos low] at z
      dsimp only [a] at small z
      omega
    · have weak : ¬ active := fun a => low (Or.inl a)
      have wide := wide weak
      simp only [penCost,if_neg low] at z
      have Abig : A≠3 := by tauto
      have monotone : Antitone f := fun i j hij => min_le_min_left p (anti weak hij)
      have total := sum_successive_excess f monotone D (m 1 - m 2)
      have start : f 0 ≤ p := min_le_left ..
      by_cases affordable : m 2 ≤ p+a
      · simp only [charge,if_neg (show ¬(active ∨ A=3 ∨ p+a < m 2) from fun h => h.elim weak (fun k => k.elim Abig (Nat.not_lt.mpr affordable)))]
        dsimp only [a] at affordable z small
        omega
      · simp only [charge,if_pos (Or.inr (Or.inr (Nat.lt_of_not_ge affordable))),sum_const_zero,zero_add]
        dsimp only [a] at z small
        omega
  rw [sum_Icc_split_at (Nat.le_succ D) L, sum_Icc_split_at (Nat.le_succ D) M, Icc_self, sum_singleton, sum_singleton]
  omega

end Erdos561
