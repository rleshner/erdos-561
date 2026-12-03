module

public import Erdos561.Gap2.CaseIK0.Gap2CaseIIK0Dispatch
public import Erdos561.Gap2.CaseII
public import Erdos561.Gap3.Leaf3.Gap3Leaf3PrefixCount

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Unconditional closure of the positive-top, zero-offset Branch I. -/
theorem pureBranchI_residual_shift : PureBranchIResidualShift :=
  pureBranchI_residual_shift_of_caseII gap2_caseII_close

/-- A degree-dependent width bound for all pairs of top heads. Here `B` bounds the
charge of a component and `(D+1-B)/2` is its minimum credit by parity. -/
theorem gap2_close_of_fibonacci_width {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (ha : 3 ≤ a.headD 0)
    (hb : 3 ≤ b.headD 0)
    (hsum : a.headD 0 + b.headD 0 = D + 2)
    (hWtop : layerW (shiftFam n m d S 0) (D+1) ≤ tauAB G (a.headD 0-1) (b.headD 0-1))
    (t : ℕ) (depth : D+1 < Nat.fib (t+3))
    (wide :
      let cap := (D-1)/3
      let B := if D ≤ 7 ∨ min (a.headD 0) (b.headD 0) = 3 then 1 else max 1 (cap-(D-cap)%2)
      B*(t*(D/2)) ≤ ((D+1-B)/2 - B)*layerW (shiftFam n m d S 0) (D+1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have head (l : List ℕ) (hl : IsValidSeq l) : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
    cases l with
    | nil => exact False.elim (hl.1 rfl)
    | cons => rfl
  have valid := isValidFam_shiftFam hn hm d S 0 _ hab
  rw [head a valid.1] at ha hsum hWtop wide
  rw [head b valid.2] at hb hsum hWtop wide
  rcases gap2_caseI_k0_or_untrapped hD hdeg hn hm hS hG hell a b hab ha hb hsum hWtop with
    done | ⟨e,_⟩
  · exact done
  let W := layerW (shiftFam n m d S 0) (D+1)
  let small := D ≤ 7 ∨ min (a[0]'(isValidSeq_length_pos valid.1)) (b[0]'(isValidSeq_length_pos valid.2)) = 3
  let B := if small then 1 else
        max 1 ((D-1)/3 - ((D-(D-1)/3)%2))
  let C := (D+1-B)/2
  change B*(t*(D/2)) ≤ (C-B)*W at wide
  have hbpos : 0 < B := by dsimp [B]; split <;> omega
  have hCB : B ≤ C := by dsimp [C,B]; split <;> omega
  have defect (K) (hK : K ∈ e.Ks) : bdryDef G D K ≤ B := by
    dsimp only [B]
    split
    · rename_i hs
      exact hs.elim (e.hbdry7 K hK) (e.hbdry_min K hK)
    · have := e.hbdry3 K hK
      have := (e.oddComponents K hK).hb_par
      omega
  have bounds (L : List (Finset (Fin N))) (sub : ∀ K ∈ L, K ∈ e.Ks) :
      (L.map (fun K => max 1 (bdryDef G D K))).sum ≤ B*L.length ∧
      C*L.length ≤ prefixCredit G D L := by
    induction L with
    | nil => simp [prefixCredit]
    | cons K L rec =>
      have hk := sub K (List.mem_cons_self ..)
      have hkB := defect K hk
      have hpar := (e.oddComponents K hk).hb_par
      have hcred : C ≤ (D-bdryDef G D K)/2 := by dsimp [C]; omega
      obtain ⟨h1,h2⟩ := rec (fun J hJ => sub J (List.mem_cons_of_mem K hJ))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,prefixCredit] at h1 h2 ⊢
      omega
  obtain ⟨charge,credit⟩ := bounds e.Ks (fun _ h => h)
  have hwidth : W ≤ B*e.Ks.length := (hWtop.trans e.htau).trans charge
  have paid : W+t*(D/2) ≤ prefixCredit G D e.Ks := by
    apply le_trans _ credit
    apply Nat.le_of_mul_le_mul_left _ hbpos
    calc B*(W+t*(D/2)) = B*W+B*(t*(D/2)) := Nat.mul_add ..
      _ ≤ B*W+(C-B)*W := Nat.add_le_add_left wide _
      _ = C*W := by rw [← Nat.add_mul]; congr 1; omega
      _ ≤ C*(B*e.Ks.length) := Nat.mul_le_mul_left C hwidth
      _ = B*(C*e.Ks.length) := by ring
  have pos : 1 ≤ W := by
    by_contra! hz
    have hzero : W=0 := by omega
    rw [hzero,Nat.mul_zero] at wide
    have ht : t ≠ 0 := by intro he; subst t; change D+1 < 2 at depth; omega
    exact (Nat.not_le_of_gt (Nat.mul_pos hbpos (Nat.mul_pos (by omega) (by omega)))) wide
  exact extraction_close_of_fibonacci_budget (by omega) hn hm hS hG hell ih e.hnd e.hdisj
    e.oddComponents e.hcover pos t depth (Or.inr paid)

/-- For top heads with minimum three, or in degrees five through seven, every
extracted component has boundary at most one. Its credit then depends only on
the degree. A sufficiently wide top layer pays every trapped height. -/
theorem gap2_close_of_wide_top {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (ha : 3 ≤ a.headD 0)
    (hb : 3 ≤ b.headD 0)
    (hsum : a.headD 0 + b.headD 0 = D + 2)
    (hWtop : layerW (shiftFam n m d S 0) (D+1) ≤ tauAB G (a.headD 0-1) (b.headD 0-1))
    (small : D ≤ 7 ∨ min (a.headD 0) (b.headD 0) = 3)
    (wide : D*(D/2+1) ≤ (2*(D/2)-2)*layerW (shiftFam n m d S 0) (D+1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let q := D/2
  have depth : D+1 < Nat.fib (q+1+3) := by
    by_cases h : q ≤ 2
    · have hq : q = 2 := by dsimp [q] at *; omega
      rw [hq]
      change D+1 < 8
      dsimp [q] at h
      omega
    · have a := Nat.le_fib_self (n := q+2) (by omega)
      have b := Nat.le_fib_self (n := q+3) (by omega)
      have f := Nat.fib_add_two (n := q+2)
      change Nat.fib (q+1+3) = Nat.fib (q+2)+Nat.fib (q+3) at f
      dsimp only [q] at *
      omega
  apply gap2_close_of_fibonacci_width hD hdeg hn hm hS hG hell ih hab ha hb hsum hWtop (q+1) depth
  simp only [if_pos small,Nat.add_sub_cancel,Nat.one_mul]
  change D*(q+1) ≤ (2*q-2)*_ at wide
  have hq : 2*q ≤ D := by dsimp [q]; omega
  have qpos : 1 ≤ q := by dsimp [q]; omega
  have measure := Nat.mul_le_mul_right (q+1) hq
  have coeff : 2*q-2 = 2*(q-1) := by omega
  rw [coeff,Nat.mul_assoc] at wide
  rw [Nat.mul_assoc] at measure
  change (q+1)*q ≤ (q-1)*layerW (shiftFam n m d S 0) (D+1)
  rw [Nat.mul_comm (q+1) q]
  omega

/-- Long consecutive runs of source shifts close Gap 2 at any top width.
A small component is absorbed by the runs. A larger component supplies
an independent set of `q` full-degree vertices that pays the layer cost. -/
theorem gap2_close_of_source_intervals {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (ha : 3 ≤ a.headD 0)
    (hb : 3 ≤ b.headD 0)
    (hsum : a.headD 0 + b.headD 0 = D + 2)
    (hWtop : layerW (shiftFam n m d S 0) (D+1) ≤ tauAB G (a.headD 0-1) (b.headD 0-1))
    (p q : ℕ) (hq : 1 ≤ q)
    (runs : SourceRuns n m d S p)
    (long :
      let m₀ := if D ≤ 7 ∨ min (a.headD 0) (b.headD 0) = 3 then max 1 (layerW (shiftFam n m d S 0) (D+1)) else 1
      (q-m₀)*(D+1) < 2*p+5)
    (cost : (∑ h ∈ Icc 1 (D+1), min q (layerW (shiftFam n m d S 0) h)) ≤ q*D) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have head (l : List ℕ) (hl : IsValidSeq l) : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
    cases l with
    | nil => exact False.elim (hl.1 rfl)
    | cons => rfl
  have valid := isValidFam_shiftFam hn hm d S 0 _ hab
  rw [head a valid.1] at ha hsum hWtop long
  rw [head b valid.2] at hb hsum hWtop long
  rcases gap2_caseI_k0_or_untrapped hD hdeg hn hm hS hG hell a b hab ha hb hsum hWtop with
    done | ⟨e,_⟩
  · exact done
  by_cases small : ∀ K ∈ e.Ks, K.card/2 ≤ p+e.X.card+1
  · have full := shiftFam_eq_full_of_source_runs (k := 0) hS runs e.Ks e.hnd e.X
      (fun K hK => by have := small K hK; omega)
    exact shiftFam_close_of_full_effective_shifts (by omega) hn hm hS hG hell ih e.Ks e.hnd
      e.hdisj e.hne e.oddComponents e.hedges
      (hWtop.trans (e.htau.trans ((Nat.le_add_right ..).trans e.hbudget))) e.X e.hcover full
  · push Not at small
    obtain ⟨K,hK,large⟩ := small
    have odd := oddDegDComp_card_eq (e.oddComponents K hK)
    let W := layerW (shiftFam n m d S 0) (D+1)
    let smallBoundary := D ≤ 7 ∨ min (a[0]'(isValidSeq_length_pos valid.1)) (b[0]'(isValidSeq_length_pos valid.2)) = 3
    let m₀ := if smallBoundary then max 1 W else 1
    change (q-m₀)*(D+1) < 2*p+5 at long
    have count : m₀ ≤ e.Ks.length := by
      have nonempty : 0 < e.Ks.length := List.length_pos_iff.mpr e.hne
      dsimp only [m₀]
      split
      · rename_i bc
        have map : e.Ks.map (fun J => max 1 (bdryDef G D J)) = e.Ks.map (fun _ => 1) :=
          List.map_congr_left fun J hj => max_eq_left (bc.elim (e.hbdry7 J hj) (e.hbdry_min J hj))
        have paid := hWtop.trans e.htau
        rw [map] at paid
        exact max_le nonempty (by simpa [W] using paid)
      · exact nonempty
    let V := e.Ks.toFinset.biUnion id
    have full (v) (hv : v ∈ V) : G.degree v = D := by
      obtain ⟨J,hJ,hvJ⟩ := mem_biUnion.mp hv
      exact (e.hcomp J (List.mem_toFinset.mp hJ)).hdeg_G v hvJ
    have dis : (e.Ks.toFinset : Set (Finset (Fin N))).PairwiseDisjoint id :=
      fun J hj C hc ne => e.hdisj.forall (List.mem_toFinset.mp hj) (List.mem_toFinset.mp hc) ne
    have rest := Finset.sum_le_sum (s := e.Ks.toFinset.erase K) (fun J hj =>
      (e.hcomp J (List.mem_toFinset.mp (Finset.mem_of_mem_erase hj))).hge)
    have inK := List.mem_toFinset.mpr hK
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem inK,List.toFinset_card_of_nodup e.hnd] at rest
    have sizeV : V.card = K.card + (∑ J ∈ e.Ks.toFinset.erase K, J.card) :=
      (card_biUnion dis).trans (Finset.add_sum_erase e.Ks.toFinset Finset.card inK).symm
    have units : q-1 ≤ (q-m₀)+(e.Ks.length-1) := by omega
    have cap := Nat.mul_le_mul_right (D+1) units
    rw [Nat.add_mul] at cap
    obtain ⟨U,size,degree,empty⟩ := exists_independent_degree_cut (by omega : 1 ≤ D) hdeg V full
      (show (q-1)*(D+1) < V.card by omega)
    have bound := shiftFam_vertex_set_bound hn hm hS hG ih (Finset.card_pos.mp (by omega : 0 < U.card))
    change targetLFam (shiftFam n m d S 0) + (∑ v ∈ U, G.degree v) ≤ G.edgeSet.ncard +
      (inducedOn G U).edgeSet.ncard + ∑ h ∈ Icc 1 (ellFam (shiftFam n m d S 0) 2),
        min U.card (layerW (shiftFam n m d S 0) h) at bound
    rw [sum_congr rfl degree,sum_const,nsmul_eq_mul,Nat.cast_id,size,hell,empty] at bound
    omega

/-- If every live source shift belongs to a consecutive run reaching an end
with at most one star left on one side, Gap 2 closes for every top width. -/
theorem gap2_close_of_terminal_source_runs {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (ha : 3 ≤ a.headD 0)
    (hb : 3 ≤ b.headD 0)
    (hsum : a.headD 0 + b.headD 0 = D + 2)
    (hWtop : layerW (shiftFam n m d S 0) (D+1) ≤ tauAB G (a.headD 0-1) (b.headD 0-1))
    (terminal : SourceRuns n m d S (d+1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have runs := (sourceRuns_iff_terminal hS).mpr terminal
  let F := shiftFam n m d S 0
  let q := max 1 (layerW F D + layerW F (D+1))
  apply gap2_close_of_source_intervals hD hdeg hn hm hS hG hell ih hab ha hb hsum hWtop
    (q*(D+1)) q (le_max_left ..) (runs _)
  · dsimp only
    have bound (m : ℕ) : (q-m)*(D+1) ≤ q*(D+1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact (bound _).trans_lt (by omega)
  · exact sum_layerW_min_le_of_last_two F (by omega) (le_max_right ..)

end Erdos561
