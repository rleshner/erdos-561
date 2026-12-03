module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigMixedRows

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma noTrig_tau_le_layerT {c : CaseIICtx} {a b k : ℕ} (sum : a+b=k) :
    tauAB c.H a b ≤ layerT c.H k := by
  have hi : a ∈ Icc 0 k := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  simpa only [layerT, show k-a=b by omega] using
    (Finset.le_sup (f := fun i => tauAB c.H i (k-i)) hi)

private theorem noTrig_row_sum {c : CaseIICtx} {F : Finset (List ℕ × List ℕ)}
    (valid : IsValidFam F) {r : ℕ} (hr : 2 ≤ r) :
    (∑ h ∈ Icc 1 c.D, if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)) ≤
      residualEdgeBound c F := by
  by_cases inside : r ≤ c.D
  · let f (h : ℕ) := if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)
    change (∑ h ∈ Icc 1 c.D, f h) ≤ _
    have eq := sum_Icc_split_skip f (M := r-1) (by omega) (by omega) inside
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at eq
    rw [Finset.Icc_eq_empty_of_lt (by omega : r-1<r), sum_empty, add_zero,
      show f r = 0 by simp only [f,lt_irrefl,if_false,ite_true], add_zero] at eq
    rw [eq]
    have lo (h : ℕ) (hh : h ∈ Icc 1 (r-1)) :
        f h ≤ max (layerW F h) (layerT c.H (r-1)) := by
      simp only [f,if_pos (show h<r by have := (mem_Icc.mp hh).2; omega)]
      exact le_max_left _ _
    have high (h : ℕ) (hh : h ∈ Icc (r+1) c.D) : f h ≤ layerT c.H (h-1) := by
      have hgt := (mem_Icc.mp hh).1
      simp only [f,if_neg (show ¬ h<r by omega),if_neg (show h≠r by omega),le_refl]
    exact (Nat.add_le_add (sum_le_sum lo) (sum_le_sum high)).trans
      ((Finset.le_sup (f:=familyPeelBound c F) (mem_Icc.mpr ⟨hr,inside⟩)).trans (le_max_right ..))
  · have eq : (∑ h ∈ Icc 1 c.D, if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)) =
        ∑ h ∈ Icc 1 c.D, layerW F h := by
      exact sum_congr rfl (fun h hh => if_pos (by have := (mem_Icc.mp hh).2; omega))
    rw [eq]
    exact (sum_layerW_Icc_le_targetLFam valid _).trans (le_max_left ..)

/-- Use the mixed family below the first unpaid row and hitting numbers above it.
The two distinguished rows cover the first-row loss and the omitted row. -/
private theorem noTrig_mixed_accounting {c : CaseIICtx} {F : Finset (List ℕ × List ℕ)}
    (valid : IsValidFam F) (edge : residualEdgeBound c F ≤ c.H.edgeSet.ncard)
    {m s L : ℕ} (hm : 2≤m) (ms : m<s) (sd : s≤c.D)
    (first : layerW c.F 1 ≤ c.Δ+layerW F 1+L)
    (gainM : layerW c.F m+L ≤ c.Δ+layerW F m)
    (gainS : layerW c.F s+L ≤ c.Δ+layerW F s)
    (tauM : layerW c.F m+L ≤ c.Δ+layerT c.H (m-1))
    (tauS : layerW c.F s+L ≤ c.Δ+layerT c.H (s-1))
    (tau : ∀ h ∈ Icc 2 c.D, layerW c.F h ≤ c.Δ+layerT c.H (h-1))
    (cheap : ∀ h ∈ Icc 2 c.D, c.Δ+layerW F h < layerW c.F h →
      layerW c.F h ≤ c.Δ+L+c.Bonus) : c.Goal := by
  classical
  let bad := (Icc 2 c.D).filter (fun h => c.Δ+layerW F h < layerW c.F h)
  let r := if ne : bad.Nonempty then bad.min' ne else c.D+1
  have rInfo : (r ∈ bad ∧ ∀ j ∈ bad, r≤j) ∨ (r=c.D+1 ∧ bad=∅) := by
    dsimp only [r]
    split
    · exact Or.inl ⟨min'_mem ..,fun j hj => min'_le bad _ hj⟩
    · exact Or.inr ⟨rfl,not_nonempty_iff_eq_empty.mp (by assumption)⟩
  have hr : 2 ≤ r := by
    rcases rInfo with ⟨hb,_⟩|⟨eq,_⟩
    · exact (mem_Icc.mp (mem_filter.mp hb).1).1
    · omega
  have regular {h} (range : h ∈ Icc 2 c.D) (before : h<r) :
      layerW c.F h ≤ c.Δ+layerW F h := by
    by_contra! fail
    have hb : h ∈ bad := mem_filter.mpr ⟨range,fail⟩
    rcases rInfo with ⟨_,min⟩|⟨_,empty⟩
    · exact (Nat.not_le_of_lt before) (min _ hb)
    · exact (Finset.notMem_empty _ (empty ▸ hb)).elim
  have cost (inside : r ≤ c.D) : layerW c.F r ≤ c.Δ+L+c.Bonus := by
    rcases rInfo with ⟨hb,_⟩|⟨eq,_⟩
    · exact cheap _ (mem_filter.mp hb).1 (mem_filter.mp hb).2
    · omega
  let f (h : ℕ) := if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)
  have donation {h} (eq : h=m ∨ h=s) : layerW c.F h+L ≤ c.Δ+f h := by
    have range : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨by omega,by omega⟩
    have fam : layerW c.F h+L ≤ c.Δ+layerW F h := eq.elim (fun e => e ▸ gainM) (fun e => e ▸ gainS)
    have hit : layerW c.F h+L ≤ c.Δ+layerT c.H (h-1) := eq.elim (fun e => e ▸ tauM) (fun e => e ▸ tauS)
    by_cases before : h<r
    · simpa only [f,if_pos before] using fam
    have ne : h≠r := by
      rintro rfl
      rcases rInfo with ⟨hb,_⟩|⟨e,_⟩
      · have unpaid := (mem_filter.mp hb).2; omega
      · have := (mem_Icc.mp range).2; omega
    simpa only [f,if_neg before,if_neg ne] using hit
  have each (h : ℕ) (hh : h ∈ Icc 1 c.D) :
      layerW c.F h + (if h=m then L else 0) + (if h=s then L else 0) ≤
        c.Δ + f h + (if h=1 then L else 0) + (if h=r then L+c.Bonus else 0) := by
    obtain ⟨start,stop⟩ := mem_Icc.mp hh
    by_cases em : h=m
    · have := donation (Or.inl em)
      simp only [if_pos em,if_neg (show h≠s by omega),add_zero]
      omega
    by_cases es : h=s
    · have := donation (Or.inr es)
      simp only [if_neg em,if_pos es,add_zero]; omega
    simp only [if_neg em,if_neg es, add_zero]
    by_cases one : h=1
    · subst h
      simpa only [f,if_pos (by omega : 1<r),ite_true,if_neg (by omega : 1≠r),add_zero] using first
    rw [if_neg one,add_zero]
    by_cases atR : h=r
    · subst h
      simpa only [f,if_neg (Nat.lt_irrefl _),ite_true,add_zero,Nat.add_assoc] using cost stop
    rw [if_neg atR,add_zero]
    by_cases before : h<r
    · simpa only [f,if_pos before] using regular (mem_Icc.mpr ⟨by omega,stop⟩) before
    · simpa only [f,if_neg before,if_neg atR] using tau h (mem_Icc.mpr ⟨by omega,stop⟩)
  have total := sum_le_sum each
  have missing : (if r ∈ Icc 1 c.D then L+c.Bonus else 0) ≤ L+c.Bonus := by split <;> omega
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc,
    Nat.add_sub_cancel,sum_ite_eq',if_pos (show m∈Icc 1 c.D from mem_Icc.mpr ⟨by omega,by omega⟩),
    if_pos (show s∈Icc 1 c.D from mem_Icc.mpr ⟨by omega,sd⟩),
    if_pos (show 1∈Icc 1 c.D from mem_Icc.mpr ⟨le_rfl,by omega⟩)] at total
  have bound := (noTrig_row_sum valid hr).trans edge
  change (∑ h ∈ Icc 1 c.D, f h) ≤ c.H.edgeSet.ncard at bound
  have tot : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have B : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  unfold CaseIICtx.Goal
  omega

/-- A later untrapped and uncovered row and an expensive interior minimum each
provide the same credit in the mixed residual family and in the hitting bound. -/
theorem noTrig_untrapped_interior_close {c : CaseIICtx} (top : CaseIITopData c) {m s : ℕ}
    (w : TrappedWitness c m) (hu : 2≤w.u) (hv : 2≤w.v)
    (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (out : s ∉ c.T) (bad : ¬ IsZOCovered c s) : c.Goal := by
  classical
  let p := gap2Q w.w_star w.b_star 2
  let L := w.w_star-p
  have hm := w.hh_bounds.1
  have sm : m∈Icc 2 c.D := mem_Icc.mpr w.hh_bounds
  have ss : s∈Icc 2 c.D := mem_Icc.mpr ⟨by omega,sd⟩
  obtain ⟨u,v,hu',hv',uv,_,raw⟩ := untrapped_bad_pack_obstruction c ss out bad w.hK
  have cap {i : ℕ} (hi : 2 ≤ i) : gap2Q w.w_star w.b_star i ≤ p :=
    Nat.div_le_div_left (by omega) (by decide)
  have cu := cap hu'
  have cv := cap hv'
  change (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star u) ≤ _ ∨
    (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star v) ≤ _ at raw
  have sr : layerW c.F s+L ≤ c.Δ+tauAB c.H (u-1) (v-1) := by
    dsimp only [L]
    rcases raw with h|h <;> omega
  have suv : (u-1)+(v-1)=s-1 := by omega
  by_cases paid : layerW c.F m ≤ c.Δ+L+c.Bonus
  · refine trig_close_skip_M1_surp c (M:=m-1) (by omega) (by omega) low
      (fun h => if h=s then L else 0) ?_ ?_
    · intro h hh
      by_cases heq : h=s
      · subst h; exact ⟨u-1,v-1,suv,by simpa only [ite_true] using sr⟩
      obtain ⟨a,b,sum,le⟩ := allTau h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
      exact ⟨a,b,sum,by simpa only [if_neg heq,add_zero] using le⟩
    · simpa only [sum_ite_eq',if_pos (show s∈Icc (m-1+2) c.D by simp only [mem_Icc]; omega),
        Nat.sub_add_cancel (by omega : 1≤m)] using paid
  obtain ⟨mr,mt⟩ := noTrig_mixed_trapped_credits top w hu hv (Nat.lt_of_not_ge paid)
  change layerW c.F m+L ≤ c.Δ+layerW (c.F_mixed w.K_star p) m at mr
  change layerW c.F m+L ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1) at mt
  have muv : w.u-1+(w.v-1)=m-1 := by have := w.huv; omega
  by_cases cash : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus+2*L
  · apply caseII_close_matching_surplus (fun h => (if h=m then L else 0)+(if h=s then L else 0))
    · intro h hh
      by_cases same : h=m
      · subst h
        exact ⟨_,_,muv,by simpa only [ite_true,if_neg (Nat.ne_of_lt ms),add_zero] using mt⟩
      by_cases other : h=s
      · subst h
        exact ⟨_,_,suv,by simpa only [if_neg same,ite_true,zero_add] using sr⟩
      simpa only [HasTauBound,if_neg same,if_neg other,add_zero] using allTau h hh
    · simpa only [sum_add_distrib,sum_ite_eq',if_pos sm,if_pos ss,two_mul] using cash
  have lost := Nat.lt_of_not_ge cash
  have long : ∀ z∈c.S', z<c.n.length → c.d+c.Δ-z<c.m.length →
      L<c.n.length-z ∧ L<c.m.length-(c.d+c.Δ-z) := by
    intro z hz nz mz
    have length := first_width_matching top hz nz mz
    omega
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have W3 : 3≤w.w_star := (c.hK_bounds w.hK).2.2.1
  have deflt : 3*w.b_star<2*w.w_star := by
    have geo := c.hK_bounds w.hK
    change 3*bdryDef c.G c.D w.K_star < 2*(w.K_star.card/2)
    omega
  have hp : 1≤p := by omega
  have pW : p≤w.w_star := by
    have := gap2Q_lt_w W3 deflt (by decide : 2≤2)
    change gap2Q w.w_star w.b_star 2≤w.w_star
    omega
  have source {h} (range : h∈Icc 2 c.D) (nt : h∉c.T) : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    by_contra! short
    exact nt (mem_trappedLayers_iff.mpr ⟨range,short⟩)
  have rows {h} (hh : 1≤h) (low : layerW c.F h ≤ c.Δ+layerW c.F' h) :
      layerW c.F h + (if ¬IsZOCovered c h ∧ 2≤h then L else 0) ≤
        c.Δ+layerW (c.F_mixed w.K_star p) h+(if h=1 then L else 0) :=
    noTrig_mixed_untrapped top w.hK peq hp pW long hh low
  have valid : IsValidFam (c.F_mixed w.K_star p) := isValidFam_shiftFam
    (cappedRemQ_spec c.hn _ _ _ hp).1 (cappedRemQ_spec c.hm _ _ _ hp).1 _ _ _
  apply noTrig_mixed_accounting (L:=L) valid (mixed_residual_bound c top.hk0 w.hK hp) hm ms sd
  · simpa only [show ¬(¬IsZOCovered c 1 ∧ 2≤1) by omega,if_false,if_pos rfl,ite_true,add_zero] using
      rows le_rfl c.h1_untrapped
  · exact mr
  · simpa only [if_pos (And.intro bad ((mem_Icc.mp ss).1)),if_neg (show s≠1 by omega),add_zero] using
      rows (by omega) (source ss out)
  · exact mt.trans (Nat.add_le_add_left (noTrig_tau_le_layerT muv) _)
  · exact sr.trans (Nat.add_le_add_left (noTrig_tau_le_layerT suv) _)
  · intro h hh
    obtain ⟨a,b,eq,le⟩ := allTau h hh
    exact le.trans (Nat.add_le_add_left (noTrig_tau_le_layerT eq) _)
  · intro h hh missed
    by_cases tr : h∈c.T
    · let orig := c.witness_of_mem_T tr
      obtain ⟨z,ks,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K orig w.hK (maximal _ orig.hK)
      have eqW : z.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) ks
      have eqB : z.b_star=w.b_star := congrArg (bdryDef c.G c.D) ks
      have pay := noTrig_mixed_trapped_pay top z
      dsimp only at pay
      rw [eqW,eqB,ks] at pay
      exact pay lost missed
    · have h2 := (mem_Icc.mp hh).1
      have bound := rows (by omega : 1≤h) (source hh tr)
      rw [if_neg (show h≠1 by omega),add_zero] at bound
      omega

end Erdos561
