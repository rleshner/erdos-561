module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiPack
public import Erdos561.Step3.Step3Branch1Resid


public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma exists_tauAB_eq_layerT {N : ℕ} (H : SimpleGraph (Fin N)) (k : ℕ) :
    ∃ a b, a + b = k ∧ tauAB H a b = layerT H k := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 k)
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ (fun j => tauAB H j (k - j))
  exact ⟨a, k - a, Nat.add_sub_of_le (Finset.mem_Icc.mp ha).2, he.symm⟩

/-- At pivot `s`, each lower layer can contribute its residual-family weight or
the pivot hitting number. Every higher layer contributes its best hitting number. -/
@[expose] noncomputable def familyPeelBound (c : CaseIICtx) (F : Finset (List ℕ × List ℕ)) (s : ℕ) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (s - 1), max (layerW F j) (layerT c.H (s - 1))) +
    ∑ j ∈ Finset.Icc (s + 1) c.D, layerT c.H (j - 1)

lemma familyPeelBound_le_edges {c : CaseIICtx} {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hs : ∀ x ∈ S, x ≤ d)
    (arrow : ArrowsFam c.H (shiftFam n m d S c.k))
    (smaller : targetLFam (shiftFam n m d S c.k) < c.L_bound) {s : ℕ} (hs2 : 2 ≤ s) (hsD : s ≤ c.D) :
    familyPeelBound c (shiftFam n m d S c.k) s ≤ c.H.edgeSet.ncard := by
  classical
  choose a b hab hτ using exists_tauAB_eq_layerT c.H
  let P := Finset.Icc 1 (s - 1)
  let W := layerW (shiftFam n m d S c.k)
  let τ := layerT c.H (s - 1)
  let A := P.filter (fun j => τ ≤ W j)
  have hP : P.card = s - 1 := by simp only [P, Nat.card_Icc, Nat.add_sub_cancel]
  have hA : A ⊆ P := Finset.filter_subset _ _
  have hAD : A ⊆ Finset.Icc 1 c.D := fun j hj => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA hj)).1,
      le_trans (Finset.mem_Icc.mp (hA hj)).2 (le_trans (Nat.sub_le _ _) hsD)⟩
  have hAcard : A.card ≤ s - 1 := hP ▸ Finset.card_le_card hA
  have hcard := @Finset.card_filter_add_card_filter_not _ P (fun j => τ ≤ W j) _ _
  change A.card + _ = P.card at hcard
  rw [hP] at hcard
  have hlow : (∑ j ∈ P, max (W j) τ) = (∑ j ∈ A, W j) + (s - 1 - A.card) * τ := by
    simp_rw [max_comm (W _) τ, max_def]
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [← hcard, Nat.add_sub_cancel_left]
    rfl
  have h := golden_peel_tauAB_tail
    hn hm hs arrow c.hIH smaller A hAD hs2 hAcard (hab (s - 1))
    (fun j => a (j - 1)) (fun j => b (j - 1)) (fun j _ => hab (j - 1))
  change (∑ j ∈ A, W j) + (s - 1 - A.card) * _ + _ ≤ _ at h
  simp only [hτ] at h
  change (∑ j ∈ P, max (W j) τ) + _ ≤ _
  rwa [hlow]

/-- The residual graph pays the whole induction target and each peel bound. -/
@[expose] noncomputable def residualEdgeBound (c : CaseIICtx) (F : Finset (List ℕ × List ℕ)) : ℕ :=
  max (targetLFam F) ((Icc 2 c.D).sup (familyPeelBound c F))

theorem residualEdgeBound_le_edges {c : CaseIICtx} {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hs : ∀ x ∈ S, x ≤ d)
    (arr : ArrowsFam c.H (shiftFam n m d S c.k))
    (lt : targetLFam (shiftFam n m d S c.k) < c.L_bound) :
    residualEdgeBound c (shiftFam n m d S c.k) ≤ c.H.edgeSet.ncard :=
  max_le (c.hIH le_rfl hn hm hs arr lt) (Finset.sup_le fun _ hj =>
    familyPeelBound_le_edges hn hm hs arr lt (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)

private lemma arrows_of_smaller_counts {N : Nat} {H : SimpleGraph (Fin N)} {a b r s : List Nat}
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hr : IsValidSeq r) (hs : IsValidSeq s)
    (hR : ∀ j, 1 ≤ j → countGe r j ≤ countGe a j)
    (hB : ∀ j, 1 ≤ j → countGe s j ≤ countGe b j)
    (arr : Arrows H (starForestL a) (starForestL b)) : Arrows H (starForestL r) (starForestL s) := by
  intro C hC
  rcases arr C hC with red | blue
  · exact Or.inl (starForestL_isContained_of_countGe_le hr ha hR red)
  · exact Or.inr (starForestL_isContained_of_countGe_le hs hb hB blue)


private theorem arrows_from_residual_shift {N d e x y : Nat} {H : SimpleGraph (Fin N)} {S : Finset Nat}
    {n m a b : List Nat} (hn : IsValidSeq n) (hm : IsValidSeq m) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (arr : ArrowsFam H (shiftFam a b d S 0)) (hx : x ∈ S) (hx' : x ≤ d) (hy : y ≤ e)
    (ca : ∀ j, 1 ≤ j → countGe n j ≤ countGe a j + y)
    (cb : ∀ j, 1 ≤ j → countGe m j ≤ countGe b j + (e-y))
    {l r : List Nat} (hl : IsValidSeq l) (hr : IsValidSeq r)
    (el : l = n.drop (x+y)) (er : r = m.drop ((d+e)-(x+y))) :
    Arrows H (starForestL l) (starForestL r) := by
  have lc (j) (hj : 1 ≤ j) : countGe l j ≤ countGe (a.drop x) j := by
    rw [el, ns_countGe_drop_antitone hn.2.2, ns_countGe_drop_antitone ha.2.2]
    have := ca j hj; omega
  have rc (j) (hj : 1 ≤ j) : countGe r j ≤ countGe (b.drop (d-x)) j := by
    rw [er, ns_countGe_drop_antitone hm.2.2, ns_countGe_drop_antitone hb.2.2]
    have := cb j hj; omega
  have length_bound {i : Nat} {base slim : List Nat} (v : IsValidSeq slim) (w : IsValidSeq base)
      (hc : countGe slim 1 ≤ countGe (base.drop i) 1) : i < base.length := by
    rw [countGe_one_eq_length v, ns_countGe_drop_antitone w.2.2, countGe_one_eq_length w] at hc
    have := isValidSeq_length_pos v; omega
  have ra := isValidSeq_drop ha x (length_bound hl ha (lc 1 le_rfl))
  have rb := isValidSeq_drop hb (d-x) (length_bound hr hb (rc 1 le_rfl))
  have mem : (a.drop x,b.drop (d-x)) ∈ shiftFam a b d S 0 := mem_shiftFam_iff.mpr
    ⟨⟨ra.1,rb.1⟩, x,hx,0,le_rfl,(dropSeqIter_zero ra.2.1).symm,(dropSeqIter_zero rb.2.1).symm⟩
  exact arrows_of_smaller_counts ra rb hl hr lc rc (arr _ mem)


/-- The largest subforest of the source whose tail counts fit the exact
monochromatic remainder after dropping another `p` stars. -/
def cappedRemQ (n : List ℕ) (w b p : ℕ) : List ℕ :=
  seqOfCounts (n.headD 0) (fun u => min (countGe n u) (exactRemQKCount n w b 0 u + p))

theorem cappedRemQ_spec {n : List ℕ} (hn : IsValidSeq n) (w b p : ℕ) (hp : 1 ≤ p) :
    IsValidSeq (cappedRemQ n w b p) ∧ ∀ u, 1 ≤ u → countGe (cappedRemQ n w b p) u =
      min (countGe n u) (exactRemQKCount n w b 0 u + p) := by
  let f := fun u => min (countGe n u) (exactRemQKCount n w b 0 u + p)
  have anti (x y : ℕ) (_ : 1≤x) (h : x≤y) : f y ≤ f x :=
    min_le_min (countGe_antitone_val n h) (Nat.add_le_add_right (exactRemQKCount_antitone n w b 0 h) p)
  have zero (x : ℕ) (h : n.headD 0 < x) : f x = 0 := by
    have off : countGe n x = 0 := by
      by_contra! nz
      exact Nat.not_le_of_lt h (le_headD_of_countGe_pos hn (Nat.pos_of_ne_zero nz))
    simp [f,off]
  have active : 1 ≤ f 1 := by
    dsimp only [f]
    rw [countGe_one_eq_length hn]
    exact le_min (isValidSeq_length_pos hn) (by omega)
  exact ⟨isValidSeq_seqOfCounts anti zero active,countGe_seqOfCounts anti zero⟩

/-- Two monochromatic arrowing bounds on the same graph give a single mixed family. -/
theorem arrows_mixed_endpoints {N : ℕ} {H : SimpleGraph (Fin N)}
    {n₀ m₀ : List ℕ} (validN : IsValidSeq n₀) (validM : IsValidSeq m₀)
    {w b d p : ℕ} {I : Finset ℕ} (bounded : ∀ x ∈ I, x ≤ d) (hp : 1 ≤ p)
    (redArrow : ArrowsFam H (shiftFam (exactRemQK n₀ w b 0) m₀ d I 0))
    (blueArrow : ArrowsFam H (shiftFam n₀ (exactRemQK m₀ w b 0) d I 0)) :
    ArrowsFam H (shiftFam (cappedRemQ n₀ w b p) (cappedRemQ m₀ w b p)
      (d+p) (finsetAdd I {0,p}) 0) := by
  let A := cappedRemQ n₀ w b p
  let B := cappedRemQ m₀ w b p
  let S := finsetAdd I {0,p}
  change ArrowsFam H (shiftFam A B (d+p) S 0)
  obtain ⟨ha,ca⟩ := cappedRemQ_spec validN w b p hp
  obtain ⟨hb,cb⟩ := cappedRemQ_spec validM w b p hp
  have red (u) (hu : 1≤u) : countGe A u ≤ countGe n₀ u := (ca u hu).le.trans (min_le_left ..)
  have blue (v) (hv : 1≤v) : countGe B v ≤ countGe m₀ v := (cb v hv).le.trans (min_le_left ..)
  intro pair mem
  obtain ⟨hl,hr⟩ := isValidFam_shiftFam ha hb (d+p) S 0 pair mem
  obtain ⟨_,x,hx,j,hj,el,er⟩ := mem_shiftFam_iff.mp mem
  have zero : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  have pa : IsValidSeq A := ha
  have pb : IsValidSeq B := hb
  rw [dropSeqIter_zero (fun u hu => pa.2.1 _ (List.mem_of_mem_drop hu))] at el
  rw [Nat.sub_zero, dropSeqIter_zero (fun v hv => pb.2.1 _ (List.mem_of_mem_drop hv))] at er
  obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
  have nz := bounded z hz
  change z ≤ d at nz
  rcases (by simpa only [mem_insert,mem_singleton] using hi : i = 0 ∨ i = p) with start | finish
  · subst i
    let m := exactRemQK m₀ w b 0
    have one := (cb 1 le_rfl).le.trans (min_le_right ..)
    rw [countGe_one_eq_length hb] at one
    have len := isValidSeq_length_pos hr
    rw [er,List.length_drop] at len
    change B.length ≤ exactRemQKCount m₀ w b 0 1 + p at one
    have hm : IsValidSeq m := isValidSeq_exactRemQK _ _ _ _ (by omega)
    have src : ArrowsFam H (shiftFam n₀ m d I 0) := blueArrow
    apply arrows_from_residual_shift ha hb validN hm src hz nz (Nat.zero_le p) _ _ hl hr el er
    · simpa only [Nat.add_zero] using red
    · intro v hv
      simp only [Nat.sub_zero,m,countGe_exactRemQK _ _ _ _ hv]
      exact (cb v hv).le.trans (min_le_right ..)
  · subst i
    let n := exactRemQK n₀ w b 0
    have one := (ca 1 le_rfl).le.trans (min_le_right ..)
    rw [countGe_one_eq_length ha] at one
    have len := isValidSeq_length_pos hl
    rw [el,List.length_drop] at len
    change A.length ≤ exactRemQKCount n₀ w b 0 1 + p at one
    have hn : IsValidSeq n := isValidSeq_exactRemQK _ _ _ _ (by omega)
    have src : ArrowsFam H (shiftFam n m₀ d I 0) := redArrow
    apply arrows_from_residual_shift ha hb hn validM src hz nz (le_refl p) _ _ hl hr el er
    · intro u hu
      simp only [n,countGe_exactRemQK _ _ _ _ hu]
      exact (ca u hu).le.trans (min_le_right ..)
    · simpa only [Nat.sub_self,Nat.add_zero] using blue

/-- The two endpoints use the same graph. One allows `p` extra red stars,
the other allows `p` extra blue stars. Both contribute to a single induction target. -/
@[expose] noncomputable def CaseIICtx.F_mixed (c : CaseIICtx) (K : Finset (Fin c.N)) (p : ℕ) :=
  let w := K.card/2
  let b := bdryDef c.G c.D K
  shiftFam (cappedRemQ c.n w b p) (cappedRemQ c.m w b p) (c.d+c.Δ_rest K+p)
    (finsetAdd (c.S_rest K) {0,p}) 0


/-- The capped endpoint family is a smaller valid induction instance on the residual graph. -/
theorem mixed_residual_induction (c : CaseIICtx) (hk : c.k = 0)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) :
    IsValidSeq (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p) ∧
    IsValidSeq (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) ∧
    (∀ z∈finsetAdd (c.S_rest K) {0,p}, z≤c.d+c.Δ_rest K+p) ∧
    ArrowsFam c.H (c.F_mixed K p) ∧ targetLFam (c.F_mixed K p) < c.L_bound := by
  let w := K.card/2
  let b := bdryDef c.G c.D K
  let d := c.d+c.Δ_rest K
  let S := finsetAdd (c.S_rest K) {0,p}
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  let F := shiftFam A B (d+p) S 0
  obtain ⟨ha,ca⟩ := cappedRemQ_spec c.hn w b p hp
  obtain ⟨hb,cb⟩ := cappedRemQ_spec c.hm w b p hp
  have red (u) (hu : 1≤u) : countGe A u ≤ countGe c.n u := (ca u hu).le.trans (min_le_left ..)
  have blue (v) (hv : 1≤v) : countGe B v ≤ countGe c.m v := (cb v hv).le.trans (min_le_left ..)
  have bound (x) (hx : x ∈ S) : x ≤ d+p := by
    obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
    exact Nat.add_le_add (c.hS_rest K z hz) (by simp only [mem_insert,mem_singleton] at hi; omega)
  have arr : ArrowsFam c.H F := by
    apply arrows_mixed_endpoints c.hn c.hm (c.hS_rest K) hp
    · simpa only [CaseIICtx.F_red,hk,w,b,d] using c.arrows_F_red hK
    · simpa only [CaseIICtx.F_blue,hk,w,b,d] using c.arrows_F_blue hK

  have sub (h) (hh : 1≤h) : layerW F h ≤ layerW c.F h := by
    by_cases zero : layerW F h = 0
    · omega
    obtain ⟨x,hx,u,v,hu,hv,sum,na,mb,eq⟩ := layerW_shiftFam_achieved_UV ha hb bound hh
      (show 1 ≤ layerW F h by omega)
    obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_finsetAdd_iff.mp hz
    have rest := achievableSet_le_delta (c.hnd.erase K) hs
    change s ≤ c.Δ_rest K at rest
    have := c.hS y hy
    have hiP : i ≤ p := by simp only [mem_insert,mem_singleton] at hi; omega
    have redLe := red u hu
    have blueLe := blue v hv
    dsimp only [A] at redLe
    dsimp only [B] at blueLe
    dsimp only [d] at mb eq
    have l := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS hy hh hu hv
      (by omega : u+v=h+c.k+1) (by omega) (by omega)
    change _ ≤ layerW c.F h at l
    change layerW F h = _ at eq
    omega
  have lt := c.hFsub_lt F (isValidFam_shiftFam ha hb _ _ _) sub arr
  exact ⟨ha,hb,bound,arr,lt⟩

/-- At each residual offset the two endpoint shifts inherit the red and blue
monochromatic certificates. Applying induction once pays for their common family. -/
theorem mixed_residual_bound (c : CaseIICtx) (hk : c.k = 0)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) :
    residualEdgeBound c (c.F_mixed K p) ≤ c.H.edgeSet.ncard := by
  obtain ⟨ha,hb,bound,arr,lt⟩ := mixed_residual_induction c hk hK hp
  let a := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let b := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  let S := finsetAdd (c.S_rest K) {0,p}
  have eq : shiftFam a b (c.d+c.Δ_rest K+p) S c.k = c.F_mixed K p := by rw [hk];rfl
  rw [← eq] at arr lt ⊢
  exact residualEdgeBound_le_edges ha hb bound arr lt

theorem targetLFam_mixed_le_edges (c : CaseIICtx) (hk : c.k = 0)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) :
    targetLFam (c.F_mixed K p) ≤ c.H.edgeSet.ncard :=
  (le_max_left ..).trans (mixed_residual_bound c hk hK hp)

/-- When the matching number and the collected layer surpluses pay the first
width, the simultaneous matching and hitting-number inequality pays every layer. -/
theorem caseII_close_matching_surplus {c : CaseIICtx} (gain : ℕ → ℕ)
    (high : ∀ h ∈ Icc 2 c.D, ∃ a b, a+b=h-1 ∧ layerW c.F h + gain h ≤ c.Δ + tauAB c.H a b)
    (first : layerW c.F 1 ≤ c.Δ + matchingNum c.H + c.Bonus + ∑ h ∈ Icc 2 c.D, gain h) : c.Goal := by
  let P := Icc 2 c.D
  let a h := if hh : h ∈ P then (high h hh).choose else 0
  let b h := if hh : h ∈ P then (high h hh).choose_spec.choose else 0
  have specs (h : ℕ) (hh : h ∈ P) :
      a h+b h=h-1 ∧ layerW c.F h+gain h ≤ c.Δ + tauAB c.H (a h) (b h) := by
    simpa only [a,b,dif_pos hh] using (high h hh).choose_spec.choose_spec
  have edge := simultaneous_nu_tauAB_peel c.H c.D a b (fun h hh => (specs h hh).1)
  have highSum := sum_le_sum (s := P) (fun h hh => (specs h hh).2)
  simp only [P,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.cast_id] at highSum
  have one : Icc 1 c.D = insert 1 (Icc 2 c.D) := by
    ext h; simp only [mem_insert,mem_Icc]; have := c.hD5; omega
  have d1 : (c.D+1-2)*c.Δ+c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul, show (c.D+1-2).succ=c.D by have := c.hD5; omega]
  have hbon : c.Bonus + c.need = c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  unfold CaseIICtx.Goal
  rw [one,sum_insert (by simp)]
  omega

lemma first_width_matching {c : CaseIICtx} (top : CaseIITopData c)
    {z : ℕ} (hz : z ∈ c.S') (red : z < c.n.length) (blue : c.d+c.Δ-z < c.m.length) :
    layerW c.F 1 + 1 ≤ c.Δ + matchingNum c.H + min (c.n.length-z) (c.m.length-(c.d+c.Δ-z)) := by
  let A := c.n.drop z
  let B := c.m.drop (c.d+c.Δ-z)
  have a : A ≠ [] := List.length_pos_iff.mp (by simp only [A,List.length_drop]; omega)
  have b : B ≠ [] := List.length_pos_iff.mp (by simp only [B,List.length_drop]; omega)
  have mem : (A,B) ∈ c.F' := by
    rw [CaseIICtx.F',mem_shiftFam_iff]
    exact ⟨⟨a,b⟩,z,hz,0,Nat.zero_le _,(dropSeqIter_zero (fun i hi => c.hn.2.1 _ (List.mem_of_mem_drop hi))).symm,
      by rw [top.hk0,Nat.sub_zero,dropSeqIter_zero (fun i hi => c.hm.2.1 _ (List.mem_of_mem_drop hi))]⟩
  have val := c.hF'_val _ mem
  have side {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
      (arr : Arrows c.H (starForestL a) (starForestL b)) : b.length ≤ matchingNum c.H := by
    rcases arr ⊥ bot_le with ⟨⟨copy⟩⟩ | ⟨⟨copy⟩⟩
    · have az := isValidSeq_length_pos ha
      have ap := isValidSeq_pos ha ⟨0,az⟩
      exact False.elim (copy.toHom.map_rel (starForest_adj_center_leaf (s:=a.length) (n:=fun i => a[i])
        ⟨0,az⟩ ⟨0,ap⟩))
    · have sub : c.H \ ⊥ = c.H := by ext p q; simp
      rw [sub] at copy
      exact length_le_matchingNum_of_copy hb copy
  have blueM := side val.1 val.2 (c.hH_arr _ mem)
  have redM := side val.2 val.1 (arrows_symm (c.hH_arr _ mem))
  simp only [A,List.length_drop] at redM
  simp only [B,List.length_drop] at blueM
  have hz' := c.hS' z hz
  by_cases pos : 1 ≤ layerW c.F 1
  · obtain ⟨x,_,U,V,hu,hv,split,_,_,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS le_rfl pos
    have u1 : U = 1 := by rw [top.hk0] at split; omega
    have v1 : V = 1 := by rw [top.hk0] at split; omega
    rw [u1,v1,countGe_one_eq_length c.hn,countGe_one_eq_length c.hm] at eq
    change layerW c.F 1 = _ at eq
    omega
  · omega

/-- At a unit red coordinate, unused component capacity bounds the first-row matching deficit. -/
lemma unit_matching_deficit {c : CaseIICtx} (top : CaseIITopData c) {m : ℕ}
    (w : TrappedWitness c m) (one : w.u=1) :
    layerW c.F 1 + w.x_u ≤ c.Δ + matchingNum c.H + w.w_star + 1 := by
  have first := fitBdry_k0_W1_le w top.hk0
  have limit : w.a'.length ≤ w.w_star := bdry_a'_len_le_wstar top.hk0 w one
  rw [TrappedWitness.x_u,one,countGe_one_eq_length w.ha']
  by_cases le : w.b'.length ≤ matchingNum c.H
  · omega
  have vol := (nu_vertex_isolation w.ha w.hb w.hArr w.hK w.hKs₁ (X := c.X)
    (isValidSeq_length_pos w.ha') (Nat.lt_of_not_ge le)).1
  change excessSum w.a' + 2*w.a'.length + w.b'.length ≤ w.K_star.card + 1 + matchingNum c.H at vol
  rw [w.hK_card] at vol
  omega

end Erdos561
