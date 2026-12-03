module

public import Erdos561.Gap2.CaseII.Gap2CaseIIMixedResidual
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private theorem noTrig_capped_counts {n : List ℕ} (hn : IsValidSeq n) {W b p : ℕ}
    (pdef : p=(2*W+1+b)/3) (hp : 1≤p) {i : ℕ} (hi : 1 ≤ i) :
    countGe n i ≤ countGe (cappedRemQ n W b p) i + (if i=1 then W-p else 0) := by
  rw [(cappedRemQ_spec hn W b p hp).2 i hi]
  by_cases inside : i ≤ n.headD 0
  · have lo := exactRemQKCount_ge_sub n W b 0 (v:=i) le_rfl inside
    simp only [if_neg (by omega : ¬i≤0),Nat.sub_zero] at lo
    by_cases one : i=1
    · rw [if_pos one]
      have := min_le_left W (gap2Q W b i)
      omega
    · rw [if_neg one]
      have q : gap2Q W b i ≤ p := pdef ▸ Nat.div_le_div_left (by omega) (by decide)
      have := min_le_right W (gap2Q W b i)
      omega
  · have zero : countGe n i = 0 := by
      by_contra! pos
      exact inside (le_headD_of_countGe_pos hn (by omega))
    omega

private theorem noTrig_mixed_row {c : CaseIICtx} (K : Finset (Fin c.N)) {p z d0 U V h : ℕ}
    (hp : 1≤p) (hz : z ∈ c.S_rest K) (dend : d0=0 ∨ d0=p) (hU : 1≤U) (hV : 1≤V)
    (sum : U+V=h+1)
    (red : z+d0 < countGe (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p) U)
    (blue : c.d+c.Δ_rest K+p-(z+d0) < countGe (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) V) :
    countGe (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p) U +
      countGe (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) V -
      (c.d+c.Δ_rest K+p)-1 ≤ layerW (c.F_mixed K p) h := by
  have hz' : z+d0 ∈ finsetAdd (c.S_rest K) {0,p} :=
    mem_finsetAdd_iff.mpr ⟨z,hz,d0,by simpa only [mem_insert,mem_singleton] using dend,rfl⟩
  apply layerW_shiftFam_ge_of_UV (cappedRemQ_spec c.hn _ _ _ hp).1
    (cappedRemQ_spec c.hm _ _ _ hp).1 _ hz' (by omega) hU hV (by omega) red blue
  intro x hx
  obtain ⟨z,hz,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hx
  exact Nat.add_le_add (c.hS_rest _ _ hz) (by simp only [mem_insert,mem_singleton] at hj; omega)

private lemma mixed_untrapped_count_row {c : CaseIICtx} {K : Finset (Fin c.N)} (hk : K∈c.Ks)
    {p z u v h : ℕ} (hp : 1≤p) (hw : p≤K.card/2)
    (pdef : p=(2*(K.card/2)+1+bdryDef c.G c.D K)/3)
    (hz : z∈c.S') (hu : 1≤u) (hv : 1≤v) (sm : u+v=h+1)
    (red : z < countGe c.n u) (blue : c.d+c.Δ-z < countGe c.m v)
    (long : K.card/2-p < c.n.length-z ∧ K.card/2-p < c.m.length-(c.d+c.Δ-z)) :
    countGe c.n u + countGe c.m v - (c.d+c.Δ) - 1 + (K.card/2-p) ≤ layerW (c.F_mixed K p) h +
      (if u=1 then K.card/2-p else 0) + (if v=1 then K.card/2-p else 0) := by
  let A := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let B := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  have ca := noTrig_capped_counts c.hn pdef hp hu
  have cb := noTrig_capped_counts c.hm pdef hp hv
  change countGe c.n u ≤ countGe A u + _ at ca
  change countGe c.m v ≤ countGe B v + _ at cb
  have ar : z < countGe A u := by
    by_cases one : u=1
    · subst u
      rw [countGe_one_eq_length c.hn,if_pos rfl] at ca
      omega
    · simp only [if_neg one,add_zero] at ca
      omega
  have br : c.d+c.Δ-z < countGe B v := by
    by_cases one : v=1
    · subst v
      rw [countGe_one_eq_length c.hm,if_pos rfl] at cb
      omega
    · simp only [if_neg one,add_zero] at cb
      omega
  have dim := c.Δ_eq_Δ_rest_add hk
  have zbd := c.hS' z hz
  rcases (c.mem_S'_iff_S_rest hk z).mp hz with zmem | ⟨j,jmem,rfl⟩
  · have jb := c.hS_rest K _ zmem
    have data := noTrig_mixed_row K hp zmem (d0:=0) (Or.inl rfl) hu hv sm
      (by simpa only [Nat.add_zero] using ar) (by change _ < countGe B v; omega)
    change countGe A u+countGe B v-(c.d+c.Δ_rest K+p)-1 ≤ _ at data
    omega
  · have jb := c.hS_rest K _ jmem
    have data := noTrig_mixed_row K hp jmem (d0:=p) (Or.inr rfl) hu hv sm
      (by change _ < countGe A u; omega) (by change _ < countGe B v; omega)
    change countGe A u+countGe B v-(c.d+c.Δ_rest K+p)-1 ≤ _ at data
    omega

theorem noTrig_mixed_untrapped {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hk : K∈c.Ks) {p : ℕ}
    (pdef : p=(2*(K.card/2)+1+bdryDef c.G c.D K)/3) (hp : 1≤p) (hw : p≤K.card/2)
    (long : ∀ z∈c.S', z<c.n.length → c.d+c.Δ-z<c.m.length →
      K.card/2-p < c.n.length-z ∧ K.card/2-p < c.m.length-(c.d+c.Δ-z))
    {h : ℕ} (hh : 1≤h) (low : layerW c.F h ≤ c.Δ+layerW c.F' h) :
    layerW c.F h + (if ¬IsZOCovered c h ∧ 2≤h then K.card/2-p else 0) ≤
      c.Δ+layerW (c.F_mixed K p) h+(if h=1 then K.card/2-p else 0) := by
  classical
  by_cases positive : 1≤layerW c.F' h
  · obtain ⟨z,hz,u,v,hu,hv,sum,za,zb,count⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' hh positive
    rw [top.hk0,Nat.add_zero] at sum
    change layerW c.F' h = _ at count
    have lr := long z hz (za.trans_le (List.length_filter_le ..)) (zb.trans_le (List.length_filter_le ..))
    have cost := mixed_untrapped_count_row hk hp hw pdef hz hu hv sum za zb lr
    have tau := tauAB_ge_of_UV_F' c top.hk0 hz hu hv za zb
    rw [← count] at tau cost
    have one (eq : u=1 ∨ v=1) : IsZOCovered c h := by
      refine ⟨u-1,v-1,by omega,?_,by omega⟩
      rcases eq with e|e
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    by_cases u1 : u=1 <;> by_cases v1 : v=1
    all_goals simp only [u1,v1,↓reduceIte,add_zero] at cost
    all_goals split_ifs with bad eq <;> first | omega | exact False.elim (bad.1 (one (by omega)))
  · have good : IsZOCovered c h :=
      ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by omega⟩
    simp only [good,not_true_eq_false,false_and,ite_false,add_zero]
    omega

private lemma trapped_mixed_endpoints {W p z d x y R B wt Δ M : ℕ}
    (pw : p≤W) (zle : z≤d) (xp : 1≤x) (yp : 1≤y) (large : p<max x y)
    (econ : wt+W+1=Δ+x+y) (red : z+x≤R) (blue : d-z+y≤B)
    (endpoint : ∀ i, i=0 ∨ i=p → z+i<R → d+p-(z+i)<B → R+B-(d+p)-1≤M) :
    wt+(W-p)≤Δ+M := by
  rcases max_cases x y with ⟨eq,_⟩|⟨eq,_⟩
  · have := endpoint p (Or.inr rfl) (by omega) (by omega)
    omega
  · have := endpoint 0 (Or.inl rfl) (by omega) (by omega)
    omega

private lemma noTrig_mixed_trapped_counts {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) : ∃ z ∈ c.S_rest w.K_star, z+w.x_u=countGe c.n w.u ∧
      c.d+c.Δ_rest w.K_star-z+w.y_v=countGe c.m w.v := by
  obtain ⟨x,hx,j,hj,_,_,_,_,red,blue⟩ := trappedWitness_to_UV w
  have j0 : j=0 := by omega
  have d0 : c.k-j=0 := by omega
  refine ⟨x+w.W₁,fitBdry_shift_mem_S_rest w hx,by simpa only [j0,Nat.add_zero] using red,?_⟩
  rw [d0,Nat.add_zero] at blue
  have dx := c.hS x hx
  have dif : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have dl : c.Δ=c.Δ_rest w.K_star+w.w_star := c.Δ_eq_Δ_rest_add w.hK
  omega

/-- At an interior split the larger count absorbs the endpoint shift, giving
the mixed family a credit equal to the saved component width. -/
private theorem noTrig_mixed_trapped {c : CaseIICtx} {h : ℕ}
    (w : TrappedWitness c h) (hk : c.k=0) (hu : 2≤w.u) (hv : 2≤w.v) :
    let p := gap2Q w.w_star w.b_star 2
    p<max w.x_u w.y_v → layerW c.F h+(w.w_star-p) ≤ c.Δ+layerW (c.F_mixed w.K_star p) h := by
  intro p large
  obtain ⟨z,hz,zx,zy⟩ := noTrig_mixed_trapped_counts w hk
  have geo := c.hK_bounds w.hK
  have w3 : 3≤w.w_star := geo.2.2.1
  have B : 3*w.b_star<2*w.w_star := by
    change 3*bdryDef c.G c.D w.K_star < 2*(w.K_star.card/2)
    omega
  have pW : p≤w.w_star := by
    have h := gap2Q_lt_w w3 B (by decide : 2≤2)
    change gap2Q w.w_star w.b_star 2 ≤ w.w_star
    omega
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have hp : 1≤p := by omega
  have ax : c.X.card+2 ≤ w.x_u := w.hxu_lo
  have byy : 2≤w.y_v := w.hyv_lo
  have wt := w.hWh_sub_Δ
  have eq : layerW c.F h+w.w_star+1 = c.Δ+w.x_u+w.y_v := by omega
  have red := noTrig_capped_counts c.hn peq hp w.hu1
  have blue := noTrig_capped_counts c.hm peq hp w.hv1
  rw [←zx,if_neg (by omega : w.u≠1),add_zero] at red
  rw [←zy,if_neg (by omega : w.v≠1),add_zero] at blue
  apply trapped_mixed_endpoints pW (c.hS_rest _ _ hz) (by omega) (by omega) large eq red blue
  intro i hi l r
  exact noTrig_mixed_row w.K_star hp hz hi w.hu1 w.hv1 w.huv l r

/-- With two credits available for the matching bound, every trapped row
missed by the mixed family is affordable from one credit and the bonus. -/
theorem noTrig_mixed_trapped_pay {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) :
    let p := gap2Q w.w_star w.b_star 2
    let L := w.w_star-p
    c.Δ+matchingNum c.H+c.Bonus+2*L < layerW c.F 1 →
    c.Δ+layerW (c.F_mixed w.K_star p) h < layerW c.F h →
    layerW c.F h ≤ c.Δ+L+c.Bonus := by
  intro p L lost miss
  have defect : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have wt := w.hWh_sub_Δ
  have xw : w.x_u ≤ w.w_star := w.hxu_hi
  have yw : w.y_v ≤ w.w_star-c.X.card := w.hyv_hi
  by_cases u : w.u=1
  · have first := unit_matching_deficit top w u
    dsimp only [L] at lost ⊢
    omega
  by_cases v : w.v=1
  · obtain ⟨z,K,zu,_,zx,_,_,_⟩ := trappedWitness_swap w
    have first := unit_matching_deficit top.swap z (zu.trans v)
    rw [swap_layerW_F,zx] at first
    have equal : z.w_star=w.w_star := congrArg (fun A : Finset (Fin c.N) => A.card/2) K
    change layerW c.F 1 + (w.y_v+c.X.card) ≤ c.Δ + matchingNum c.H + z.w_star + 1 at first
    dsimp only [L] at lost ⊢
    omega
  have small : max w.x_u w.y_v ≤ p := by
    by_contra! big
    have hh := noTrig_mixed_trapped w top.hk0
      (by have := w.hu1; omega) (by have := w.hv1; omega) big
    change layerW c.F h+(w.w_star-p) ≤ c.Δ+layerW (c.F_mixed w.K_star p) h at hh
    omega
  dsimp only [L]
  omega

/-- An expensive interior row contributes the same credit to the mixed
family and the hitting number. -/
theorem noTrig_mixed_trapped_credits {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (hu : 2≤w.u) (hv : 2≤w.v) :
    let p := gap2Q w.w_star w.b_star 2
    let L := w.w_star-p
    c.Δ+L+c.Bonus < layerW c.F h →
      (layerW c.F h+L ≤ c.Δ+layerW (c.F_mixed w.K_star p) h) ∧
      (layerW c.F h+L ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1)) := by
  intro p L costly
  have defB : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have econ := w.hWh_sub_Δ
  have big : p<max w.x_u w.y_v := by dsimp only [L] at costly; omega
  refine ⟨noTrig_mixed_trapped w top.hk0 hu hv big,?_⟩
  have bound (j : ℕ) (hj : 2≤j) :
      (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(j+1) ≤ p := by
    have raw : (2*w.w_star+1+w.b_star)/(j+1) ≤ p :=
      peq ▸ Nat.div_le_div_left (by omega) (by decide)
    apply le_trans _ raw
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap; split <;> omega
  rcases max_cases w.x_u w.y_v with ⟨eq,_⟩|⟨eq,_⟩
  · have ar := bound w.u hu
    have hit := (witness_multi_triggered_red w hu hv (by omega)).1
    dsimp only [L]
    omega
  · have ar := bound w.v hv
    have hit := (witness_multi_triggered_blue w hu hv (by omega)).1
    dsimp only [L]
    omega

end Erdos561
