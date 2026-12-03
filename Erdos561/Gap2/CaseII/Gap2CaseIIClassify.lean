module

public import Erdos561.Gap2.CaseII.Gap2CaseIIGap
public import Erdos561.Gap2.CaseII.Gap2CaseIIHelpers
public import Erdos561.Gap2.CaseII.Gap2CaseIIPack

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-! ### 1. `CaseIICtx` Bundle & Red/Blue Symmetry Flip -/

structure CaseIICtx where
  N : ℕ
  D : ℕ
  L_bound : ℕ
  α : ℕ
  β : ℕ
  need : ℕ
  hD5 : 5 ≤ D
  hα3 : 3 ≤ α
  hβ2 : 2 ≤ β
  hsum : α + β = D
  G : SimpleGraph (Fin N)
  hdegG : ∀ v : Fin N, G.degree v ≤ D
  n : List ℕ
  m : List ℕ
  hn : IsValidSeq n
  hm : IsValidSeq m
  d : ℕ
  k : ℕ
  S : Finset ℕ
  hS : ∀ x ∈ S, x ≤ d
  hG : ArrowsFam G (shiftFam n m d S k)
  hIH : IH_shift_le k L_bound
  Ks : List (Finset (Fin N))
  hnd : Ks.Nodup
  hdisj : Ks.Pairwise Disjoint
  hne : Ks ≠ []
  hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K
  X : Finset (Fin N)
  hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1
  he_tot : D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
    (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard
  hF'_lt : targetLFam (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
    (finsetAdd S (achievableSet Ks X)) k) < L_bound
  hFsub_lt : ∀ F_sub, IsValidFam F_sub →
    (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW (shiftFam n m d S k) h) →
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_sub → targetLFam F_sub < L_bound
  hneed_bdry : need ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  hWD1 : layerW (shiftFam n m d S k) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  h1_untrapped : layerW (shiftFam n m d S k) 1 ≤
    ((Ks.map (fun K => K.card / 2)).sum + X.card) +
    layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks X)) k) 1
  hT_ne : (trappedLayers D ((Ks.map (fun K => K.card / 2)).sum + X.card)
    (shiftFam n m d S k)
    (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks X)) k)).Nonempty

namespace CaseIICtx

def H (ctx : CaseIICtx) : SimpleGraph (Fin ctx.N) :=
  deleteVertsEdges (delIntEdgesList ctx.G ctx.Ks) ctx.X

def Δ (ctx : CaseIICtx) : ℕ :=
  (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card

def E_const (ctx : CaseIICtx) : ℕ :=
  (ctx.Ks.map (fun K => (ctx.D - bdryDef ctx.G ctx.D K) / 2)).sum

def F (ctx : CaseIICtx) : Finset (List ℕ × List ℕ) :=
  shiftFam ctx.n ctx.m ctx.d ctx.S ctx.k

def S' (ctx : CaseIICtx) : Finset ℕ :=
  finsetAdd ctx.S (achievableSet ctx.Ks ctx.X)

def F' (ctx : CaseIICtx) : Finset (List ℕ × List ℕ) :=
  shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) ctx.S' ctx.k

def T (ctx : CaseIICtx) : Finset ℕ :=
  trappedLayers ctx.D ctx.Δ ctx.F ctx.F'

def Bonus (ctx : CaseIICtx) : ℕ := ctx.E_const - ctx.need

def Goal (ctx : CaseIICtx) : Prop :=
  (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard

lemma hKs_pos (ctx : CaseIICtx) : 1 ≤ ctx.Ks.length := by
  cases h : ctx.Ks with
  | nil => exact absurd h ctx.hne
  | cons _ _ => simp

lemma hneed (ctx : CaseIICtx) : ctx.need + ctx.Ks.length ≤ ctx.E_const := by
  have h1 := ctx.hneed_bdry
  have h2 := (smallBdryComp_Ks_sum_bounds ctx.hD5 ctx.hα3 ctx.Ks ctx.hcomp).1
  dsimp only [E_const]; omega

lemma hBonus_ge (ctx : CaseIICtx) : ctx.Ks.length ≤ ctx.Bonus := by
  have := ctx.hneed; dsimp only [Bonus, E_const] at this ⊢; omega

lemma hBonus_D6 (ctx : CaseIICtx) (hD6 : ctx.D = 6) : 2 * ctx.Ks.length ≤ ctx.Bonus := by
  have h1 := ctx.hneed_bdry
  have hzero : ∀ K ∈ ctx.Ks, bdryDef ctx.G ctx.D K = 0 := fun K hK => by
    have hb := (smallBdryComp_bounds ctx.hD5 ctx.hα3 (ctx.hcomp K hK)).1
    have hp := (ctx.hcomp K hK).hb_par; omega
  have hsum_const : ∀ (c : ℕ) (l : List (Finset (Fin ctx.N))), (l.map (fun _ => c)).sum = l.length * c := by
    intro c l; induction l with
    | nil => simp
    | cons _ xs ih => simp [ih]; ring
  have hsum_max : (ctx.Ks.map (fun K => max 1 (bdryDef ctx.G ctx.D K))).sum = ctx.Ks.length := by
    have : ctx.Ks.map (fun K => max 1 (bdryDef ctx.G ctx.D K)) = ctx.Ks.map (fun _ => 1) :=
      List.map_congr_left (fun K hK => by rw [hzero K hK]; simp)
    rw [this, hsum_const, mul_one]
  have hsum_ec : ctx.E_const = 3 * ctx.Ks.length := by
    dsimp only [E_const]
    have : ctx.Ks.map (fun K => (ctx.D - bdryDef ctx.G ctx.D K) / 2) = ctx.Ks.map (fun _ => 3) :=
      List.map_congr_left (fun K hK => by rw [hzero K hK, hD6])
    rw [this, hsum_const]; ring
  dsimp only [Bonus] at *; omega

/-- The degree used in the extraction turns total boundary defect into a lower bound on the bonus. -/
lemma defect_mul_le_twice_bonus (c : CaseIICtx) {k : ℕ} (ha : k+3 ≤ c.α) :
    k * (c.Ks.map (bdryDef c.G c.D)).sum ≤ 2*c.Bonus := by
  classical
  have per (K) (hk : K ∈ c.Ks.toFinset) :
      k * bdryDef c.G c.D K + 2*max 1 (bdryDef c.G c.D K) ≤ 2*((c.D-bdryDef c.G c.D K)/2) := by
    have cert := c.hcomp K (List.mem_toFinset.mp hk)
    have lt := (Nat.mul_le_mul_right _ ha).trans_lt cert.hab_lt
    rw [Nat.add_mul] at lt
    have parity := cert.hb_par
    have hd := c.hD5
    by_cases zero : bdryDef c.G c.D K = 0
    · rw [zero, Nat.mul_zero]
      omega
    · omega
  have total := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  simp only [List.sum_toFinset _ c.hnd] at total
  change k * (c.Ks.map (bdryDef c.G c.D)).sum +
    2*(c.Ks.map (fun K => max 1 (bdryDef c.G c.D K))).sum ≤ 2*c.E_const at total
  have hneed := c.hneed_bdry
  unfold CaseIICtx.Bonus
  omega

lemma hBonus_pos (ctx : CaseIICtx) : 1 ≤ ctx.Bonus :=
  le_trans ctx.hKs_pos ctx.hBonus_ge

lemma hS' (ctx : CaseIICtx) : ∀ x ∈ ctx.S', x ≤ ctx.d + ctx.Δ := by
  intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
  have := ctx.hS x hx; have := achievableSet_le_delta ctx.hnd hw; dsimp only [Δ]; omega

lemma hH_arr (ctx : CaseIICtx) : ArrowsFam ctx.H ctx.F' :=
  arrowsFam_shiftFam_of_oddDegD_extract ctx.hn ctx.hm ctx.hS ctx.hG ctx.Ks ctx.hnd ctx.hdisj ctx.X

lemma hF_val (ctx : CaseIICtx) : IsValidFam ctx.F :=
  isValidFam_shiftFam ctx.hn ctx.hm ctx.d ctx.S ctx.k

lemma hF'_val (ctx : CaseIICtx) : IsValidFam ctx.F' :=
  isValidFam_shiftFam ctx.hn ctx.hm (ctx.d + ctx.Δ) ctx.S' ctx.k

lemma hodd (ctx : CaseIICtx) : ∀ K ∈ ctx.Ks, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
  have := oddDegDComp_card_eq (ctx.hcomp K hK).toOddDegDComp; omega

lemma hK_bounds (ctx : CaseIICtx) {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    3 * bdryDef ctx.G ctx.D K < ctx.D ∧
    (ctx.D - bdryDef ctx.G ctx.D K) % 2 = 0 ∧
    3 ≤ K.card / 2 ∧
    ctx.D ≤ 2 * (K.card / 2) := by
  have hc := ctx.hcomp K hK
  have hb := smallBdryComp_bounds ctx.hD5 ctx.hα3 hc
  have hcard := oddDegDComp_card_eq hc.toOddDegDComp
  have hge := hc.hge
  refine ⟨hb.1, hc.hb_par, by omega, ?_⟩
  by_cases hodd : Odd ctx.D
  · have := hc.hge_odd hodd; omega
  · omega

lemma degH_zero_tauAB (ctx : CaseIICtx) {a b : ℕ} (hsum : a + b = ctx.D - 1)
    (hzero : a = 0 ∨ b = 0 ∨ (Even a ∧ Even b)) : tauAB ctx.H a b = 0 :=
  tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (fun v => by
    have h1 : ctx.H.degree v ≤ ctx.D - 1 := by convert ctx.hdegH v; rfl
    omega) hzero)

lemma caseII_achievableSet_symm {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (X : Finset (Fin N)) {y : ℕ} (hy : y ∈ achievableSet Ks X) :
    ((Ks.map (fun K => K.card / 2)).sum + X.card) - y ∈ achievableSet Ks X := by
  rcases mem_achievableSet_iff.mp hy with ⟨Ks₁, hKs₁, r', hr', rfl⟩
  refine mem_achievableSet_iff.mpr ⟨Ks.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r', Nat.sub_le .., ?_⟩
  have hsum : (∑ K ∈ Ks.toFinset \ Ks₁, K.card / 2) + ∑ K ∈ Ks₁, K.card / 2 =
      ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKs₁
  rw [List.sum_toFinset _ hnd] at hsum
  omega

/-- Red/Blue symmetry flip of `CaseIICtx`: swaps `n ↔ m` and reflects `S`, keeping
`G, H, Ks, X, D, Δ, E_const, need`, and every `layerW` / `trappedLayers` identical! -/
noncomputable def swap (ctx : CaseIICtx) : CaseIICtx :=
  let S_sw := ctx.S.image (fun y => ctx.d - y)
  have hS_sw : ∀ x ∈ S_sw, x ≤ ctx.d := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
  have hF_sw : shiftFam ctx.m ctx.n ctx.d S_sw ctx.k = ctx.F.image Prod.swap :=
    shiftFam_swap ctx.hS
  have hS'_eq : finsetAdd S_sw (achievableSet ctx.Ks ctx.X) =
      ctx.S'.image (fun z => ctx.d + ctx.Δ - z) := by
    ext z; simp only [mem_finsetAdd_iff, Finset.mem_image, S_sw, S']
    constructor
    · rintro ⟨_, ⟨y, hyS, rfl⟩, w, hwA, rfl⟩
      have hyd := ctx.hS y hyS; have hwΔ := achievableSet_le_delta ctx.hnd hwA
      refine ⟨y + (ctx.Δ - w), ⟨y, hyS, ctx.Δ - w, caseII_achievableSet_symm ctx.hnd ctx.X hwA, rfl⟩, ?_⟩
      dsimp only [Δ] at hwΔ ⊢; omega
    · rintro ⟨_, ⟨y, hyS, w, hwA, rfl⟩, rfl⟩
      have hyd := ctx.hS y hyS; have hwΔ := achievableSet_le_delta ctx.hnd hwA
      refine ⟨ctx.d - y, ⟨y, hyS, rfl⟩, ctx.Δ - w, caseII_achievableSet_symm ctx.hnd ctx.X hwA, ?_⟩
      dsimp only [Δ] at hwΔ ⊢; omega
  have hF'_sw : shiftFam ctx.m ctx.n (ctx.d + ctx.Δ)
      (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k = ctx.F'.image Prod.swap := by
    rw [hS'_eq]; exact shiftFam_swap ctx.hS'
  have hW_sw : ∀ h, layerW (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k) h = layerW ctx.F h := fun h => by
    rw [hF_sw, layerW_image_swap]
  have hW'_sw : ∀ h, layerW (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ)
      (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k) h = layerW ctx.F' h := fun h => by
    rw [hF'_sw, layerW_image_swap]
  have hT_sw : trappedLayers ctx.D ctx.Δ
      (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k)
      (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k) =
      ctx.T := by
    ext h; simp only [T, mem_trappedLayers_iff, hW_sw, hW'_sw]
  { N := ctx.N, D := ctx.D, L_bound := ctx.L_bound, α := ctx.α, β := ctx.β, need := ctx.need
    hD5 := ctx.hD5, hα3 := ctx.hα3, hβ2 := ctx.hβ2, hsum := ctx.hsum
    G := ctx.G, hdegG := ctx.hdegG
    n := ctx.m, m := ctx.n, hn := ctx.hm, hm := ctx.hn
    d := ctx.d, k := ctx.k, S := S_sw, hS := hS_sw
    hG := by rw [hF_sw]; exact arrowsFam_image_swap ctx.hG
    hIH := ctx.hIH
    Ks := ctx.Ks, hnd := ctx.hnd, hdisj := ctx.hdisj, hne := ctx.hne
    hcomp := ctx.hcomp, X := ctx.X
    hdegH := ctx.hdegH, he_tot := ctx.he_tot
    hF'_lt := by change targetLFam (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) _ ctx.k) < ctx.L_bound
                 rw [hF'_sw, targetLFam_image_swap]; exact ctx.hF'_lt
    hFsub_lt := fun F_sub hFs hle hArr => ctx.hFsub_lt F_sub hFs
      (fun h hh => by change layerW F_sub h ≤ layerW ctx.F h; rw [← hW_sw h]; exact hle h hh) hArr
    hneed_bdry := ctx.hneed_bdry
    hWD1 := by rw [hW_sw]; exact ctx.hWD1
    h1_untrapped := by
      change layerW (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k) 1 ≤
        ctx.Δ + layerW (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k) 1
      rw [hW_sw, hW'_sw]; exact ctx.h1_untrapped
    hT_ne := by
      change (trappedLayers ctx.D ctx.Δ (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k)
        (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k)).Nonempty
      rw [hT_sw]; exact ctx.hT_ne }

lemma swap_goal_iff (ctx : CaseIICtx) : ctx.swap.Goal ↔ ctx.Goal := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  unfold Goal; rw [hF_sw]
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F.image Prod.swap) h) + ctx.need ≤ ctx.G.edgeSet.ncard ↔
    (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  have hsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F.image Prod.swap) h =
      ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h :=
    Finset.sum_congr rfl (fun h _ => layerW_image_swap ctx.F h)
  rw [hsum]

/-! ### 2. Closure Wrappers on `CaseIICtx` -/

lemma close_by_LFp_ctx (ctx : CaseIICtx)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F' h) : ctx.Goal :=
  close_by_LFp ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt ctx.he_tot hgoal

lemma close_by_dpZ_ctx (ctx : CaseIICtx) {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) +
        ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) : ctx.Goal :=
  close_by_dpZ hM1 hMD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt ctx.he_tot αf βf hspec hgoal

lemma close_by_dpAB_ctx (ctx : CaseIICtx) {M : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) +
        ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) : ctx.Goal :=
  close_by_dpAB hM1 hMD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt ctx.he_tot αf βf hsum hgoal

end CaseIICtx

/-! ### 3. `starPackCap` Bound & `u43_m_obstruction_right` -/

lemma starPackCap_le_half {a : List ℕ} (ha : IsValidSeq a) (w : ℕ) :
    starPackCap a (2 * w + 1) ≤ w := by
  have ⟨hle, hsum⟩ := starPackCap_mem_spec a (2 * w + 1)
  have hlen_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hp
      have hx := hp x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.sum_cons]; omega
  have hge := hlen_le_sum (a.drop (a.length - starPackCap a (2 * w + 1)))
    (fun x hx => ha.2.1 x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at hge
  omega

/-- `U-4.3` with `a' = a.drop W₁` and `b' = b.drop (W₂ + X.card)` when `b'` does not fit in `K*`. -/
theorem u43_m_obstruction_right {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (ha'_h : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h)
    (hnot : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hb'_pos : 1 ≤ b'.length := by
    by_contra h0; push Not at h0
    have hnil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [b', W₂, Ks₂] at hnil
    rw [hnil] at hnot; simp [excessSum] at hnot
  have hXb : X.card < b.length := by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL a) (starForestL b₁) :=
    arrows_deleteVertsEdges_right ha hb hArr X hXb
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hres := u43_m_obstruction ha hb₁_val hArr1 hK hKs₁ (X := ∅) hh
    (by simpa [Finset.card_empty] using ha'_h)
    (by simp only [Finset.card_empty, add_zero]; change K_star.card < excessSum (b₁.drop (∑ K ∈ Ks₂, K.card / 2)) + 2 * (b₁.drop (∑ K ∈ Ks₂, K.card / 2)).length; rw [hb₁_drop]; exact hnot)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    ext u v; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  dsimp only at hres
  simp only [Finset.card_empty, add_zero] at hres
  change countGe a' h + (b₁.drop (∑ K ∈ Ks₂, K.card / 2)).length ≤
      starPackCap (b₁.drop (∑ K ∈ Ks₂, K.card / 2)) K_star.card + 1 +
        tauAB (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) (h - 1) 0 at hres
  rw [hb₁_drop, hH_eq] at hres
  exact hres

/-! ### 4. Trapped-Layer Witness & 4-Way Classification -/

structure TrappedWitness (ctx : CaseIICtx) (h : ℕ) where
  hhT : h ∈ ctx.T
  a : List ℕ
  b : List ℕ
  hmem : (a, b) ∈ ctx.F
  u : ℕ
  v : ℕ
  hu1 : 1 ≤ u
  hv1 : 1 ≤ v
  huv : u + v = h + 1
  K_star : Finset (Fin ctx.N)
  hK : K_star ∈ ctx.Ks
  Ks₁ : Finset (Finset (Fin ctx.N))
  hKs₁ : Ks₁ ⊆ ctx.Ks.toFinset.erase K_star
  hsumΔ : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 +
      (∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card = ctx.Δ
  hxu_lo : ctx.X.card + 2 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
  hxu_hi : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u ≤ K_star.card / 2
  hyv_lo : 2 ≤ countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v
  hyv_hi : countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v ≤
      K_star.card / 2 - ctx.X.card
  hWh : layerW ctx.F h = ((∑ K ∈ Ks₁, K.card / 2) +
      (∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card) +
      (countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u +
       countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v - 1)
  hW'_lt : layerW ctx.F' h + K_star.card / 2 <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u +
      countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v - 1
  hW'_w : layerW ctx.F' h + 2 ≤ K_star.card / 2
  hWh_hi : layerW ctx.F h ≤ ctx.Δ + K_star.card / 2 - 1

namespace TrappedWitness

def w_star {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := w.K_star.card / 2
def b_star {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := bdryDef ctx.G ctx.D w.K_star
def W₁ {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := ∑ K ∈ w.Ks₁, K.card / 2
def W₂ {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ :=
  ∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2
def a' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : List ℕ := w.a.drop w.W₁
def b' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : List ℕ := w.b.drop (w.W₂ + ctx.X.card)
def x_u {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := countGe w.a' w.u
def y_v {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := countGe w.b' w.v

lemma ha {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.a :=
  (ctx.hF_val (w.a, w.b) w.hmem).1

lemma hb {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.b :=
  (ctx.hF_val (w.a, w.b) w.hmem).2

lemma hArr {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    Arrows ctx.G (starForestL w.a) (starForestL w.b) := ctx.hG (w.a, w.b) w.hmem

lemma ha' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.a' := by
  have h1 : countGe w.a' w.u ≤ w.a'.length := by
    rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin w.a'.length => w.u ≤ w.a'[i]))
  have h2 : 2 ≤ countGe w.a' w.u := by have := w.hxu_lo; dsimp only [a', W₁]; omega
  exact isValidSeq_drop w.ha w.W₁ (by dsimp only [a'] at h1 h2; rw [List.length_drop] at h1; omega)

lemma hb' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.b' := by
  have h1 : countGe w.b' w.v ≤ w.b'.length := by
    rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin w.b'.length => w.v ≤ w.b'[i]))
  have h2 : 2 ≤ countGe w.b' w.v := w.hyv_lo
  exact isValidSeq_drop w.hb (w.W₂ + ctx.X.card) (by dsimp only [b'] at h1 h2; rw [List.length_drop] at h1; omega)

lemma hK_card {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    w.K_star.card = 2 * w.w_star + 1 := ctx.hodd w.K_star w.hK

lemma hbstar_deg {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v ≤ w.b_star :=
  sum_degree_delIntEdgesList_le_bdryDef w.hK (ctx.hcomp w.K_star w.hK)

lemma hh_bounds {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : 2 ≤ h ∧ h ≤ ctx.D :=
  Finset.mem_Icc.mp (mem_trappedLayers_iff.mp w.hhT).1

lemma hWh_sub_Δ {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    layerW ctx.F h - ctx.Δ = w.x_u + w.y_v - 1 - w.w_star ∧
    1 ≤ layerW ctx.F h - (ctx.Δ + layerW ctx.F' h) := by
  have h1 := w.hWh; have h2 := w.hsumΔ; have h3 := w.hW'_lt
  dsimp only [x_u, y_v, w_star, a', b', W₁, W₂]; omega

end TrappedWitness

noncomputable def CaseIICtx.witness_of_mem_T (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T) :
    TrappedWitness ctx h := by
  have hgp := gap_partition_of_trappedLayer ctx.hn ctx.hm ctx.hS ctx.Ks ctx.hnd ctx.hodd ctx.X hhT
  let a := Classical.choose hgp
  have h1 := Classical.choose_spec hgp
  let b := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let u := Classical.choose h2.2
  have h3 := Classical.choose_spec h2.2
  let v := Classical.choose h3
  have h4 := Classical.choose_spec h3
  let K_star := Classical.choose h4.2.2.2
  have h5 := Classical.choose_spec h4.2.2.2
  let Ks₁ := Classical.choose h5.2
  have h6 := Classical.choose_spec h5.2
  exact {
    hhT := hhT, a := a, b := b, hmem := h2.1, u := u, v := v
    hu1 := h4.1, hv1 := h4.2.1, huv := h4.2.2.1
    K_star := K_star, hK := h5.1, Ks₁ := Ks₁, hKs₁ := h6.1
    hsumΔ := h6.2.1, hxu_lo := h6.2.2.1, hxu_hi := h6.2.2.2.1
    hyv_lo := h6.2.2.2.2.1, hyv_hi := h6.2.2.2.2.2.1
    hWh := h6.2.2.2.2.2.2.1, hW'_lt := h6.2.2.2.2.2.2.2.1
    hW'_w := h6.2.2.2.2.2.2.2.2.1, hWh_hi := h6.2.2.2.2.2.2.2.2.2
  }

/-- Exhaustive 4-way classification of any trapped layer `h ∈ ctx.T`. -/
inductive TrappedKind (ctx : CaseIICtx) (h : ℕ) where
  | fitBdryBlue (w : TrappedWitness ctx h) (hu1 : w.u = 1)
      (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
  | fitBdryRed (w : TrappedWitness ctx h) (hv1 : w.v = 1)
      (hfit : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
  | zeroOffset (α_h β_h : ℕ) (hsum : α_h + β_h = h - 1)
      (hzero : α_h = 0 ∨ β_h = 0 ∨ (Even α_h ∧ Even β_h))
      (hle : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α_h β_h) (h_lt_D : h < ctx.D)
  | packTrig (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
      (htau : (layerW ctx.F h - ctx.Δ) + (w.w_star - starPackCapGe w.a' w.u (w.K_star.card + w.b_star)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1) ∨
        (layerW ctx.F h - ctx.Δ) + (w.w_star - starPackCapGe w.b' w.v (w.K_star.card + w.b_star)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1))
  | noTrig (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
      (hx_le : w.x_u ≤ starPackCapGe w.a' w.u (w.K_star.card + w.b_star))
      (hy_le : w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card + w.b_star))

noncomputable def classify_trapped (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T) : TrappedKind ctx h := by
  let w := ctx.witness_of_mem_T hhT
  have ⟨hh2, hhD⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  by_cases hu1 : w.u = 1
  · by_cases hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card
    · exact TrappedKind.fitBdryBlue w hu1 hfit
    · push Not at hfit
      have hv_eq : w.v = h := by have := w.huv; omega
      have hx_len : w.x_u = w.a'.length := by
        dsimp only [TrappedWitness.x_u]; rw [hu1]
        rw [countGe_eq_card_fin]
        have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
          Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
        rw [hall, Finset.card_univ, Fintype.card_fin]
      have hy_eq : countGe w.b' h = w.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
      have hy_pos : 1 ≤ countGe w.b' h := by rw [hy_eq]; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
      have hu43 := caseII_u43_m_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hy_pos hfit
      have hcap : starPackCap w.a' w.K_star.card ≤ w.w_star := by
        rw [hKcard]; exact starPackCap_le_half w.ha' w.w_star
      have hle : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H 0 (h - 1) := by
        change w.a'.length + countGe w.b' h ≤ starPackCap w.a' w.K_star.card + 1 + tauAB ctx.H 0 (h - 1) at hu43
        omega
      have hltD : h < ctx.D := by
        by_contra hge; push Not at hge
        have heq : h = ctx.D := le_antisymm hhD hge
        have h0 := ctx.degH_zero_tauAB (a := 0) (b := h - 1) (by omega) (Or.inl rfl)
        omega
      exact TrappedKind.zeroOffset 0 (h - 1) (by omega) (Or.inl rfl) hle hltD
  · by_cases hv1 : w.v = 1
    · by_cases hfit : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card
      · exact TrappedKind.fitBdryRed w hv1 hfit
      · push Not at hfit
        have hu_eq : w.u = h := by have := w.huv; omega
        have hy_len : w.y_v = w.b'.length := by
          dsimp only [TrappedWitness.y_v]; rw [hv1, countGe_eq_card_fin]
          have hall : Finset.univ.filter (fun i : Fin w.b'.length => 1 ≤ w.b'[i]) = Finset.univ :=
            Finset.filter_eq_self.mpr (fun i _ => w.hb'.2.1 _ (List.getElem_mem _))
          rw [hall, Finset.card_univ, Fintype.card_fin]
        have hx_eq : countGe w.a' h = w.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu_eq]
        have hx_pos : 1 ≤ countGe w.a' h := by rw [hx_eq]; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
        have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx_pos hfit
        have hcap : starPackCap w.b' w.K_star.card ≤ w.w_star := by
          rw [hKcard]; exact starPackCap_le_half w.hb' w.w_star
        have hle : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (h - 1) 0 := by
          change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
          omega
        have hltD : h < ctx.D := by
          by_contra hge; push Not at hge
          have heq : h = ctx.D := le_antisymm hhD hge
          have h0 := ctx.degH_zero_tauAB (a := h - 1) (b := 0) (by omega) (Or.inr (Or.inl rfl))
          omega
        exact TrappedKind.zeroOffset (h - 1) 0 (by omega) (Or.inr (Or.inl rfl)) hle hltD
    · have hu2 : 2 ≤ w.u := by have := w.hu1; omega
      have hv2 : 2 ≤ w.v := by have := w.hv1; omega
      by_cases hxa : starPackCapGe w.a' w.u (w.K_star.card + w.b_star) < w.x_u
      · have hxa' : starPackCapGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u (w.K_star.card - 0 + w.b_star) <
            countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
          dsimp only [TrappedWitness.a', TrappedWitness.x_u, TrappedWitness.W₁] at hxa
          simpa only [Nat.sub_zero] using hxa
        have hobs := lemma43_split_pack_obstruction w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) w.hbstar_deg
          hu2 w.hv1 (Nat.zero_le _) hxa' (by have := w.hyv_lo; omega)
        simp only [Nat.sub_zero, add_zero] at hobs
        change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card + w.b_star) + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
        have hcap_le_w : starPackCapGe w.a' w.u (w.K_star.card + w.b_star) ≤ w.w_star := by
          have hKb := ctx.hK_bounds w.hK
          have h1 : starPackCapGe w.a' w.u (w.K_star.card + w.b_star) ≤ gap2Q w.w_star w.b_star w.u := by
            rw [hKcard]; exact starPackCapGe_le_gap2Q w.u w.w_star w.b_star
          have h2 : gap2Q w.w_star w.b_star w.u + 1 ≤ w.w_star :=
            gap2Q_lt_w hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hu2
          omega
        exact TrappedKind.packTrig w hu2 hv2 (Or.inl (by omega))
      · by_cases hyb : starPackCapGe w.b' w.v (w.K_star.card + w.b_star) < w.y_v
        · have hyb' : starPackCapGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v (w.K_star.card - 0 + w.b_star) <
              countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
            dsimp only [TrappedWitness.b', TrappedWitness.y_v, TrappedWitness.W₂] at hyb
            simpa only [Nat.sub_zero] using hyb
          have hobs := lemma43_split_pack_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ w.hbstar_deg
            w.hu1 hv2 (Nat.zero_le _) hyb' (by have := w.hxu_lo; omega)
          simp only [Nat.sub_zero, add_zero] at hobs
          change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card + w.b_star) + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
          have hcap_le_w : starPackCapGe w.b' w.v (w.K_star.card + w.b_star) ≤ w.w_star := by
            have hKb := ctx.hK_bounds w.hK
            have h1 : starPackCapGe w.b' w.v (w.K_star.card + w.b_star) ≤ gap2Q w.w_star w.b_star w.v := by
              rw [hKcard]; exact starPackCapGe_le_gap2Q w.v w.w_star w.b_star
            have h2 : gap2Q w.w_star w.b_star w.v + 1 ≤ w.w_star :=
              gap2Q_lt_w hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hv2
            omega
          exact TrappedKind.packTrig w hu2 hv2 (Or.inr (by omega))
        · exact TrappedKind.noTrig w hu2 hv2 (by omega) (by omega)

end

end Erdos561
