module

public import Erdos561.Gap3.Core.Gap3BipartiteIso
public import Erdos561.Gap3.Core.Gap3CaseITools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- `layerW F` is antitone in `h`. -/
lemma layerW_antitone_h (F : Finset (List ℕ × List ℕ)) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    layerW F h₂ ≤ layerW F h₁ :=
  Finset.card_le_card (fun k hk => by
    rcases Finset.mem_filter.mp hk with ⟨hkI, hge⟩
    exact Finset.mem_filter.mpr ⟨hkI, le_trans hle hge⟩)

/-- For an antitone list `a`, `countGe a h ≤ W₁ + countGe (a.drop W₁) h`. -/
lemma countGe_le_add_drop {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (W₁ h : ℕ) :
    countGe a h ≤ W₁ + countGe (a.drop W₁) h := by
  have heq := ns_countGe_drop_antitone ha W₁ h; omega

/-- If `∀ i, a[i] ≤ D`, then `excessSum a + a.length ≤ c_a(D) + (D - 1) * W₁ + (excessSum (a.drop W₁) + (a.drop W₁).length)`. -/
lemma pull_top_out_of_drop {a : List ℕ} (ha : IsValidSeq a) {D : ℕ} (hD : 1 ≤ D)
    (hD_ge : ∀ i : Fin a.length, a[i] ≤ D) (W₁ : ℕ) :
    excessSum a + a.length ≤
      countGe a D + (D - 1) * W₁ + (excessSum (a.drop W₁) + (a.drop W₁).length) := by
  have ha' : IsValidSeq (a.drop W₁) ∨ a.drop W₁ = [] := by
    by_cases hlt : W₁ < a.length
    · exact Or.inl (isValidSeq_drop ha W₁ hlt)
    · exact Or.inr (List.drop_eq_nil_of_le (by omega))
  have hsum_a := sum_countGe_eq_excessSum_add_len ha hD_ge
  have hsum_a' : ∑ h ∈ Finset.Icc 1 D, countGe (a.drop W₁) h = excessSum (a.drop W₁) + (a.drop W₁).length := by
    rcases ha' with hv | hnil
    · refine sum_countGe_eq_excessSum_add_len hv (fun i => ?_)
      have hi' : W₁ + i.val < a.length := by have hlt := i.isLt; simp only [List.length_drop] at hlt; omega
      have hget : (a.drop W₁)[i.val]'(i.isLt) = a[W₁ + i.val]'hi' := List.getElem_drop
      change (a.drop W₁)[i.val]'(i.isLt) ≤ D; rw [hget]; exact hD_ge ⟨W₁ + i.val, hi'⟩
    · rw [hnil]; simp [excessSum, countGe]
  rw [← hsum_a, ← hsum_a']
  have hsplit : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by ext x; simp; omega
  have hnot : D ∉ Finset.Icc 1 (D - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
  have hrest : ∑ h ∈ Finset.Icc 1 (D - 1), countGe a h ≤
      (D - 1) * W₁ + ∑ h ∈ Finset.Icc 1 (D - 1), countGe (a.drop W₁) h := by
    calc ∑ h ∈ Finset.Icc 1 (D - 1), countGe a h
        ≤ ∑ h ∈ Finset.Icc 1 (D - 1), (W₁ + countGe (a.drop W₁) h) :=
          Finset.sum_le_sum (fun h _ => countGe_le_add_drop ha.2.2 W₁ h)
      _ = (∑ _h ∈ Finset.Icc 1 (D - 1), W₁) + ∑ h ∈ Finset.Icc 1 (D - 1), countGe (a.drop W₁) h :=
          Finset.sum_add_distrib
      _ = (D - 1) * W₁ + ∑ h ∈ Finset.Icc 1 (D - 1), countGe (a.drop W₁) h := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  omega

/-- Telescoping upper bound for any subset `B ⊆ Icc 2 D` on an antitone sequence `a`. -/
lemma sum_countGe_telescope {a : List ℕ} (ha : IsValidSeq a) {D : ℕ} (hD : 2 ≤ D)
    {B : Finset ℕ} (hB : B ⊆ Finset.Icc 2 D) :
    (∑ h ∈ B, countGe a (h - 1)) + countGe a D ≤
      (∑ h ∈ B, countGe a h) + (if 2 ∈ B then a.length else countGe a 2) := by
  have hanti : ∀ h, countGe a h ≤ countGe a (h - 1) := fun h => ns_countGe_antitone a (Nat.sub_le h 1)
  have hsub_all : B ⊆ Finset.Icc (if 2 ∈ B then 2 else 3) D := fun h hh => by
    rcases Finset.mem_Icc.mp (hB hh) with ⟨h2, hD'⟩
    split_ifs with h2B
    · exact Finset.mem_Icc.mpr ⟨h2, hD'⟩
    · exact Finset.mem_Icc.mpr ⟨by by_contra hlt; have heq : h = 2 := (by omega); exact h2B (heq ▸ hh), hD'⟩
  have hmono_diff : ∑ h ∈ B, (countGe a (h - 1) - countGe a h) ≤
      ∑ h ∈ Finset.Icc (if 2 ∈ B then 2 else 3) D, (countGe a (h - 1) - countGe a h) :=
    Finset.sum_le_sum_of_subset hsub_all
  have htele : ∀ (L R : ℕ), 1 ≤ L → L ≤ R →
      (∑ h ∈ Finset.Icc L R, (countGe a (h - 1) - countGe a h)) + countGe a R = countGe a (L - 1) := by
    intro L R hL hLR
    induction R with
    | zero => omega
    | succ r ih =>
      by_cases hEq : L = r + 1
      · subst hEq; simp; have hstep := hanti (r + 1); simp only [Nat.add_sub_cancel] at hstep; omega
      · have hLr : L ≤ r := by omega
        rw [show Finset.Icc L (r + 1) = insert (r + 1) (Finset.Icc L r) by ext x; simp; omega,
            Finset.sum_insert (by simp)]
        have hih := ih hLr
        have hstep : countGe a (r + 1) ≤ countGe a r := ns_countGe_antitone a (by omega)
        simp only [Nat.add_sub_cancel]; omega
  have hB_add : (∑ h ∈ B, (countGe a (h - 1) - countGe a h)) + ∑ h ∈ B, countGe a h =
      ∑ h ∈ B, countGe a (h - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by have := hanti h; omega)
  split_ifs with h2B
  · rw [if_pos h2B] at hmono_diff
    have ht := htele 2 D (by omega) hD
    have hc1 : countGe a 1 = a.length := ns_countGe_one_eq_length ha
    simp only [Nat.reduceSub] at ht; rw [hc1] at ht; omega
  · rw [if_neg h2B] at hmono_diff
    by_cases hD3 : 3 ≤ D
    · have ht := htele 3 D (by omega) hD3
      simp only [Nat.reduceSub] at ht; omega
    · have hBemp : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro h hh
        have hmem := Finset.mem_Icc.mp (hB hh); have heq : h = 2 := (by omega); exact h2B (heq ▸ hh)
      subst hBemp; simp; exact ns_countGe_antitone a hD

/-- **Unconditional Forest Bound**: For ANY `H = (G - Ks) - X`,
`excessSum a' + a'.length + t' ≤ 2 * (K*.card / 2) + 1 + H.edgeSet.ncard`. -/
lemma uncond_forest_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : Odd K_star.card)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs'_pos : 1 ≤ a.length - ∑ K ∈ Ks₁, K.card / 2)
    (ht'_pos : 1 ≤ b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (ht'_le : b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let t' := b.length - (W₂ + X.card)
    let a' := a.drop W₁
    excessSum a' + a'.length + t' ≤ 2 * (K_star.card / 2) + 1 +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  intro W₁ W₂ t' a'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H le_rfl (t' - 1)
  have hK_eq : K_star.card = 2 * (K_star.card / 2) + 1 := by rcases hK_odd with ⟨w, hw⟩; omega
  rcases hUB_end with hUB_eq | hUB_deg0
  · let H_R := deleteVertsEdges H U_B
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
    · have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
        (fun _ _ h => h.2) ha c).1
      dsimp only [a', W₁, t', W₂, H_R, H] at h1 hUB_e hUB_eq ⊢; omega
    · exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_B ∨ y ∈ U_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hG, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hG, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y := by
            by_contra hn
            exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hG, hn⟩).2
          by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hG, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U_B) (H₂ := ⊥) hb hB_cov c
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
      dsimp only [Ks₂, t', W₂] at hle hUB_eq ht'_pos; omega
  · have hHR0 : (deleteVertsEdges H U_B).edgeSet.ncard = 0 := by
      have hsum := (deleteVertsEdges H U_B).sum_degrees_eq_twice_card_edges
      have hz : ∑ v : Fin N, (deleteVertsEdges H U_B).degree v = 0 :=
        Finset.sum_eq_zero (fun v _ => by have := hUB_deg0 v; omega)
      have heq : (deleteVertsEdges H U_B).edgeFinset.card = (deleteVertsEdges H U_B).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (deleteVertsEdges H U_B).coe_edgeFinset]
      omega
    have hiso := vertex_isolation_bound_with_U ha hb hArr hK hKs₁ (X := X) (U₂ := U_B)
      (by dsimp only [H, W₂, Ks₂, t'] at hHR0 hUB_le ht'_pos ⊢; omega)
      (by dsimp only [H, W₂, Ks₂, t'] at hHR0 hUB_le ht'_pos ht'_le ⊢; omega)
    dsimp only [a', W₁, t', W₂, Ks₂, H] at hiso hHR0 hUB_e hs'_pos ⊢
    have ha'_len : a'.length = a.length - W₁ := List.length_drop
    dsimp only [a', W₁] at ha'_len
    omega

/-- Helper: given `Ks_sub` and `y ∈ achievableSet Ks_sub X` with `y < countGe a u` and
`Δ_sub - y < countGe b v`, proves `countGe a u + countGe b v - 1 ≤ Δ_sub + layerW F_sub h`. -/
lemma layerW_drop_of_achievable_k0 {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hodd_sub : ∀ K ∈ Ks_sub, Odd K.card) {X : Finset (Fin N)}
    {y : ℕ} (hy : y ∈ achievableSet Ks_sub X)
    {h u v : ℕ} (_hh : 1 ≤ h) (huv : h + 1 ≤ u + v)
    (hcu : y < countGe a u)
    (hcv : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < countGe b v) :
    let Δ_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card
    countGe a u + countGe b v - 1 ≤
      Δ_sub + layerW (shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) h := by
  intro Δ_sub
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; refine List.map_congr_left (fun K hK => by rcases hodd_sub K hK with ⟨w, hw⟩; omega)
  have hy_le : y ≤ Δ_sub := by have := achievableSet_le_delta hnd_sub hy; omega
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a hx0_b
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hx0_a
  rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hx0_b
  have hx0_le := hS x0 hx0S
  let a' := n.drop (x0 + y)
  let b' := m.drop (d + Δ_sub - (x0 + y))
  have ha'_eq : a' = a.drop y := by dsimp only [a']; rw [hx0_a, List.drop_drop, add_comm]
  have hb'_eq : b' = b.drop (Δ_sub - y) := by
    dsimp only [b']; rw [hx0_b, List.drop_drop, show (d - x0) + (Δ_sub - y) = d + Δ_sub - (x0 + y) by omega]
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a := (hF_val _ hmem).1
  have hb_v : IsValidSeq b := (hF_val _ hmem).2
  have hca' : countGe a' u = countGe a u - y := by rw [ha'_eq]; exact ns_countGe_drop_antitone ha_v.2.2 y u
  have hcb' : countGe b' v = countGe b v - (Δ_sub - y) := by rw [hb'_eq]; exact ns_countGe_drop_antitone hb_v.2.2 (Δ_sub - y) v
  have hca'_le : countGe a' u ≤ a'.length := List.length_filter_le ..
  have hcb'_le : countGe b' v ≤ b'.length := List.length_filter_le ..
  have ha'_ne : a' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hb'_ne : b' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hp_mem : (a', b') ∈ F_sub := mem_shiftFam_iff.mpr ⟨⟨ha'_ne, hb'_ne⟩, x0 + y,
    mem_finsetAdd_iff.mpr ⟨x0, hx0S, y, hy, rfl⟩, 0, le_rfl,
    by rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))],
    by rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))]⟩
  have hFsub_val := isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
  have hsub : Finset.Icc 2 (countGe a' u + countGe b' v) ⊆
      (Finset.Icc 2 (lenFam F_sub + 1)).filter (fun k => h ≤ ellFam F_sub k) := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    have hlen_le : a'.length + b'.length - 1 ≤ lenFam F_sub :=
      Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp_mem
    refine ⟨⟨hk.1, by omega⟩, ?_⟩
    have hle_ell : ellPair a' b' k ≤ ellFam F_sub k :=
      Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) hp_mem
    let i_val := min (k - 2) (countGe a' u - 1)
    let j_val := k - 2 - i_val
    have hi_a : i_val < a'.length := by omega
    have hj_b : j_val < b'.length := by omega
    have ha_i : u ≤ a'[i_val]'hi_a := (getElem_ge_iff_lt_countGe (hFsub_val _ hp_mem).1.2.2 hi_a u).mpr (by
      dsimp only; omega)
    have hb_j : v ≤ b'[j_val]'hj_b := (getElem_ge_iff_lt_countGe (hFsub_val _ hp_mem).2.2.2 hj_b v).mpr (by
      dsimp only; omega)
    have hmem_k : ((⟨i_val, hi_a⟩ : Fin a'.length), (⟨j_val, hj_b⟩ : Fin b'.length)) ∈
        (Finset.univ : Finset (Fin a'.length × Fin b'.length)).filter (fun q => q.1.val + 1 + (q.2.val + 1) = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    have hsup := Finset.le_sup (f := fun q : Fin a'.length × Fin b'.length => a'[q.1] + b'[q.2] - 1) hmem_k
    change a'[i_val]'hi_a + b'[j_val]'hj_b - 1 ≤ ellPair a' b' k at hsup
    omega
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  change countGe a' u + countGe b' v + 1 - 2 ≤ layerW F_sub h at hle
  omega

/-- Strict drop `targetLFam F_sub < targetLFam F` for `k = 0` whenever `1 ≤ Δ_sub` and `F.Nonempty`. -/
lemma targetLFam_sub_lt_k0 {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hodd_sub : ∀ K ∈ Ks_sub, Odd K.card) {X : Finset (Fin N)}
    (hDelta_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    let Δ_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card
    targetLFam (shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) <
      targetLFam (shiftFam n m d S 0) := by
  intro Δ_sub
  set F := shiftFam n m d S 0
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; refine List.map_congr_left (fun K hK => by rcases hodd_sub K hK with ⟨w, hw⟩; omega)
  have hsub_full : F_sub ⊆ shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0 :=
    shiftFam_mono_S (fun z hz => by
      rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
      have hw_le := achievableSet_le_delta hnd_sub hw
      exact mem_finsetAdd_iff.mpr ⟨x, hx, w, Finset.mem_range.mpr (by omega), rfl⟩)
  have hle_full : targetLFam F_sub ≤
      targetLFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) := by
    have hlen_le : lenFam F_sub ≤ lenFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) :=
      Finset.sup_mono hsub_full
    have hell_le : ∀ k, ellFam F_sub k ≤
        ellFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) k :=
      fun k => Finset.sup_mono hsub_full
    unfold targetLFam
    calc ∑ k ∈ Finset.Icc 2 (lenFam F_sub + 1), ellFam F_sub k
        ≤ ∑ k ∈ Finset.Icc 2 (lenFam F_sub + 1),
            ellFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) k :=
          Finset.sum_le_sum (fun k _ => hell_le k)
      _ ≤ ∑ k ∈ Finset.Icc 2 (lenFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) + 1),
            ellFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) k :=
          Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩)
  have hfull_eq := targetLFam_shiftFam_full_shift hn hm d 0 hS Δ_sub
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hell_pos : 1 ≤ ellFam F 2 := by
    obtain ⟨p, hp⟩ := hFne
    have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hp
    have hm0 : ((⟨0, h1⟩ : Fin p.1.length), (⟨0, h2⟩ : Fin p.2.length)) ∈
        (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter (fun q => q.1.val + 1 + (q.2.val + 1) = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hs := Finset.le_sup (f := fun q : Fin p.1.length × Fin p.2.length => p.1[q.1] + p.2[q.2] - 1) hm0
    have hp1 := isValidSeq_pos (hF_val p hp).1 ⟨0, h1⟩; have hp2 := isValidSeq_pos (hF_val p hp).2 ⟨0, h2⟩
    change p.1[(⟨0, h1⟩ : Fin p.1.length)] + p.2[(⟨0, h2⟩ : Fin p.2.length)] - 1 ≤ ellPair p.1 p.2 2 at hs
    change ellPair p.1 p.2 2 ≤ ellFam F 2 at hle; omega
  have hLF_eq : targetLFam F = ∑ h ∈ Finset.Icc 1 (ellFam F 2), layerW F h :=
    targetLFam_eq_sum_layerW hF_val
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
    have hlen := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at hlen
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have hstrict : ∑ h ∈ Finset.Icc 1 (ellFam F 2), (layerW F h - Δ_sub) < ∑ h ∈ Finset.Icc 1 (ellFam F 2), layerW F h :=
    Finset.sum_lt_sum (fun h _ => Nat.sub_le _ _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hell_pos⟩, by omega⟩
  dsimp only [F] at hLF_eq hstrict ⊢
  change targetLFam (shiftFam n m (d + Δ_sub) (finsetAdd S (Finset.range (Δ_sub + 1))) 0) =
    ∑ h ∈ Finset.Icc 1 (ellFam (shiftFam n m d S 0) 2), (layerW (shiftFam n m d S 0) h - Δ_sub) at hfull_eq
  omega

/-- **`D = 3` `S_drop` Dichotomy (`W_4 ≥ 2`)**:
Either there exists `Ks_sub ⊆ Ks` closing by selective-dropping IH (for `C = ∅`, `B = ∅` or `B = {2}`
with `1 ≤ countGe b' 2`), OR `t' + 2 * (Ks.length - 1 - layerW F 4) ≤ W₁`! -/
lemma d3_sdrop_dichotomy {N : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    {W4 : ℕ} (hW4_ge2 : 2 ≤ W4)
    (hW_econst : 3 * W4 ≤ 2 * (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {s t cb2 : ℕ}
    (hW1_lt_s : ∑ K ∈ Ks₁, K.card / 2 < s)
    (hW2r_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < t)
    (hB2_cb : Bool) (hcb_pos : hB2_cb = true → (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < cb2) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let t' := t - (W₂ + X.card)
    (∃ Ks_sub : List (Finset (Fin N)),
        Ks_sub.Nodup ∧ Ks_sub.Pairwise Disjoint ∧ (∀ K ∈ Ks_sub, K ∈ Ks) ∧
        W4 ≤ (Ks_sub.map (fun K => (3 - bdryDef G 3 K) / 2)).sum ∧
        1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card ∧
        (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card < t ∧
        (hB2_cb = true → ∃ y ∈ achievableSet Ks_sub X, y < s ∧
          ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < cb2)) ∨
      t' + 2 * (Ks.length - 1 - W4) ≤ W₁ := by
  intro Ks₂ W₁ W₂ t'
  have hec_each : ∀ K ∈ Ks, (3 - bdryDef G 3 K) / 2 = 1 := fun K hK => by
    have h1 := (hcomp K hK).hb_le; have h2 := (hcomp K hK).hb_par; omega
  have hK_w_ge2 : ∀ K ∈ Ks, 2 ≤ K.card / 2 := fun K hK => by
    have h1 := (hcomp K hK).hge; rcases (hcomp K hK).hodd with ⟨w, hw⟩; omega
  have hcard_er : (Ks.toFinset.erase K_star).card = Ks.length - 1 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_mem), List.toFinset_card_of_nodup hnd]
  have hlen_ge : W4 + 1 ≤ Ks.length := by
    have h1 := selective_drop_Kstar (by omega) hnd hcomp hW4_ge2 hW_econst hK_mem
    have hsum_er : ((Ks.erase K_star).map (fun K => (3 - bdryDef G 3 K) / 2)).sum = Ks.length - 1 := by
      rw [show (Ks.erase K_star).map (fun K => (3 - bdryDef G 3 K) / 2) = (Ks.erase K_star).map (fun _ => 1) from
            List.map_congr_left (fun K hK => hec_each K (List.mem_of_mem_erase hK))]
      simp [List.length_erase_of_mem hK_mem]
    omega
  have hdisj_sub_of : ∀ S_sub : Finset (Finset (Fin N)), S_sub ⊆ Ks.toFinset →
      S_sub.toList.Nodup ∧ S_sub.toList.Pairwise Disjoint ∧ (∀ K ∈ S_sub.toList, K ∈ Ks) ∧
      (S_sub.toList.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = S_sub.card ∧
      (S_sub.toList.map (fun K => (K.card - 1) / 2)).sum = ∑ K ∈ S_sub, K.card / 2 := fun S_sub hSsub => by
    have hnd_s := Finset.nodup_toList S_sub
    have hmem_s : ∀ K ∈ S_sub.toList, K ∈ Ks := fun K hK => List.mem_toFinset.mp (hSsub (Finset.mem_toList.mp hK))
    have hdisj_s : S_sub.toList.Pairwise Disjoint := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      have hne : S_sub.toList[i] ≠ S_sub.toList[j] := fun hEq => by
        have hfin : (⟨i, hi⟩ : Fin S_sub.toList.length) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd_s hEq
        exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
      rcases List.getElem_of_mem (hmem_s _ (List.getElem_mem hi)) with ⟨p, hp, hpEq⟩
      rcases List.getElem_of_mem (hmem_s _ (List.getElem_mem hj)) with ⟨q, hq, hqEq⟩
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · rw [← hpEq, ← hqEq]; exact List.pairwise_iff_getElem.mp hdisj p q hp hq hlt
      · exact absurd (hpEq.symm.trans hqEq) hne
      · rw [← hpEq, ← hqEq]; exact (List.pairwise_iff_getElem.mp hdisj q p hq hp hgt).symm
    have hec_s : (S_sub.toList.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = S_sub.card := by
      rw [show S_sub.toList.map (fun K => (3 - bdryDef G 3 K) / 2) = S_sub.toList.map (fun _ => 1) from
            List.map_congr_left (fun K hK => hec_each K (hmem_s K hK))]
      simp [Finset.length_toList]
    have hw_s : (S_sub.toList.map (fun K => (K.card - 1) / 2)).sum = ∑ K ∈ S_sub, K.card / 2 := by
      have h1 : (S_sub.toList.map (fun K => (K.card - 1) / 2)).sum = (S_sub.toList.map (fun K => K.card / 2)).sum := by
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_s K hK)); omega)
      rw [h1, ← List.sum_toFinset _ hnd_s]; congr 1; ext K; simp
    exact ⟨hnd_s, hdisj_s, hmem_s, hec_s, hw_s⟩
  by_cases hKs2_ge : W4 ≤ Ks₂.card
  · left
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_sub_of Ks₂ (Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _))
    have hW2r_lt' : W₂ + X.card < t := hW2r_lt_t
    refine ⟨Ks₂.toList, h1, h2, h3, by omega, ?_, by omega, fun hB2 => ?_⟩
    · have hpos : 1 ≤ W₂ := by
        obtain ⟨K0, hK0⟩ := Finset.card_pos.mp (by omega : 0 < Ks₂.card)
        have := hK_w_ge2 K0 (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.sdiff_subset hK0)))
        have := Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2) (fun _ _ => Nat.zero_le _) hK0
        omega
      omega
    · refine ⟨0, mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩, by omega, ?_⟩
      have hcb' : W₂ + X.card < cb2 := hcb_pos hB2
      omega
  · have hpart_c : Ks₂.card + Ks₁.card = Ks.length - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hKs₁_sub
      dsimp only [Ks₂]; omega
    set p := Ks.length - 1 - W4
    have hp_le : p ≤ Ks₁.card := by omega
    obtain ⟨S_drop, hSdrop_sub, hSdrop_card⟩ := Finset.exists_subset_card_eq hp_le
    let S_keep := Ks₁ \ S_drop
    let W_keep := ∑ K ∈ S_keep, K.card / 2
    let W_drop := ∑ K ∈ S_drop, K.card / 2
    have hW1_split : W_keep + W_drop = W₁ := Finset.sum_sdiff hSdrop_sub
    have hWdrop_ge : 2 * p ≤ W_drop := by
      calc 2 * p = ∑ _K ∈ S_drop, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hSdrop_card]
        _ ≤ ∑ K ∈ S_drop, K.card / 2 := Finset.sum_le_sum (fun K hK =>
            hK_w_ge2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub (hSdrop_sub hK)))))
    by_cases hkeep_lt : W_keep < t'
    · left
      let S_sub := Ks₂ ∪ S_keep
      have hdisj2k : Disjoint Ks₂ S_keep :=
        Finset.disjoint_left.mpr (fun K h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
      have hSsub_le : S_sub ⊆ Ks.toFinset := Finset.union_subset
        (Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _))
        (Subset.trans Finset.sdiff_subset (Subset.trans hKs₁_sub (Finset.erase_subset _ _)))
      obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_sub_of S_sub hSsub_le
      have hScard : S_sub.card = W4 := by
        dsimp only [S_sub]
        rw [Finset.card_union_of_disjoint hdisj2k]
        have hks := Finset.card_sdiff_add_card_eq_card hSdrop_sub
        dsimp only [S_keep]; omega
      have hSsum : ∑ K ∈ S_sub, K.card / 2 = W₂ + W_keep := Finset.sum_union hdisj2k
      have hW2r_lt' : W₂ + X.card < t := hW2r_lt_t
      refine ⟨S_sub.toList, h1, h2, h3, by omega, ?_, by omega, fun hB2 => ?_⟩
      · have hpos : 1 ≤ W₂ + W_keep := by
          obtain ⟨K0, hK0⟩ := Finset.card_pos.mp (by omega : 0 < S_sub.card)
          have := hK_w_ge2 K0 (List.mem_toFinset.mp (hSsub_le hK0))
          have := Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2) (fun _ _ => Nat.zero_le _) hK0
          omega
        omega
      · refine ⟨W_keep, mem_achievableSet_iff.mpr ⟨S_keep, fun K hK =>
            List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_union_right _ hK)),
          0, Nat.zero_le _, by simp [W_keep]⟩, by omega, ?_⟩
        have hcb' : W₂ + X.card < cb2 := hcb_pos hB2
        omega
    · right; omega

end Erdos561
