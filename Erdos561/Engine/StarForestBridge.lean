module

public import Erdos561.Step3.Step3Closure

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### Part 1: Master Strong Induction Skeleton -/

/-- Edge count decomposition `e(G) = e(M) + e(G \ M)` for any subgraph `M ≤ G`. -/
private lemma edgeSet_ncard_eq_add_sdiff {N : ℕ} {G M : SimpleGraph (Fin N)} (hMG : M ≤ G) :
    G.edgeSet.ncard = M.edgeSet.ncard + (G \ M).edgeSet.ncard := by
  have hdisj : Disjoint M.edgeSet (G \ M).edgeSet := by
    rw [Set.disjoint_left]
    intro e heM heD
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at heM heD
      exact heD.2 heM
  have hunion : M.edgeSet ∪ (G \ M).edgeSet = G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_union, mem_edgeSet, sdiff_adj]
      exact ⟨fun h => h.elim (fun hM => hMG hM) (fun hD => hD.1),
             fun hG => if hM : M.Adj u v then Or.inl hM else Or.inr ⟨hG, hM⟩⟩
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- **Master Strong Induction Skeleton (`dkFam_edge_lower_bound_of_step3`)**:
Reduces the universal edge lower bound `targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard`
to a single Step 3 hypothesis (`D ≥ 3`, `ellFam F 2 = D + 1`, `Δ(G) ≤ D`, `ν(G) ≤ lenFam F - 1`). -/
theorem dkFam_edge_lower_bound_of_step3
    (hStep3 : ∀ (L_bound : ℕ), IH_dk L_bound →
      ∀ {N D : ℕ}, 3 ≤ D → ∀ {G : SimpleGraph (Fin N)}
        {n m : List ℕ}, IsValidSeq n → IsValidSeq m → ∀ {d k : ℕ},
        ArrowsFam G (dkFam n m d k) →
        ellFam (dkFam n m d k) 2 = D + 1 →
        targetLFam (dkFam n m d k) = L_bound →
        (∀ v : Fin N, G.degree v ≤ D) →
        matchingNum G ≤ lenFam (dkFam n m d k) - 1 →
        targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard) :
    ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ},
      IsValidSeq n → IsValidSeq m →
      ArrowsFam G (dkFam n m d k) →
      targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ (L_bound : ℕ) {N : ℕ} {G : SimpleGraph (Fin N)}
      {n m : List ℕ} {d k : ℕ},
      IsValidSeq n → IsValidSeq m →
      ArrowsFam G (dkFam n m d k) →
      targetLFam (dkFam n m d k) = L_bound →
      targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard from
    fun {N G n m d k} hn hm hG => hmain _ hn hm hG rfl
  intro L_bound
  induction L_bound using Nat.strong_induction_on with
  | h L_bound ih =>
    intro N G n m d k hn hm hG hL
    have hIH : IH_dk L_bound := fun hn' hm' hG' hlt => ih _ hlt hn' hm' hG' rfl
    set F := dkFam n m d k
    have hF : IsValidFam F := isValidFam_dkFam hn hm d k
    -- Base case 0: `ellFam F 2 ≤ 1`.
    by_cases hle1 : ellFam F 2 ≤ 1
    · exact base_ell2_le_one hF hG hle1
    have hge2 : 2 ≤ ellFam F 2 := by omega
    have hne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ellFam F 2 = 0 := by simp [hemp, ellFam]
      omega
    -- Step 1: High-degree vertex deletion (`∃ v, ellFam F 2 ≤ G.degree v`).
    by_cases hdeg : ∃ v : Fin N, ellFam F 2 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      have hArr1 : ArrowsFam (deleteVertexEdges G v) (dkFam n m (d + 1) k) := by
        rw [← step1Fam_dkFam hn hm d k]
        exact arrowsFam_deleteVertexEdges_step1 hF hG v
      have hT1 : ellFam F 2 + targetLFam (dkFam n m (d + 1) k) = targetLFam F := by
        rw [← step1Fam_dkFam hn hm d k]
        exact targetLFam_step1Fam hF hne
      have hlt1 : targetLFam (dkFam n m (d + 1) k) < L_bound := by omega
      have hih1 := hIH hn hm hArr1 hlt1
      have he1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      omega
    push Not at hdeg
    -- Base case 1: `ellFam F 2 = 2` with `Δ(G) ≤ 1`.
    by_cases heq2 : ellFam F 2 = 2
    · exfalso
      exact base_ell2_eq_two_deg_le_one hF hG heq2 (fun v => by have := hdeg v; omega)
    -- Base case 2: `ellFam F 2 = 3` with `Δ(G) ≤ 2`.
    by_cases heq3 : ellFam F 2 = 3
    · exact base_ell2_eq_three_dkFam hn hm d k hG heq3 (fun v => by have := hdeg v; omega)
    -- Now `ellFam F 2 ≥ 4`, so `D := ellFam F 2 - 1 ≥ 3` and `Δ(G) ≤ D`.
    set D := ellFam F 2 - 1
    have hD : 3 ≤ D := by omega
    have hellD : ellFam F 2 = D + 1 := by omega
    -- Step 2: Large matching deletion (`lenFam F ≤ matchingNum G`).
    by_cases hmatch : lenFam F ≤ matchingNum G
    · obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
      have hArr2 : ArrowsFam (G \ M) (dkFam n m d (k + 1)) := by
        rw [← step2Fam_dkFam d k]
        exact arrowsFam_deleteMatching_step2 hF hG hMG hMdeg
      have hT2 := targetLFam_step2Fam hF hne
      rw [step2Fam_dkFam d k] at hT2
      have hih2 := hIH hn hm hArr2 (by omega)
      have he2 := edgeSet_ncard_eq_add_sdiff hMG
      omega
    -- Step 3: `D ≥ 3`, `Δ(G) ≤ D`, and `matchingNum G ≤ lenFam F - 1`.
    exact hStep3 L_bound hIH hD hn hm hG hellD hL
      (fun v => by have := hdeg v; omega) (by dsimp only [F] at hmatch; omega)

/-! ### Part 2: Exact Bridge to `FormalConjectures/ErdosProblems/561.lean` -/

/-- Graph isomorphism `starForest s n ≃g starForestL (List.ofFn n)`. -/
def starForest_iso_starForestL {s : ℕ} (n : Fin s → ℕ) :
    starForest s n ≃g starForestL (List.ofFn n) where
  toFun := fun u =>
    have hi : u.1.val < (List.ofFn n).length := by rw [List.length_ofFn]; exact u.1.isLt
    ⟨⟨u.1.val, hi⟩, ⟨u.2.val, by simpa [List.getElem_ofFn] using u.2.isLt⟩⟩
  invFun := fun u =>
    have hi : u.1.val < s := lt_of_lt_of_eq u.1.isLt List.length_ofFn
    ⟨⟨u.1.val, hi⟩, ⟨u.2.val, by have h := u.2.isLt; simpa [List.getElem_ofFn] using h⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForestL, starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg (fun x : Fin (List.ofFn n).length => x.val) h1), h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg (fun x : Fin s => x.val) h1), h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))

/-- Transfer arrowing from `starForest` to `starForestL (List.ofFn _)`. -/
lemma arrows_starForestL_of_starForest {V : Type*} {G : SimpleGraph V}
    {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hG : Arrows G (starForest s n) (starForest t m)) :
    Arrows G (starForestL (List.ofFn n)) (starForestL (List.ofFn m)) := by
  intro R hR
  rcases hG R hR with h1 | h2
  · left; obtain ⟨c⟩ := h1
    exact ⟨c.comp (starForest_iso_starForestL n).symm.toCopy⟩
  · right; obtain ⟨c⟩ := h2
    exact ⟨c.comp (starForest_iso_starForestL m).symm.toCopy⟩

/-- `List.ofFn n` is a valid star-forest sequence whenever `s ≥ 1`, `n` is antitone, and `n ≥ 1`. -/
lemma isValidSeq_ofFn {s : ℕ} {n : Fin s → ℕ}
    (hs : 1 ≤ s) (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i) :
    IsValidSeq (List.ofFn n) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.length_pos_iff.mp (by rw [List.length_ofFn]; omega)
  · intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact hn1 i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hn (Fin.mk_le_mk.mpr (le_of_lt hij))

/-- Exact equality `targetLFam (dkFam (List.ofFn n) (List.ofFn m) 0 0) = targetL s t n m 0`. -/
lemma targetLFam_dkFam_zero_zero_eq_targetL {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    targetLFam (dkFam (List.ofFn n) (List.ofFn m) 0 0) = targetL s t n m 0 := by
  have hvn := isValidSeq_ofFn hs hn hn1
  have hvm := isValidSeq_ofFn ht hm hm1
  rw [dkFam_zero_zero hvn hvm, targetLFam_singleton hvn hvm]
  unfold targetL
  refine Finset.sum_congr (by rw [List.length_ofFn, List.length_ofFn]) (fun k _ => ?_)
  apply le_antisymm
  · refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
    have hsum : (i.val + 1) + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
    have hi : i.val < s := lt_of_lt_of_eq i.isLt List.length_ofFn
    have hj : j.val < t := lt_of_lt_of_eq j.isLt List.length_ofFn
    have hle := le_ell_of_add (n := n) (m := m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hsum
    change (List.ofFn n)[i] + (List.ofFn m)[j] - 1 ≤ ell s t n m k
    simpa [List.getElem_ofFn] using hle
  · refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
    have hsum : (i.val + 1) + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
    have hi : i.val < (List.ofFn n).length := by rw [List.length_ofFn]; exact i.isLt
    have hj : j.val < (List.ofFn m).length := by rw [List.length_ofFn]; exact j.isLt
    have hle := le_ell_of_add (n := fun r : Fin (List.ofFn n).length => (List.ofFn n)[r])
      (m := fun r : Fin (List.ofFn m).length => (List.ofFn m)[r]) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hsum
    change n i + m j - 1 ≤
      ell (List.ofFn n).length (List.ofFn m).length
        (fun r => (List.ofFn n)[r]) (fun r => (List.ofFn m)[r]) k
    simpa [List.getElem_ofFn] using hle

/-- Existence of a finite host graph on `Fin N` arrowing `(starForest s n, starForest t m)`. -/
private lemma exists_arrows_starForest {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), Arrows H (starForest s n) (starForest t m) := by
  let K := s + t - 1
  let L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  let H0 := starForest K L
  let V0 := Σ idx : Fin K, Fin (L idx + 1)
  let N := Fintype.card V0
  let e : V0 ≃ Fin N := Fintype.equivFin V0
  let H : SimpleGraph (Fin N) := H0.comap e.symm
  refine ⟨N, H, ?_⟩
  intro R hRH
  let R0 : SimpleGraph V0 := R.comap e
  have hR0 : R0 ≤ H0 := fun u v huv => by simpa [H] using hRH huv
  rcases starForest_arrows_host s t hs ht n m hn hm R0 hR0 with h1 | h2
  · left; obtain ⟨c⟩ := h1
    let f : R0.Copy R := ⟨⟨e, fun {u v} h => h⟩, e.injective⟩
    exact ⟨f.comp c⟩
  · right; obtain ⟨c⟩ := h2
    let f : (H0 \ R0).Copy (H \ R) :=
      ⟨⟨e, fun {u v} h => ⟨by simpa [H] using h.1, h.2⟩⟩, e.injective⟩
    exact ⟨f.comp c⟩

/-- **Exact Bridge to `FormalConjectures/ErdosProblems/561.lean` (`Erdos561.erdos_561`)**:
Combines `erdos_561_upper_bound` with any universal `dkFam` lower bound `hLB` to prove
the exact statement of Erdős Problem #561. -/
theorem erdos_561_of_dkFam_lower_bound
    (hLB : ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ},
      IsValidSeq n → IsValidSeq m →
      ArrowsFam G (dkFam n m d k) →
      targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard) :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey
        (fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0)))
        (fromRel (fun (u v : Σ i : Fin t, Fin (m i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))) =
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  intro s t hs ht n m hn hm hn1 hm1
  change sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0
  apply le_antisymm
  · exact erdos_561_upper_bound s t hs ht n m hn hm
  · refine le_sizeRamsey_of_forall_arrows (exists_arrows_starForest hs ht hn hm) ?_
    intro N F hF
    have hvn := isValidSeq_ofFn hs hn hn1
    have hvm := isValidSeq_ofFn ht hm hm1
    have hArrFam : ArrowsFam F (dkFam (List.ofFn n) (List.ofFn m) 0 0) := by
      intro p hp
      rw [dkFam_zero_zero hvn hvm, Finset.mem_singleton] at hp
      rw [hp]
      exact arrows_starForestL_of_starForest hF
    have hbound := hLB hvn hvm hArrFam
    rwa [targetLFam_dkFam_zero_zero_eq_targetL hs ht hn hm hn1 hm1] at hbound

end Erdos561
