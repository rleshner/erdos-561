module

public import Erdos561.Engine.VDTutteBergeCore
public import Erdos561.Step3.Step3ClosedForm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Definition & Basic API of `shiftFam` -/

/-- Generalized shift-set family:
`shiftFam n m d S k = {(dropSeqIter (n.drop x) c, dropSeqIter (m.drop (d - x)) (k - c)) | x ∈ S, c ≤ k}`
retaining only nonempty pairs. -/
def shiftFam (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (k : ℕ) : Finset (List ℕ × List ℕ) :=
  ((S ×ˢ Finset.range (k + 1)).image
    (fun xc => (dropSeqIter (n.drop xc.1) xc.2, dropSeqIter (m.drop (d - xc.1)) (k - xc.2)))).filter
    (fun p => p.1 ≠ [] ∧ p.2 ≠ [])

lemma mem_shiftFam_iff {n m : List ℕ} {d : ℕ} {S : Finset ℕ} {k : ℕ} {p : List ℕ × List ℕ} :
    p ∈ shiftFam n m d S k ↔
      (p.1 ≠ [] ∧ p.2 ≠ []) ∧
      ∃ x ∈ S, ∃ c ≤ k,
        p.1 = dropSeqIter (n.drop x) c ∧ p.2 = dropSeqIter (m.drop (d - x)) (k - c) := by
  unfold shiftFam
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨⟨x, c, ⟨hx, hc⟩, hp⟩, hne⟩
    exact ⟨hne, x, hx, c, by omega, (congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨hne, x, hx, c, hc, h1, h2⟩
    exact ⟨⟨x, c, ⟨hx, by omega⟩, Prod.ext h1.symm h2.symm⟩, hne⟩

lemma isValidFam_shiftFam {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (d : ℕ) (S : Finset ℕ) (k : ℕ) : IsValidFam (shiftFam n m d S k) := by
  intro p hp
  rcases mem_shiftFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x, _, c, _, h1, h2⟩
  rw [h1] at hne1 ⊢
  rw [h2] at hne2 ⊢
  exact ⟨⟨hne1, dropSeqIter_pos _ _, dropSeqIter_pairwise hn.2.2.drop c⟩,
         ⟨hne2, dropSeqIter_pos _ _, dropSeqIter_pairwise hm.2.2.drop (k - c)⟩⟩

lemma shiftFam_range_eq_dkFam (n m : List ℕ) (d k : ℕ) :
    shiftFam n m d (Finset.range (d + 1)) k = dkFam n m d k := rfl

lemma shiftFam_mono_S {n m : List ℕ} {d k : ℕ} {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) :
    shiftFam n m d S₁ k ⊆ shiftFam n m d S₂ k := by
  intro p hp
  rcases mem_shiftFam_iff.mp hp with ⟨hne, x, hx, c, hc, h1, h2⟩
  exact mem_shiftFam_iff.mpr ⟨hne, x, hsub hx, c, hc, h1, h2⟩

lemma shiftFam_zero_singleton {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) :
    shiftFam n m 0 {0} 0 = {(n, m)} := by
  have hrange : ({0} : Finset ℕ) = Finset.range 1 := by ext x; simp
  rw [hrange, shiftFam_range_eq_dkFam]
  exact dkFam_zero_zero hn hm

/-! ### 2. Swap Symmetry for Any Family & `shiftFam` -/

lemma shiftFam_swap {n m : List ℕ} {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    shiftFam m n d (S.image (fun x => d - x)) k = (shiftFam n m d S k).image Prod.swap := by
  ext p
  rw [mem_shiftFam_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨hne1, hne2⟩, y, hy, c, hc, h1, h2⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxd := hS x hx
    refine ⟨(p.2, p.1), mem_shiftFam_iff.mpr ⟨⟨hne2, hne1⟩, x, hx, k - c, by omega, ?_, ?_⟩, rfl⟩
    · rw [h2, show d - (d - x) = x by omega]
    · rw [h1, show k - (k - c) = c by omega]
  · rintro ⟨q, hq, rfl⟩
    rcases mem_shiftFam_iff.mp hq with ⟨⟨hne1, hne2⟩, x, hx, c, hc, h1, h2⟩
    have hxd := hS x hx
    refine ⟨⟨hne2, hne1⟩, d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, k - c, by omega, h2, ?_⟩
    rw [show d - (d - x) = x by omega, show k - (k - c) = c by omega]; exact h1

lemma arrowsFam_image_swap {N : ℕ} {G : SimpleGraph (Fin N)} {F : Finset (List ℕ × List ℕ)}
    (hG : ArrowsFam G F) : ArrowsFam G (F.image Prod.swap) := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
  exact arrows_symm (hG q hq)

lemma ellFam_image_swap (F : Finset (List ℕ × List ℕ)) (r : ℕ) :
    ellFam (F.image Prod.swap) r = ellFam F r := by
  unfold ellFam; rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun p _ => ellPair_swap p.1 p.2 r)

lemma lenFam_image_swap (F : Finset (List ℕ × List ℕ)) :
    lenFam (F.image Prod.swap) = lenFam F := by
  unfold lenFam; rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun p _ => by dsimp [Function.comp]; omega)

lemma layerW_image_swap (F : Finset (List ℕ × List ℕ)) (h : ℕ) :
    layerW (F.image Prod.swap) h = layerW F h := by
  unfold layerW; rw [lenFam_image_swap]
  congr 1; ext k; simp only [Finset.mem_filter, ellFam_image_swap]

lemma targetLFam_image_swap (F : Finset (List ℕ × List ℕ)) :
    targetLFam (F.image Prod.swap) = targetLFam F := by
  unfold targetLFam; rw [lenFam_image_swap]
  exact Finset.sum_congr rfl (fun k _ => ellFam_image_swap F k)

/-! ### 3. Step 1, Step 2, Iterated Full Shift, Base Case `D = 2`, & Strong Induction -/

/-- Exact Step 1 closure for `shiftFam`: `S ↦ S ∪ S.image (· + 1)`. -/
theorem step1Fam_shiftFam {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    step1Fam (shiftFam n m d S k) = shiftFam n m (d + 1) (S ∪ S.image (· + 1)) k := by
  ext q
  rw [step1Fam, Finset.mem_union, mem_shiftFam_iff]
  constructor
  · intro hq
    rcases hq with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨_, hne2⟩, x, hx, c, hc, h1, h2⟩
      have hne1' : p.1.tail ≠ [] := List.length_pos_iff.mp (by rw [List.length_tail]; omega)
      refine ⟨⟨hne1', hne2⟩, x + 1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩),
        c, hc, ?_, ?_⟩
      · rw [h1, dropSeqIter_tail_comm hn.2.2.drop, ← List.drop_one, List.drop_drop, Nat.add_comm]
      · rw [show d + 1 - (x + 1) = d - x by omega]; exact h2
    · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨hne1, _⟩, x, hx, c, hc, h1, h2⟩
      have hxd := hS x hx
      have hne2' : p.2.tail ≠ [] := List.length_pos_iff.mp (by rw [List.length_tail]; omega)
      refine ⟨⟨hne1, hne2'⟩, x, Finset.mem_union_left _ hx, c, hc, h1, ?_⟩
      rw [h2, dropSeqIter_tail_comm hm.2.2.drop, ← List.drop_one, List.drop_drop,
          show (d - x) + 1 = d + 1 - x by omega]
  · rintro ⟨⟨hne1, hne2⟩, x, hxU, c, hc, h1, h2⟩
    rcases Finset.mem_union.mp hxU with hxS | hxImg
    · right
      have hxd := hS x hxS
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x) c, dropSeqIter (m.drop (d - x)) (k - c))
      have htail : p.2.tail = q.2 := by
        rw [h2]; dsimp [p]
        rw [dropSeqIter_tail_comm hm.2.2.drop, ← List.drop_one, List.drop_drop,
            show (d - x) + 1 = d + 1 - x by omega]
      have hp2 : 2 ≤ p.2.length := by
        have hlen := List.length_tail (l := p.2)
        have hpos : 1 ≤ p.2.tail.length := List.length_pos_iff.mpr (htail ▸ hne2)
        omega
      have hp1eq : p.1 = q.1 := h1.symm
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨hp1eq.symm ▸ hne1, List.length_pos_iff.mp (by omega)⟩,
          x, hxS, c, hc, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hp2⟩, Prod.ext hp1eq htail⟩
    · left
      rcases Finset.mem_image.mp hxImg with ⟨x₀, hx₀, rfl⟩
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x₀) c, dropSeqIter (m.drop (d - x₀)) (k - c))
      have htail : p.1.tail = q.1 := by
        rw [h1]; dsimp [p]
        rw [dropSeqIter_tail_comm hn.2.2.drop, ← List.drop_one, List.drop_drop, Nat.add_comm]
      have hp2 : 2 ≤ p.1.length := by
        have hlen := List.length_tail (l := p.1)
        have hpos : 1 ≤ p.1.tail.length := List.length_pos_iff.mpr (htail ▸ hne1)
        omega
      have hp2eq : p.2 = q.2 := by rw [h2]; dsimp [p]; congr 2; omega
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨List.length_pos_iff.mp (by omega), hp2eq ▸ hne2⟩,
          x₀, hx₀, c, hc, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hp2⟩, Prod.ext htail hp2eq⟩

/-- Exact Step 2 closure for `shiftFam`: `k ↦ k + 1`. -/
theorem step2Fam_shiftFam {n m : List ℕ} (d : ℕ) (S : Finset ℕ) (k : ℕ) :
    step2Fam (shiftFam n m d S k) = shiftFam n m d S (k + 1) := by
  ext q
  rw [step2Fam, Finset.mem_union, mem_shiftFam_iff]
  constructor
  · intro hq
    rcases hq with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hne1'⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨_, hne2⟩, x, hx, c, hc, h1, h2⟩
      refine ⟨⟨hne1', hne2⟩, x, hx, c + 1, by omega, by rw [h1, dropSeqIter_succ], ?_⟩
      rw [show k + 1 - (c + 1) = k - c by omega]; exact h2
    · rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpF, hne2'⟩
      rcases mem_shiftFam_iff.mp hpF with ⟨⟨hne1, _⟩, x, hx, c, hc, h1, h2⟩
      refine ⟨⟨hne1, hne2'⟩, x, hx, c, by omega, h1, ?_⟩
      rw [show k + 1 - c = (k - c) + 1 by omega, dropSeqIter_succ, ← h2]
  · rintro ⟨⟨hne1, hne2⟩, x, hx, c, hc, h1, h2⟩
    by_cases hc0 : 1 ≤ c
    · left
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x) (c - 1), dropSeqIter (m.drop (d - x)) (k - (c - 1)))
      have hdrop : dropSeq p.1 = q.1 := by rw [h1]; dsimp [p]; rw [← dropSeqIter_succ]; congr 1; omega
      have hp2eq : p.2 = q.2 := by rw [h2]; dsimp [p]; congr 1; omega
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨fun hemp => hne1 (by rw [← hdrop, hemp]; rfl), hp2eq ▸ hne2⟩,
          x, hx, c - 1, by omega, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hdrop.symm ▸ hne1⟩, Prod.ext hdrop hp2eq⟩
    · right
      have hc_eq : c = 0 := by omega
      subst hc_eq
      let p : List ℕ × List ℕ := (dropSeqIter (n.drop x) 0, dropSeqIter (m.drop (d - x)) k)
      have hdrop : dropSeq p.2 = q.2 := by rw [h2]; dsimp [p]; rw [← dropSeqIter_succ]
      have hp1eq : p.1 = q.1 := h1.symm
      have hpF : p ∈ shiftFam n m d S k :=
        mem_shiftFam_iff.mpr ⟨⟨hp1eq.symm ▸ hne1, fun hemp => hne2 (by rw [← hdrop, hemp]; rfl)⟩,
          x, hx, 0, Nat.zero_le _, rfl, by simp [p]⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hdrop.symm ▸ hne2⟩, Prod.ext hp1eq hdrop⟩

/-- Minkowski sum `S + T := {x + w | x ∈ S, w ∈ T}`. -/
def finsetAdd (S T : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun x => T.image (fun w => x + w))

lemma mem_finsetAdd_iff {S T : Finset ℕ} {z : ℕ} :
    z ∈ finsetAdd S T ↔ ∃ x ∈ S, ∃ w ∈ T, x + w = z := by
  unfold finsetAdd; simp only [Finset.mem_biUnion, Finset.mem_image]

lemma finsetAdd_range_one (S : Finset ℕ) : finsetAdd S (Finset.range 1) = S := by
  ext z; simp only [mem_finsetAdd_iff, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    have hw0 : w = 0 := by omega
    subst hw0; simpa using hx
  · intro hz; exact ⟨z, hz, 0, by omega, by omega⟩

lemma finsetAdd_range_succ (S : Finset ℕ) (Δ : ℕ) :
    finsetAdd S (Finset.range (Δ + 2)) =
      finsetAdd S (Finset.range (Δ + 1)) ∪ (finsetAdd S (Finset.range (Δ + 1))).image (· + 1) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_image, mem_finsetAdd_iff, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    by_cases hw0 : w = 0
    · left; exact ⟨x, hx, 0, by omega, by omega⟩
    · right; exact ⟨x + (w - 1), ⟨x, hx, w - 1, by omega, rfl⟩, by omega⟩
  · rintro (⟨x, hx, w, hw, rfl⟩ | ⟨y, ⟨x, hx, w, hw, rfl⟩, rfl⟩)
    · exact ⟨x, hx, w, by omega, rfl⟩
    · exact ⟨x, hx, w + 1, by omega, by omega⟩

/-- Exact layer-width shift identity for `shiftFam` under full shift `S + [0..Δ]`. -/
theorem targetLFam_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (d k : ℕ) {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (Δ : ℕ) :
    targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (ellFam (shiftFam n m d S k) 2),
        (layerW (shiftFam n m d S k) h - Δ) := by
  have hS_t : ∀ t, ∀ z ∈ finsetAdd S (Finset.range (t + 1)), z ≤ d + t := by
    intro t z hz
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := Finset.mem_range.mp hw; omega
  have hell_shift : ∀ (t r : ℕ), 2 ≤ r →
      ellFam (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) r =
        ellFam (shiftFam n m d S k) (r + t) := by
    intro t; induction t with
    | zero => intro r _; simp only [Nat.add_zero, Nat.zero_add, finsetAdd_range_one]
    | succ t iht =>
      intro r hr
      have hstep := step1Fam_shiftFam hn hm (k := k) (hS_t t)
      have hval := isValidFam_shiftFam hn hm (d + t) (finsetAdd S (Finset.range (t + 1))) k
      rw [show d + (t + 1) = (d + t) + 1 by omega, finsetAdd_range_succ, ← hstep,
          ellFam_step1Fam hval hr, iht (r + 1) (by omega)]
      congr 1; omega
  have hlen_le : ∀ t, lenFam (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) ≤
      lenFam (shiftFam n m d S k) - t := by
    intro t; induction t with
    | zero => rw [Nat.add_zero, Nat.sub_zero, finsetAdd_range_one]
    | succ t iht =>
      have hstep := step1Fam_shiftFam hn hm (k := k) (hS_t t)
      rw [show d + (t + 1) = (d + t) + 1 by omega, finsetAdd_range_succ, ← hstep]
      have h1 := lenFam_step1Fam_le (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k)
      omega
  set F := shiftFam n m d S k
  set F' := shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k
  have hF : IsValidFam F := isValidFam_shiftFam hn hm d S k
  have hF' : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) _ k
  by_cases hF'ne : F'.Nonempty
  · have hlenF' : lenFam F' + 1 ≤ lenFam F + 1 - Δ := by
      have h1 : lenFam F' ≤ lenFam F - Δ := hlen_le Δ
      have hpos : 1 ≤ lenFam F' := by
        obtain ⟨p, hp⟩ := hF'ne
        have h1' := isValidSeq_length_pos (hF' p hp).1
        have h2' := isValidSeq_length_pos (hF' p hp).2
        have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
        change p.1.length + p.2.length - 1 ≤ lenFam F' at hle; omega
      omega
    rw [targetLFam_eq_sum_of_ge hlenF']
    have hsum1 : ∑ r ∈ Finset.Icc 2 (lenFam F + 1 - Δ), ellFam F' r =
        ∑ r ∈ Finset.Icc (2 + Δ) (lenFam F + 1), ellFam F r := by
      refine Finset.sum_bij (fun r _ => r + Δ) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - Δ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; exact hell_shift Δ r (Finset.mem_Icc.mp hr).1
    rw [hsum1]
    have hrew : ∀ r ∈ Finset.Icc (2 + Δ) (lenFam F + 1),
        ellFam F r = ∑ h ∈ Finset.Icc 1 (ellFam F 2), if h ≤ ellFam F r then 1 else 0 := by
      intro r hr
      have hbd : ellFam F r ≤ ellFam F 2 := ellFam_antitone hF le_rfl (by have := (Finset.mem_Icc.mp hr).1; omega)
      rw [Finset.sum_boole, Nat.cast_id]
      have hflt : (Finset.Icc 1 (ellFam F 2)).filter (fun h => h ≤ ellFam F r) = Finset.Icc 1 (ellFam F r) := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hflt, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
    have h1 : ∀ r ∈ Finset.Icc 2 (lenFam F + 1), h ≤ ellFam F r ↔ r ≤ layerW F h + 1 := by
      intro r hr
      constructor
      · intro hge
        have hsub : Finset.Icc 2 r ⊆ (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) := by
          intro x hx; rw [Finset.mem_Icc] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx.1, le_trans hx.2 (Finset.mem_Icc.mp hr).2⟩,
            le_trans hge (ellFam_antitone hF hx.1 hx.2)⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle; change r + 1 - 2 ≤ layerW F h at hle; omega
      · intro hrle; by_contra hlt; push Not at hlt
        have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) ⊆ Finset.Icc 2 (r - 1) := by
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxI, hxe⟩
          rw [Finset.mem_Icc] at hxI ⊢; refine ⟨hxI.1, ?_⟩
          by_contra hge; push Not at hge
          have := ellFam_antitone hF (Finset.mem_Icc.mp hr).1 (by omega : r ≤ x)
          omega
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle; change layerW F h ≤ r - 1 + 1 - 2 at hle
        have hr2 := (Finset.mem_Icc.mp hr).1; omega
    have hW_le : layerW F h ≤ lenFam F := by
      unfold layerW
      calc _ ≤ (Finset.Icc 2 (lenFam F + 1)).card := Finset.card_filter_le _ _
        _ = lenFam F := by simp [Nat.card_Icc]
    have hflt : (Finset.Icc (2 + Δ) (lenFam F + 1)).filter (fun r => h ≤ ellFam F r) =
        Finset.Icc (2 + Δ) (layerW F h + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1', h2'⟩, hge⟩
        exact ⟨h1', (h1 r (Finset.mem_Icc.mpr ⟨by omega, h2'⟩)).mp hge⟩
      · rintro ⟨h1', h2'⟩
        have hrI : r ∈ Finset.Icc 2 (lenFam F + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact ⟨⟨h1', by omega⟩, (h1 r hrI).mpr h2'⟩
    rw [hflt, Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hF'ne
    rw [hF'ne, targetLFam_empty]
    symm; apply Finset.sum_eq_zero
    intro h hh
    have h0' : ellFam F (2 + Δ) = 0 := by
      have hsh : ellFam F' 2 = ellFam F (2 + Δ) := hell_shift Δ 2 le_rfl
      rw [hF'ne] at hsh; simp [ellFam] at hsh; exact hsh.symm
    have hW_le : layerW F h ≤ Δ := by
      unfold layerW
      have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun r => h ≤ ellFam F r) ⊆
          Finset.Icc 2 (1 + Δ) := by
        intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrI, hge⟩
        rw [Finset.mem_Icc] at hrI ⊢; refine ⟨hrI.1, ?_⟩
        by_contra hgt; push Not at hgt
        have := ellFam_antitone hF (by omega : 2 ≤ 2 + Δ) (by omega : 2 + Δ ≤ r)
        have hh1 := (Finset.mem_Icc.mp hh).1; omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle; omega
    omega

set_option maxHeartbeats 400000 in
/-- **Base Case `D = 2` for `shiftFam`** (exact 1-to-1 lift of `base_ell2_eq_three_dkFam`). -/
theorem base_ell2_eq_three_shiftFam {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (h3 : ellFam (shiftFam n m d S k) 2 = 3)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  have hF : IsValidFam F := isValidFam_shiftFam hn hm d S k
  have hne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp, ellFam] at h3
  obtain ⟨p₀, hp₀, hp₀max⟩ := Finset.exists_mem_eq_sup F hne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 2)
  have hval₀ : ellPair p₀.1 p₀.2 2 = 3 := by rw [← hp₀max]; exact h3
  have hp₀1 := (hF p₀ hp₀).1; have hp₀2 := (hF p₀ hp₀).2
  have h01 := isValidSeq_length_pos hp₀1; have h02 := isValidSeq_length_pos hp₀2
  obtain ⟨hhead1, hhead2⟩ := head_le_of_arrows_deg_le hp₀1 hp₀2 hdeg (hG p₀ hp₀)
  obtain ⟨i, j, hij, heq⟩ := ell_achieved h01 h02 (n := fun r => p₀.1[r]) (m := fun r => p₀.2[r]) le_rfl (by omega)
  have hsum3 : p₀.1[0]'h01 + p₀.2[0]'h02 - 1 = 3 := by
    change ell p₀.1.length p₀.2.length (fun r => p₀.1[r]) (fun r => p₀.2[r]) 2 = 3 at hval₀
    have hi0 : i = ⟨0, h01⟩ := Fin.ext (show i.val = 0 by omega)
    have hj0 : j = ⟨0, h02⟩ := Fin.ext (show j.val = 0 by omega)
    rw [heq, hi0, hj0] at hval₀; exact hval₀
  have ha0_eq2 : p₀.1[0]'h01 = 2 := by omega
  have hb0_eq2 : p₀.2[0]'h02 = 2 := by omega
  rcases mem_shiftFam_iff.mp hp₀ with ⟨_, x₀, hx₀S, c₀, hc₀, hp1eq, hp2eq⟩
  have hx₀ := hS x₀ hx₀S
  have hk0 : k = 0 := by
    have hnx₀_len : 0 < (n.drop x₀).length := lt_of_lt_of_le (by rw [← hp1eq]; exact h01) (dropSeqIter_length_le _ _)
    have hmy₀_len : 0 < (m.drop (d - x₀)).length := lt_of_lt_of_le (by rw [← hp2eq]; exact h02) (dropSeqIter_length_le _ _)
    have hnx₀_eq : (n.drop x₀)[0]'hnx₀_len = c₀ + 2 := by
      have hget := dropSeqIter_getElem_eq hn.2.2.drop c₀ 0 (by rw [← hp1eq]; exact h01)
      have h0eq : (dropSeqIter (n.drop x₀) c₀)[0]'(by rw [← hp1eq]; exact h01) = 2 := by simpa [hp1eq] using ha0_eq2
      omega
    have hmy₀_eq : (m.drop (d - x₀))[0]'hmy₀_len = (k - c₀) + 2 := by
      have hget := dropSeqIter_getElem_eq hm.2.2.drop (k - c₀) 0 (by rw [← hp2eq]; exact h02)
      have h0eq : (dropSeqIter (m.drop (d - x₀)) (k - c₀))[0]'(by rw [← hp2eq]; exact h02) = 2 := by simpa [hp2eq] using hb0_eq2
      omega
    by_contra hk_ne
    by_cases hc₀_pos : 1 ≤ c₀
    · have hlenA := dropSeqIter_getElem_of_ge hn.2.2.drop (c₀ - 1) 0 hnx₀_len (by omega)
      have hlenB := dropSeqIter_getElem_of_ge hm.2.2.drop (k - (c₀ - 1)) 0 hmy₀_len (by omega)
      let q := (dropSeqIter (n.drop x₀) (c₀ - 1), dropSeqIter (m.drop (d - x₀)) (k - (c₀ - 1)))
      have hqF : q ∈ F := mem_shiftFam_iff.mpr ⟨⟨List.length_pos_iff.mp hlenA, List.length_pos_iff.mp hlenB⟩,
        x₀, hx₀S, c₀ - 1, by omega, rfl, rfl⟩
      have hqhead := (head_le_of_arrows_deg_le (hF q hqF).1 (hF q hqF).2 hdeg (hG q hqF)).1
      have hqget := (dropSeqIter_getElem_eq hn.2.2.drop (c₀ - 1) 0 hlenA).1
      change q.1[0]'hlenA ≤ 2 at hqhead; dsimp only [q] at hqhead; omega
    · have hlenA := dropSeqIter_getElem_of_ge hn.2.2.drop (c₀ + 1) 0 hnx₀_len (by omega)
      have hlenB := dropSeqIter_getElem_of_ge hm.2.2.drop (k - (c₀ + 1)) 0 hmy₀_len (by omega)
      let q := (dropSeqIter (n.drop x₀) (c₀ + 1), dropSeqIter (m.drop (d - x₀)) (k - (c₀ + 1)))
      have hqF : q ∈ F := mem_shiftFam_iff.mpr ⟨⟨List.length_pos_iff.mp hlenA, List.length_pos_iff.mp hlenB⟩,
        x₀, hx₀S, c₀ + 1, by omega, rfl, rfl⟩
      have hqhead := (head_le_of_arrows_deg_le (hF q hqF).1 (hF q hqF).2 hdeg (hG q hqF)).2
      have hqget := (dropSeqIter_getElem_eq hm.2.2.drop (k - (c₀ + 1)) 0 hlenB).1
      change q.2[0]'hlenB ≤ 2 at hqhead; dsimp only [q] at hqhead; omega
  subst hk0
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have hp1_drop : p₀.1 = n.drop x₀ := by
    rw [hp1eq, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
  have hp2_drop : p₀.2 = m.drop (d - x₀) := by
    rw [hp2eq, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
  have hp1_len : p₀.1.length = n.length - x₀ := by rw [hp1_drop, List.length_drop]
  have hp2_len : p₀.2.length = m.length - (d - x₀) := by rw [hp2_drop, List.length_drop]
  have hlen_eq : lenFam F = p₀.1.length + p₀.2.length - 1 := by
    apply le_antisymm
    · unfold lenFam; refine Finset.sup_le (fun q hq => ?_)
      rcases mem_shiftFam_iff.mp hq with ⟨⟨hne1, hne2⟩, x, hxS, c, hc, hq1, hq2⟩
      have hc0 : c = 0 := by omega
      have hx := hS x hxS
      have hq1_l : q.1.length = n.length - x := by
        rw [hq1, hc0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy)), List.length_drop]
      have hq2_l : q.2.length = m.length - (d - x) := by
        rw [hq2, hc0, Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy)), List.length_drop]
      have h1len : 1 ≤ q.1.length := List.length_pos_iff.mpr hne1
      have h2len : 1 ≤ q.2.length := List.length_pos_iff.mpr hne2
      omega
    · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp₀
  have hell_eq : ∀ r, 2 ≤ r → ellFam F r = ellPair p₀.1 p₀.2 r := by
    intro r hr; apply le_antisymm
    · unfold ellFam; refine Finset.sup_le (fun q hq => ?_)
      rcases mem_shiftFam_iff.mp hq with ⟨⟨hne1, hne2⟩, x, hxS, c, hc, hq1, hq2⟩
      have hc0 : c = 0 := by omega
      have hx := hS x hxS
      have hq1_drop : q.1 = n.drop x := by
        rw [hq1, hc0, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))]
      have hq2_drop : q.2 = m.drop (d - x) := by
        rw [hq2, hc0, Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]
      have hq1_len : q.1.length = n.length - x := by rw [hq1_drop, List.length_drop]
      have hq2_len : q.2.length = m.length - (d - x) := by rw [hq2_drop, List.length_drop]
      obtain ⟨hqh1, hqh2⟩ := head_le_of_arrows_deg_le (hF q hq).1 (hF q hq).2 hdeg (hG q hq)
      have hq01 := isValidSeq_length_pos (hF q hq).1; have hq02 := isValidSeq_length_pos (hF q hq).2
      unfold ellPair ell; refine Finset.sup_le (fun ⟨a, b⟩ hab => ?_)
      have hsum : (a.val + 1) + (b.val + 1) = r := (Finset.mem_filter.mp hab).2
      have hqa_le2 : q.1[a] ≤ 2 :=
        le_trans (isValidSeq_antitone (hF q hq).1 (show (⟨0, hq01⟩ : Fin q.1.length) ≤ a from Fin.mk_le_mk.mpr (Nat.zero_le a.val))) hqh1
      have hqb_le2 : q.2[b] ≤ 2 :=
        le_trans (isValidSeq_antitone (hF q hq).2 (show (⟨0, hq02⟩ : Fin q.2.length) ≤ b from Fin.mk_le_mk.mpr (Nat.zero_le b.val))) hqh2
      have hu_lt : x + a.val < n.length := by have := a.isLt; omega
      have hv_lt : (d - x) + b.val < m.length := by have := b.isLt; omega
      have hqa_eq : q.1[a] = n[x + a.val]'hu_lt :=
        Eq.trans (by congr 1) (List.getElem_drop (xs := n) (i := x) (j := a.val) (h := by rw [← hq1_drop]; exact a.isLt))
      have hqb_eq : q.2[b] = m[(d - x) + b.val]'hv_lt :=
        Eq.trans (by congr 1) (List.getElem_drop (xs := m) (i := d - x) (j := b.val) (h := by rw [← hq2_drop]; exact b.isLt))
      change q.1[a] + q.2[b] - 1 ≤ ellPair p₀.1 p₀.2 r
      by_cases hu : x₀ ≤ x + a.val
      · by_cases hv : d - x₀ ≤ (d - x) + b.val
        · let a' : Fin p₀.1.length := ⟨x + a.val - x₀, by omega⟩
          let b' : Fin p₀.2.length := ⟨(d - x) + b.val - (d - x₀), by omega⟩
          have ha'_eq : p₀.1[a'] = n[x + a.val]'hu_lt :=
            (Eq.trans (by congr 1) (List.getElem_drop (xs := n) (i := x₀) (j := a'.val) (h := by rw [← hp1_drop]; exact a'.isLt))).trans
              (by congr 1; dsimp [a']; omega)
          have hb'_eq : p₀.2[b'] = m[(d - x) + b.val]'hv_lt :=
            (Eq.trans (by congr 1) (List.getElem_drop (xs := m) (i := d - x₀) (j := b'.val) (h := by rw [← hp2_drop]; exact b'.isLt))).trans
              (by congr 1; dsimp [b']; omega)
          have hsum' : (a'.val + 1) + (b'.val + 1) = r := by dsimp [a', b']; omega
          have hle := le_ell_of_add (n := fun t => p₀.1[t]) (m := fun t => p₀.2[t]) a' b' hsum'
          change p₀.1[a'] + p₀.2[b'] - 1 ≤ ellPair p₀.1 p₀.2 r at hle
          rw [hqa_eq, hqb_eq, ← ha'_eq, ← hb'_eq]; exact hle
        · let a' : Fin p₀.1.length := ⟨r - 2, by omega⟩
          let b' : Fin p₀.2.length := ⟨0, h02⟩
          have ha'_ge : n[x + a.val]'hu_lt ≤ p₀.1[a'] := by
            have h1'' : p₀.1[a'] = n[x₀ + a'.val]'(by dsimp [a']; omega) :=
              Eq.trans (by congr 1) (List.getElem_drop (xs := n) (i := x₀) (j := a'.val) (h := by rw [← hp1_drop]; exact a'.isLt))
            rw [h1'']
            exact isValidSeq_antitone hn (show (⟨x₀ + a'.val, by dsimp [a']; omega⟩ : Fin n.length) ≤ ⟨x + a.val, hu_lt⟩ from Fin.mk_le_mk.mpr (by dsimp [a']; omega))
          have hsum' : (a'.val + 1) + (b'.val + 1) = r := by dsimp [a', b']; omega
          have hle := le_ell_of_add (n := fun t => p₀.1[t]) (m := fun t => p₀.2[t]) a' b' hsum'
          change p₀.1[a'] + p₀.2[b'] - 1 ≤ ellPair p₀.1 p₀.2 r at hle
          have : p₀.2[b'] = 2 := hb0_eq2
          rw [hqa_eq, hqb_eq]; omega
      · let a' : Fin p₀.1.length := ⟨0, h01⟩
        let b' : Fin p₀.2.length := ⟨r - 2, by omega⟩
        have hb'_ge : m[(d - x) + b.val]'hv_lt ≤ p₀.2[b'] := by
          have h2'' : p₀.2[b'] = m[(d - x₀) + b'.val]'(by dsimp [b']; omega) :=
            Eq.trans (by congr 1) (List.getElem_drop (xs := m) (i := d - x₀) (j := b'.val) (h := by rw [← hp2_drop]; exact b'.isLt))
          rw [h2'']
          exact isValidSeq_antitone hm (show (⟨(d - x₀) + b'.val, by dsimp [b']; omega⟩ : Fin m.length) ≤ ⟨(d - x) + b.val, hv_lt⟩ from Fin.mk_le_mk.mpr (by dsimp [b']; omega))
        have hsum' : (a'.val + 1) + (b'.val + 1) = r := by dsimp [a', b']; omega
        have hle := le_ell_of_add (n := fun t => p₀.1[t]) (m := fun t => p₀.2[t]) a' b' hsum'
        change p₀.1[a'] + p₀.2[b'] - 1 ≤ ellPair p₀.1 p₀.2 r at hle
        have : p₀.1[a'] = 2 := ha0_eq2
        rw [hqa_eq, hqb_eq]; omega
    · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 r) hp₀
  have htarget : targetLFam F = targetL p₀.1.length p₀.2.length (fun r => p₀.1[r]) (fun r => p₀.2[r]) 0 := by
    unfold targetLFam targetL
    rw [hlen_eq, show p₀.1.length + p₀.2.length - 1 + 1 = p₀.1.length + p₀.2.length by omega, zero_add]
    exact Finset.sum_congr rfl (fun r hr => hell_eq r (Finset.mem_Icc.mp hr).1)
  rw [htarget]
  exact erdos_561_universal_D2_deg_le_two h01 h02 G (fun r => p₀.1[r]) (fun r => p₀.2[r])
    (isValidSeq_antitone hp₀1) (isValidSeq_antitone hp₀2)
    (isValidSeq_pos hp₀1) (isValidSeq_pos hp₀2) ha0_eq2 hb0_eq2 hdeg (hG p₀ hp₀)

/-- Strong induction hypothesis for arbitrary `shiftFam n m d S k` with `∀ x ∈ S, x ≤ d`. -/
def IH_shift (L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
    IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S k) →
    targetLFam (shiftFam n m d S k) < L_bound →
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard

lemma ih_shift_single_pair {L_bound N : ℕ} (hIH : IH_shift L_bound)
    {H : SimpleGraph (Fin N)} {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows H (starForestL a) (starForestL b))
    (hlt : targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) < L_bound) :
    targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) ≤ H.edgeSet.ncard := by
  have h0 := shiftFam_zero_singleton ha hb
  have hArrF : ArrowsFam H (shiftFam a b 0 {0} 0) := fun p hp => by
    rw [h0, Finset.mem_singleton] at hp; rw [hp]; exact hArr
  rw [← h0] at hlt ⊢
  exact hIH ha hb (fun x hx => by simp at hx; omega) hArrF hlt

private lemma edgeSet_ncard_eq_add_sdiff_sf {N : ℕ} {G M : SimpleGraph (Fin N)} (hMG : M ≤ G) :
    G.edgeSet.ncard = M.edgeSet.ncard + (G \ M).edgeSet.ncard := by
  have hdisj : Disjoint M.edgeSet (G \ M).edgeSet := Set.disjoint_left.mpr (fun e heM heD => by
    induction e using Sym2.ind with | _ u v => rw [mem_edgeSet] at heM heD; exact heD.2 heM)
  have hunion : M.edgeSet ∪ (G \ M).edgeSet = G.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_union, mem_edgeSet, sdiff_adj]
      exact ⟨fun h => h.elim (fun hM => hMG hM) (fun hD => hD.1),
             fun hG => if hM : M.Adj u v then Or.inl hM else Or.inr ⟨hG, hM⟩⟩
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- **Master Strong Induction Skeleton for `shiftFam`**:
Handles Base `ℓ₂ ≤ 1`, Base `ℓ₂ = 2`, Base `ℓ₂ = 3`, Step 1 (`Δ(G) ≥ ℓ₂`), and Step 2 (`ν(G) ≥ lenFam`),
delegating ONLY Step 3 (`3 ≤ D`, `Δ(G) ≤ D`, `ν(G) ≤ lenFam - 1`). -/
theorem shiftFam_edge_lower_bound_of_step3
    (hStep3 : ∀ (L_bound : ℕ), IH_shift L_bound →
      ∀ {N D : ℕ}, 3 ≤ D → ∀ {G : SimpleGraph (Fin N)}
        {n m : List ℕ}, IsValidSeq n → IsValidSeq m →
        ∀ {d k : ℕ} {S : Finset ℕ}, (∀ x ∈ S, x ≤ d) →
        ArrowsFam G (shiftFam n m d S k) →
        ellFam (shiftFam n m d S k) 2 = D + 1 →
        targetLFam (shiftFam n m d S k) = L_bound →
        (∀ v : Fin N, G.degree v ≤ D) →
        matchingNum G ≤ lenFam (shiftFam n m d S k) - 1 →
        targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard) :
    ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S k) →
      targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ (L_bound : ℕ) {N : ℕ} {G : SimpleGraph (Fin N)}
      {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S k) →
      targetLFam (shiftFam n m d S k) = L_bound →
      targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard from
    fun {N G n m d k S} hn hm hS hG => hmain _ hn hm hS hG rfl
  intro L_bound
  induction L_bound using Nat.strong_induction_on with
  | h L_bound ih =>
    intro N G n m d k S hn hm hS hG hL
    have hIH : IH_shift L_bound := fun hn' hm' hS' hG' hlt => ih _ hlt hn' hm' hS' hG' rfl
    set F := shiftFam n m d S k
    have hF : IsValidFam F := isValidFam_shiftFam hn hm d S k
    by_cases hle1 : ellFam F 2 ≤ 1
    · exact base_ell2_le_one hF hG hle1
    have hne : F.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ellFam F 2 = 0 := by simp [hemp, ellFam]
      omega
    by_cases hdeg : ∃ v : Fin N, ellFam F 2 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      let S' := S ∪ S.image (· + 1)
      have hS' : ∀ x ∈ S', x ≤ d + 1 := fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2
        · have := hS x h1; omega
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩; have := hS y hy; omega
      have hArr1 : ArrowsFam (deleteVertexEdges G v) (shiftFam n m (d + 1) S' k) := by
        rw [← step1Fam_shiftFam hn hm hS]; exact arrowsFam_deleteVertexEdges_step1 hF hG v
      have hT1 : ellFam F 2 + targetLFam (shiftFam n m (d + 1) S' k) = targetLFam F := by
        rw [← step1Fam_shiftFam hn hm hS]; exact targetLFam_step1Fam hF hne
      have hih1 := hIH hn hm hS' hArr1 (by omega)
      have he1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      omega
    push Not at hdeg
    by_cases heq2 : ellFam F 2 = 2
    · exact absurd (base_ell2_eq_two_deg_le_one hF hG heq2 (fun v => by have := hdeg v; omega)) False.elim
    by_cases heq3 : ellFam F 2 = 3
    · exact base_ell2_eq_three_shiftFam hn hm hS hG heq3 (fun v => by have := hdeg v; omega)
    set D := ellFam F 2 - 1
    have hD : 3 ≤ D := by omega
    have hellD : ellFam F 2 = D + 1 := by omega
    by_cases hmatch : lenFam F ≤ matchingNum G
    · obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
      have hArr2 : ArrowsFam (G \ M) (shiftFam n m d S (k + 1)) := by
        rw [← step2Fam_shiftFam d S k]; exact arrowsFam_deleteMatching_step2 hF hG hMG hMdeg
      have hT2 := targetLFam_step2Fam hF hne
      rw [step2Fam_shiftFam d S k] at hT2
      have hih2 := hIH hn hm hS hArr2 (by omega)
      have he2 := edgeSet_ncard_eq_add_sdiff_sf hMG
      omega
    exact hStep3 L_bound hIH hD hn hm hS hG hellD hL
      (fun v => by have := hdeg v; omega) (by dsimp only [F] at hmatch; omega)

/-- Final Lemma B for `shiftFam`: `targetLFam F - (lenFam F - matchingNum G) ≤ G.edgeSet.ncard`. -/
theorem shiftFam_final_lemma_B {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hne : (shiftFam n m d S k).Nonempty)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift (targetLFam (shiftFam n m d S k))) :
    targetLFam (shiftFam n m d S k) - (lenFam (shiftFam n m d S k) - matchingNum G) ≤
      G.edgeSet.ncard := by
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  have hF := isValidFam_shiftFam hn hm d S k
  have hArr2 : ArrowsFam (G \ M) (shiftFam n m d S (k + 1)) := by
    rw [← step2Fam_shiftFam d S k]; exact arrowsFam_deleteMatching_step2 hF hG hMG hMdeg
  have hT2 := targetLFam_step2Fam hF hne
  rw [step2Fam_shiftFam d S k] at hT2
  have hih2 := hIH hn hm hS hArr2 hT2.2
  have he2 := edgeSet_ncard_eq_add_sdiff_sf hMG
  omega

end Erdos561
