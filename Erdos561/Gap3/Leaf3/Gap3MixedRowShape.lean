module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TBr2A
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

private theorem mixed_rows_blue_right_long
    {N D d x₀ y : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) (hm : IsValidSeq m)
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hy : y ≤ d) (hx₀y : x₀ < y)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hb2 : 0 < countGe b 2)
    (ha' : IsValidSeq (n.drop y)) (hb' : IsValidSeq (m.drop (d - y)))
    (harr : Arrows G (starForestL a) (starForestL b))
    (harr' : Arrows G (starForestL (n.drop y)) (starForestL (m.drop (d - y))))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    (he : b.length ≤ excessSum a) : excessSum a + 1 < (n.drop y).length := by
  have ha'pos := isValidSeq_length_pos ha'
  have hbpos := isValidSeq_length_pos hb
  have hr : (n.drop y).length + (y - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at ha'pos
    omega
  have hb'len : (m.drop (d - y)).length = b.length + (y - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbpos
    omega
  have hb'two : y - x₀ < countGe (m.drop (d - y)) 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hb2
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have e : countGe (m.drop (d - y)) 2 ≤ excessSum (m.drop (d - y)) := by
    simpa using mul_countGe_le_excessSum hb' (by decide : 2 ≤ 2)
  have hlen := w1_length_of_excess hD hdeg ha hb harr hnu he
  by_contra! hsmall
  have hnu' : matchingNum G ≤ (m.drop (d - y)).length + (n.drop y).length - 2 := by omega
  have hlen' := w1_length_of_excess hD hdeg hb' ha' (arrows_symm harr') hnu' (by omega)
  omega

/-- A row above both anchor endpoints is realized by the pure blue endpoint or
lies at the unique transition immediately above the last attainable blue height. -/
theorem mixed_rows_exception_shape
    {N D d h : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hh : h ∈ Icc 3 D)
    (hexc : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW (shiftFam n m d S 0) h) :
    (∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        0 < countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h = (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∨
    (∃ x₀ ∈ S, a = n.drop x₀ ∧ b = m.drop (d - x₀) ∧
        W1TransitionHeight n m d S x₀ h ∧ 4 ≤ h ∧ b.length < countGe a 2 ∧
        layerW (shiftFam n m d S 0) h < countGe a 2) := by
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hab := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have htop := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hhI := mem_Icc.mp hh
  have hapos := ns_countGe_antitone a hhI.2
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have excess := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  have el := two_three_le_excess a
  obtain ⟨x₀, hx₀, hax, hbx, x, hx, u, v, hlt, hp', hu, hv, huv, hru, hbv, hw, hblue,
    hrlen, hcgu, hcap, hblen, hbcount⟩ :=
    chit_achiever_props hD hn hm hS hp haD hb2 hh hexc
  -- At red cutoff three or higher the excess bound already puts the row below the anchor.
  have hu2 : u ≤ 2 := by
    by_contra! h
    have := ns_countGe_antitone a (show 3 ≤ u by omega)
    omega
  have hlow := layerW_ge_countGe_add_of_mem hf hp' (h := h) (u := u) (v := v) (by omega) hru hbv
  change _ ≤ layerW (shiftFam n m d S 0) h at hlow
  by_cases hu1 : u = 1
  · subst u
    have hvh : v = h := by omega
    subst v
    rw [ns_countGe_one_eq_length (hf _ hp').1] at hw hlow
    exact Or.inl ⟨x, hx, hp', hbv, le_antisymm hw hlow⟩
  right
  have hueq : u = 2 := by omega
  subst u
  have hvh : v = h - 1 := by omega
  subst v
  have hcap' : layerW (shiftFam n m d S 0) h < countGe a 2 := by omega
  have ht : b.length < countGe a 2 := by omega
  refine ⟨x₀, hx₀, hax, hbx, ⟨⟨x, hx, hlt, hp', hbv, hru, le_antisymm hw hlow⟩, ?_⟩,
    by omega, ht, hcap'⟩
  -- A blue star at height h would make the pure blue endpoint larger than this mixed row.
  intro y hy hlt' hp''
  by_contra! hbluePos
  have hlong := mixed_rows_blue_right_long ha hb hm hD hdeg (hS _ hy) hlt' hax hbx hbpos
    (hf _ hp'').1 (hf _ hp'').2 (hG _ hp) (hG _ hp'') hab (by omega)
  have hyu := ns_countGe_one_eq_length (hf _ hp'').1
  have hyp := isValidSeq_length_pos (hf _ hp'').1
  have he := layerW_ge_countGe_add_of_mem hf hp'' (h := h) (u := 1) (v := h) (by omega)
    (by rw [hyu]; exact hyp) (by omega)
  rw [hyu] at he
  change (n.drop y).length + countGe (m.drop (d - y)) h - 1 ≤ layerW (shiftFam n m d S 0) h at he
  omega

/-- Below the transition the same pure blue pair realizes every row. Above it
the two anchor endpoints suffice. -/
theorem mixed_rows_transition
    {N D d g x₀ : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hbig : b.length < countGe a 2) (hg : g ∈ Icc 4 D) (htr : W1TransitionHeight n m d S x₀ g) :
    let F := shiftFam n m d S 0
    ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
      2 * countGe a 2 < (n.drop x).length ∧
      0 < countGe (n.drop x) 2 ∧ 0 < countGe (m.drop (d - x)) (g - 1) ∧
      layerW F g = countGe (n.drop x) 2 + countGe (m.drop (d - x)) (g - 1) - 1 ∧
      (∀ h ∈ Icc 1 (g - 1), 0 < countGe (m.drop (d - x)) h ∧
        layerW F h = (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∧
      (∀ h ∈ Icc (g + 1) D, countGe a h ≤ b.length ∧ countGe a (h - 1) ≤ b.length ∧
        layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1)) ∧
      (g < D → layerW F D ≤ b.length + layerW F (D + 1) - 1) := by
  intro F
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (val _ hp).1
  have hb : IsValidSeq b := (val _ hp).2
  have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2
  have hab := w1_matching_at_anchor val hlayers.1 hnu
  have htop := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hthree := ns_countGe_antitone a hD
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have eb := two_three_le_excess a
  have er := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  obtain ⟨⟨x, hx, hlt, hpair, hq, hr, hwg⟩, hnone⟩ := htr
  have hlen3 := w1_red_length_three_counts hD hdeg ha hb (by omega) hbig (hG _ hp) hab
  have hl := w1_mixed_red_prefix_length hn hax hlt.le hr (by omega)
  have hgI := mem_Icc.mp hg
  -- Above g, an exceptional row would require a blue star at or above g.
  have upper (h) (hi : h ∈ Icc (g + 1) D) :
      countGe a h ≤ b.length ∧ countGe a (h - 1) ≤ b.length ∧
      layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) := by
    have hh := mem_Icc.mp hi
    have hh3 := ns_countGe_antitone a (show 3 ≤ h by omega)
    have hpred := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
    refine ⟨by omega, by omega, ?_⟩
    by_contra! hfail
    obtain ⟨y₀, hy₀, hyax, hybx, y, hy, u, v, hylt, hyp, hu, hv, huv, hyu, hyv, hw, hblue,
      hrlen, hcgu, hcap, hblen, hbcount⟩ :=
      chit_achiever_props hD hn hm hS hp haD hb2 (h := h) (mem_Icc.mpr ⟨by omega, hh.2⟩) hfail
    change layerW F h ≤ _ at hcap
    have haDpos := ns_countGe_antitone a hh.2
    have hu2 : u ≤ 2 := by
      by_contra! hu3
      have := ns_countGe_antitone a (show 3 ≤ u by omega)
      omega
    have hy₀eq : y₀ = x₀ := by
      have hlen := congrArg List.length (hyax.symm.trans hax)
      have hpos := isValidSeq_length_pos ha
      rw [hax, List.length_drop] at hpos
      rw [List.length_drop, List.length_drop] at hlen
      omega
    subst y₀
    have hz := hnone y hy hylt hyp
    have hanti := ns_countGe_antitone (m.drop (d - y)) (show g ≤ v by omega)
    omega
  have last (hd : g < D) : layerW F D ≤ b.length + layerW F (D + 1) - 1 := by
    obtain ⟨_, hpred, H⟩ := upper D (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have htopWidth := hlayers.2.2.2
    change countGe a D + countGe b 2 - 1 ≤ layerW F (D + 1) at htopWidth
    omega
  refine ⟨x, hx, hlt, hpair, hl, hr, hq, hwg, ?_, upper, last⟩
  intro h hi
  have hh := mem_Icc.mp hi
  have hqh := hq.trans_le (ns_countGe_antitone _ hh.2)
  have hlpos := isValidSeq_length_pos (val _ hpair).1
  have hxD := hS _ hx
  have hx0D := hS _ hx₀
  have hb'pos := isValidSeq_length_pos hb
  have hlen : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    change 0 < (n.drop x).length at hlpos
    rw [List.length_drop] at hlpos
    omega
  have hb'len : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hb'pos
    omega
  have ht2 : countGe (m.drop (d - x)) 2 = countGe b 2 + (x - x₀) := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbpos ⊢
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  refine ⟨hqh, ?_⟩
  -- The first two widths have explicit formulas. Higher pure-blue widths are shift invariant.
  by_cases h1 : h = 1
  · subst h
    rw [ns_countGe_one_eq_length (val _ hpair).2]
    change layerW (shiftFam n m d S 0) 1 = _
    rw [hlayers.1]
    change a.length + b.length - 1 = (n.drop x).length + (m.drop (d - x)).length - 1
    omega
  by_cases h2 : h = 2
  · subst h
    change layerW (shiftFam n m d S 0) 2 = _
    rw [hlayers.2.1]
    omega
  have low := layerW_ge_countGe_add_of_mem val hpair (h := h) (u := 1) (v := h)
    (by omega) (by rw [ns_countGe_one_eq_length (val _ hpair).1]; exact hlpos) hqh
  rw [ns_countGe_one_eq_length (val _ hpair).1] at low
  refine le_antisymm ?_ low
  by_contra! hbad
  have h3 := ns_countGe_antitone a (show 3 ≤ h by omega)
  have hp2 := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
  have hcblen : countGe b 2 ≤ b.length := List.length_filter_le ..
  have hchit : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW F h := by omega
  obtain ⟨y, hy, hyp, hyb, hyw⟩ | ⟨y₀, hy₀, hay, hby, hytr, _, _, hyw⟩ :=
    mixed_rows_exception_shape hD hdeg hn hm hS hG hnu hp haD hb2
      (h := h) (mem_Icc.mpr ⟨by omega, by omega⟩) hchit
  · change layerW F h = _ at hyw
    have hyD := hS _ hy
    have hylen := isValidSeq_length_pos (val _ hyp).1
    change 0 < (n.drop y).length at hylen
    change 0 < (n.drop x).length at hlpos
    rw [List.length_drop] at hylen hlpos hyw hbad
    rw [ns_countGe_drop_antitone hm.2.2] at hyb hqh hyw hbad
    omega
  · change layerW F h < _ at hyw
    omega

end Erdos561
