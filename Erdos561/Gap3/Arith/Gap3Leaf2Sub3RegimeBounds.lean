module

public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos561

abbrev Sub3TrappedRegimeBounds (w r sp t g U nu_out b2 EC : ℕ) : Prop :=
  (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∨
    (r + U + nu_out + g + 2 ≤ w ∧
      2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∨
    (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧
      2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∨
    (w ≤ g + r ∧
      2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out)

abbrev Sub3RegimeBounds (w r sp t g U nu_out b2 EC cb3 eb3 ax1 : ℕ) : Prop :=
  (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out) ∨
    (r + U + nu_out + g + 2 ≤ w ∧
      2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2) ∨
    (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out) ∨
    (w ≤ g + r ∧
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 3 + 2 * U + b2 + 2 * nu_out)

end Erdos561
