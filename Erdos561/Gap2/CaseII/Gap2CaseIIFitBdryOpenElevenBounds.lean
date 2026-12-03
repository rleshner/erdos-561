module
public import Mathlib.Data.Nat.Basic
public section
namespace Erdos561

/-- The savings on layer ten pay the component caps when the complementary
sublist has at most two units of unfunded top width. -/
theorem fitBdry_eleven_arithmetic {w k m P W t : ℕ}
    (ws : m≤k) (ks : k≤w) (ps : m≤P) (narrow : m≤(2*m+4)/3+6)
    (budget : P+k+t+8≤W)
    (pen :
      (w-(5*(2*w+1)/12+1))+(k-(5*(2*k+1)/12+1))+(m-(5*(2*m+1)/12+1))≤t ∨
      (w-(2*w+4)/3)+(k-(2*k+4)/3)+(m-(2*m+4)/3)≤t+(2*w+4)/10 ∨
      (w-(2*w+4)/4)+(k-(2*k+4)/4)+(m-(2*m+4)/4)≤t+(2*w+4)/6) :
    2*((2*k+4)/3)≤W ∧ (2*k+4)/3+P+m≤W := by
  rcases pen with pure|two|three <;> omega

end Erdos561
