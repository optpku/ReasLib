module

public import ReasLib.Analysis.SpecialFunctions.Logarithm
public import ReasLib.Analysis.SpecialFunctions.ExponentialEquation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

section Chap05
section Section04

#check (LogAxioms : (ℝ → ℝ) → Prop)
#check (log_satisfies_LogAxioms : LogAxioms Real.log)
#check (logAxioms_eq_log_on_pos :
  ∀ {L : ℝ → ℝ}, LogAxioms L → ∀ {x : ℝ}, 0 < x → L x = Real.log x)
#check (logAxioms_unique_on_pos :
  ∀ {L₁ L₂ : ℝ → ℝ}, LogAxioms L₁ → LogAxioms L₂ →
    ∀ {x : ℝ}, 0 < x → L₁ x = L₂ x)

/- Proposition 5.4.1. There exists a unique function `L : (0,∞) → ℝ` such that
`(i)` `L 1 = 0`; `(ii)` `L` is differentiable with derivative `1/x`; `(iii)`
`L` is strictly increasing, bijective, and `L x → -∞` as `x → 0⁺` while
`L x → ∞` as `x → ∞`; `(iv)` `L (x*y) = L x + L y` for `x,y > 0`; `(v)` for
rational `q` and `x > 0`, `L (x^q) = q * L x`. -/
#check (exists_unique_log_function :
  ∃ L : ℝ → ℝ, LogAxioms L ∧ ∀ L', LogAxioms L' → ∀ {x}, 0 < x → L' x = L x)

#check (ExpAxioms : (ℝ → ℝ) → Prop)
#check (exp_satisfies_ExpAxioms : ExpAxioms Real.exp)

/- Proposition 5.4.2. There exists a unique function `E : ℝ → (0,∞)` such that
`(i)` `E 0 = 1`; `(ii)` `E` is differentiable with derivative `E x`; `(iii)`
`E` is strictly increasing, bijective onto `(0,∞)`, `E x → 0` as `x → -∞`,
and `E x → ∞` as `x → ∞`; `(iv)` `E (x + y) = E x * E y`; `(v)` for rational
`q`, `E (q * x) = (E x)^q`. -/
#check (exists_unique_exp_function : ∃! E : ℝ → ℝ, ExpAxioms E)

/- Proposition 5.4.3. Let `x, y ∈ ℝ`. (i) `exp (x*y) = (exp x)^y`.
(ii) If `x > 0`, then `ln (x^y) = y * ln x`. -/
#check (Real.exp_mul : ∀ x y : ℝ, Real.exp (x * y) = (Real.exp x) ^ y)

/- Proposition 5.4.3 (ii). If `x > 0`, then `ln (x^y) = y * ln x`. -/
#check (Real.log_rpow : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, Real.log (x ^ y) = y * Real.log x)

end Section04
end Chap05
