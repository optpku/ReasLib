module

public import ReasLib.Combinatorics.SimpleGraph.CyclicSupport
public import Mathlib.Basic.Real.Basic

@[expose] public section

variable {V : Type}

/-- The odd-cycle inequality right-hand side attached to a cyclic support is `(length - 1) / 2`.
-/
def odd_cycle_inequality_rhs (C : CycleSupport V) : ℝ :=
  (((C.length - 1) / 2 : ℕ) : ℝ)

/-- `odd_cycle_inequality_rhs C` is the floor-half right-hand side `(|C| - 1) / 2`. -/
theorem odd_cycle_inequality_rhs_eq
    (C : CycleSupport V) :
    odd_cycle_inequality_rhs C = (((C.length - 1) / 2 : ℕ) : ℝ) := rfl

/-- The web inequality right-hand side is `⌊n / (k + 1)⌋`, implemented by natural-number
division. -/
def WebSupport.inequalityRhs (W : WebSupport V) : ℝ :=
  ((W.length / (W.width + 1) : ℕ) : ℝ)

/-- `WebSupport.inequalityRhs W` is the floor of `n / (k + 1)` for the web parameters of `W`. -/
theorem WebSupport.inequalityRhs_eq
    (W : WebSupport V) :
    WebSupport.inequalityRhs W = ((W.length / (W.width + 1) : ℕ) : ℝ) := rfl
