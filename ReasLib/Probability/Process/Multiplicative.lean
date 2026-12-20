/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Multiplicative processes

The multiplicative process of a sequence of real factors starts at one and
multiplies by the next factor at each step. Its value at time `n` is the
product of the first `n` positive-index factors. The module proves
measurability and strong measurability when the factors are measurable,
and defines the factor process obtained by prefixing a constant one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 9 and 10.
-/

public section

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

open MeasureTheory
open scoped BigOperators

universe u

variable {Ω : Type u}

/-- The multiplicative process associated with a sequence `(Y_n)` of real random variables,
with `X₀ = 1` and `X_{n+1} = X_n Y_{n+1}`. -/
@[expose] def multiplicativeProcess (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ multiplicativeProcess Y n ω * Y (n + 1) ω

-- Proof sketch: unfold the recursive definition at time `0`.
/-- The multiplicative process starts from the constant value `1`. -/
@[simp] theorem multiplicativeProcess_zero (Y : ℕ → Ω → ℝ) :
    multiplicativeProcess Y 0 = fun _ ↦ 1 := by
  -- The initial value is the defining base case of the recursion.
  rfl

-- Proof sketch: unfold the recursive definition at time `n + 1`.
/-- The multiplicative process satisfies the one-step recursion `X_{n+1} = X_n Y_{n+1}`. -/
@[simp] theorem multiplicativeProcess_succ (Y : ℕ → Ω → ℝ) (n : ℕ) :
    multiplicativeProcess Y (n + 1) =
      fun ω ↦ multiplicativeProcess Y n ω * Y (n + 1) ω := by
  -- The successor step is the recursive clause of `multiplicativeProcess`.
  rfl

section

variable [MeasurableSpace Ω]

-- Proof sketch: prove by induction on `n`, using that products of measurable real-valued
-- random variables are measurable.
/-- If the factors `Y₁, Y₂, …` are measurable, then every stage of the multiplicative process is
measurable. -/
theorem measurable_multiplicativeProcess {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y (n + 1))) :
    ∀ n, Measurable (multiplicativeProcess Y n)
  | 0 => by
      -- The initial stage is the constant map `1`.
      exact measurable_const
  | n + 1 => by
      -- The recursive step multiplies two measurable real-valued functions.
      rw [multiplicativeProcess_succ]
      exact (measurable_multiplicativeProcess hY n).fun_mul (hY n)

-- Proof sketch: combine `measurable_multiplicativeProcess` with the standard fact that measurable
-- real-valued maps are strongly measurable.
/-- If the factors `Y₁, Y₂, …` are measurable, then every stage of the multiplicative process is
strongly measurable, so the process has a natural filtration. -/
theorem stronglyMeasurable_multiplicativeProcess {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y (n + 1))) :
    ∀ n, StronglyMeasurable (multiplicativeProcess Y n) := by
  intro n
  -- Real-valued measurable maps are strongly measurable.
  exact (measurable_multiplicativeProcess hY n).stronglyMeasurable

end

/-- The multiplicative process agrees with the finite product
`∏ i ∈ range n, Y (i + 1)`. -/
theorem multiplicativeProcess_eq_prod_range {Y : ℕ → Ω → ℝ} (n : ℕ) (ω : Ω) :
    multiplicativeProcess Y n ω =
      ∏ i ∈ Finset.range n, Y (i + 1) ω := by
  induction n with
  | zero =>
      -- At time `0`, the process and the empty product both equal `1`.
      simp [multiplicativeProcess]
  | succ n ih =>
      -- The recursive step appends the new factor to the prefix product.
      simp [multiplicativeProcess_succ, ih, Finset.prod_range_succ]

namespace ProbabilityTheory

/-- The factor process with constant initial coordinate `1` and coordinates `Y₁, Y₂, …`
at positive times. Its natural filtration records exactly `Y₁, …, Yₙ` at time `n`. -/
@[expose] def prefixedFactorProcess (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => Y (n + 1)

/-- If the factors `Y₁, Y₂, …` are measurable, the prefixed factor process
`1, Y₁, Y₂, …` is strongly measurable at every time. -/
theorem stronglyMeasurable_prefixedFactorProcess [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y (n + 1))) :
    ∀ n, StronglyMeasurable (prefixedFactorProcess Y n)
  | 0 => by
      -- The prefixed zeroth coordinate is the constant map `1`.
      simpa [prefixedFactorProcess] using stronglyMeasurable_const
  | n + 1 => by
      -- All positive coordinates are just the original measurable factors.
      simpa [prefixedFactorProcess] using (hY n).stronglyMeasurable

end ProbabilityTheory
