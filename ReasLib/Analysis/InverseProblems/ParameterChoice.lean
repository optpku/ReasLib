/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic regularization parameter choice

The vanishing regime requires both the regularization parameter and the
squared data error divided by that parameter to tend to zero. Relative to a
benchmark sequence, asymptotic optimality means asymptotic equivalence, and
order optimality allows a positive constant multiple of the benchmark.
Mean-square convergence is the vanishing of the expected squared
estimation error.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 6 and 7.
-/

public section

open Filter
open scoped Topology

namespace ParameterChoice

/-- A regularization parameter sequence `α` is in the vanishing regime for the
data-error sequence `δ` when both `α n` and `δ n ^ 2 / α n` tend to zero as
`n` tends to infinity. -/
structure VanishingRegime (α δ : ℕ → ℝ) : Prop where
  /-- The regularization parameter sequence `α` tends to `0` along `Filter.atTop`. -/
  tendstoAlpha : Tendsto α atTop (𝓝 0)
  /-- The ratio `δ n ^ 2 / α n` tends to `0` along `Filter.atTop`. -/
  tendstoErrorSqDivAlpha : Tendsto (fun n ↦ δ n ^ 2 / α n) atTop (𝓝 0)

namespace VanishingRegime

set_option linter.defProp false in
/-- Construct a vanishing regime from the limits of the parameter sequence `α`
and the normalized squared data error `δ n ^ 2 / α n`. -/
def ofTendsto {α δ : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun n ↦ δ n ^ 2 / α n) atTop (𝓝 0)) :
    VanishingRegime α δ :=
  { tendstoAlpha := hα
    tendstoErrorSqDivAlpha := hδα }

/-- The vanishing regime is equivalent to convergence to zero of both the
regularization parameter `α n` and the ratio `δ n ^ 2 / α n` along `atTop`. -/
theorem iff {α δ : ℕ → ℝ} :
    VanishingRegime α δ ↔
      Tendsto α atTop (𝓝 0) ∧ Tendsto (fun n ↦ δ n ^ 2 / α n) atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨h.tendstoAlpha, h.tendstoErrorSqDivAlpha⟩
  · rintro ⟨hα, hδα⟩
    exact ofTendsto hα hδα

end VanishingRegime

/-- A regularization parameter sequence `α` is exactly optimal relative to a
benchmark sequence `αopt` if they are eventually equal as `n → ∞`. -/
@[expose] def IsExactOptimal (α αopt : ℕ → ℝ) : Prop :=
  α =ᶠ[Filter.atTop] αopt

/-- A parameter sequence is exactly optimal relative to its benchmark if and
only if the sequences agree at every index at or above some natural threshold. -/
theorem IsExactOptimal_iff (α αopt : ℕ → ℝ) :
    IsExactOptimal α αopt ↔ ∃ n₀, ∀ n ≥ n₀, α n = αopt n := by
  change (∀ᶠ n in Filter.atTop, α n = αopt n) ↔
    ∃ n₀, ∀ n ≥ n₀, α n = αopt n
  exact Filter.eventually_atTop

/-- A regularization parameter selection method with
parameter sequence `α` is asymptotically optimal relative to a benchmark
sequence `αopt` when `α` and `αopt` are asymptotically equivalent as
`n → ∞`. Choosing `αopt = αₑ` gives asymptotic e-optimality, and
`αopt = αₚ` gives the analogous p-optimality notion. -/
@[expose] def IsAsymptoticallyOptimal (α αopt : ℕ → ℝ) : Prop :=
  Asymptotics.IsEquivalent Filter.atTop α αopt

/-- An asymptotically optimal parameter sequence is asymptotically equivalent
to its benchmark sequence. -/
theorem IsAsymptoticallyOptimal.isEquivalent {α αopt : ℕ → ℝ}
    (h : IsAsymptoticallyOptimal α αopt) :
    Asymptotics.IsEquivalent Filter.atTop α αopt :=
  h

/-- If a regularization parameter sequence `α` is asymptotically equivalent
to its benchmark `αopt` as `n → ∞`, then `α` is asymptotically optimal
relative to `αopt`. -/
theorem IsAsymptoticallyOptimal.of_isEquivalent {α αopt : ℕ → ℝ}
    (h : Asymptotics.IsEquivalent Filter.atTop α αopt) :
    IsAsymptoticallyOptimal α αopt :=
  h

/-- A regularization parameter sequence `α` is order-optimal with order
constant `r` relative to a benchmark sequence `αopt` when `r` is positive and
`α` is asymptotically equivalent to `fun n ↦ r * αopt n`. -/
@[expose] def IsOrderOptimalWith (r : ℝ) (α αopt : ℕ → ℝ) : Prop :=
  0 < r ∧ Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n)

/-- An order-optimality witness carries a positive order constant. -/
theorem IsOrderOptimalWith.pos {r : ℝ} {α αopt : ℕ → ℝ}
    (h : IsOrderOptimalWith r α αopt) : 0 < r :=
  h.1

/-- An order-optimality witness carries the corresponding asymptotic
equivalence. -/
theorem IsOrderOptimalWith.isEquivalent {r : ℝ} {α αopt : ℕ → ℝ}
    (h : IsOrderOptimalWith r α αopt) :
    Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n) :=
  h.2

/-- The explicit positive-constant characterization of `IsOrderOptimalWith`. -/
theorem IsOrderOptimalWith_iff (r : ℝ) (α αopt : ℕ → ℝ) :
    IsOrderOptimalWith r α αopt ↔
      0 < r ∧ Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n) := by
  -- The owner definition is exactly the displayed conjunction.
  rfl

/-- A regularization parameter selection method with
parameter sequence `α` is order-optimal relative to a benchmark sequence
`αopt` when there exists a positive order constant `r` such that `α` is
asymptotically equivalent to `fun n ↦ r * αopt n` as `n → ∞`. -/
@[expose] def IsOrderOptimal (α αopt : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, IsOrderOptimalWith r α αopt

/-- The explicit positive-constant characterization of `IsOrderOptimal`. -/
theorem IsOrderOptimal_iff (α αopt : ℕ → ℝ) :
    IsOrderOptimal α αopt ↔
      ∃ r : ℝ, 0 < r ∧ Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n) := by
  constructor
  · rintro ⟨r, hr, hEqv⟩
    exact ⟨r, hr, hEqv⟩
  · rintro ⟨r, hr, hEqv⟩
    exact ⟨r, hr, hEqv⟩

/-- A regularization parameter selection method is
mean-square convergent when its expected squared estimation-error sequence tends
to `0` as `n → ∞`. -/
@[expose] def IsMeanSquareConvergent (expectedSqError : ℕ → ℝ) : Prop :=
  Filter.Tendsto expectedSqError Filter.atTop (nhds (0 : ℝ))

/-- A mean-square convergent parameter choice has expected squared error
tending to `0`. -/
theorem IsMeanSquareConvergent.tendsto_zero {expectedSqError : ℕ → ℝ}
    (h : IsMeanSquareConvergent expectedSqError) :
    Filter.Tendsto expectedSqError Filter.atTop (nhds (0 : ℝ)) :=
  h

/-- A regularization parameter selection method is
mean-square nonconvergent when its expected squared estimation-error sequence
does not tend to `0` as `n → ∞`. -/
@[expose] def IsMeanSquareNonconvergent (expectedSqError : ℕ → ℝ) : Prop :=
  ¬ IsMeanSquareConvergent expectedSqError

/-- A mean-square nonconvergent parameter choice has expected squared error
that does not tend to `0`. -/
theorem IsMeanSquareNonconvergent.not_tendsto_zero {expectedSqError : ℕ → ℝ}
    (h : IsMeanSquareNonconvergent expectedSqError) :
    ¬ Filter.Tendsto expectedSqError Filter.atTop (nhds (0 : ℝ)) := by
  simpa [IsMeanSquareNonconvergent, IsMeanSquareConvergent] using h

/-- A parameter choice is mean-square nonconvergent as soon as its expected
squared error fails to be mean-square convergent. -/
theorem isMeanSquareNonconvergent_of_not_meanSquareConvergent
    {expectedSqError : ℕ → ℝ}
    (h : ¬ IsMeanSquareConvergent expectedSqError) :
    IsMeanSquareNonconvergent expectedSqError := by
  -- The owner definition of mean-square nonconvergence is the negated
  -- convergence statement.
  exact h

end ParameterChoice
