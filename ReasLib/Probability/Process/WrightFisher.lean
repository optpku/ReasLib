/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal

/-!
# Wright–Fisher diffusion coefficients and duality

The scalar diffusion coefficient is the square root of `γ * x * (1 - x)`
on the unit interval and vanishes outside it. For the finite interacting
model, the diffusion matrix uses the nonnegative parts of `x i` and
`1 - x i` in each diagonal entry. The migration drift sums weighted
coordinate differences and vanishes on constant configurations.

The polynomial duality observable is the product of the complexified
coordinates raised to the corresponding natural-number exponents.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

/-- The time-independent scalar Wright–Fisher diffusion coefficient on the real line equals
`Real.sqrt (γ * x * (1 - x))` on the closed unit interval and is zero elsewhere. -/
def wrightFisherScalarDiffusionCoeff (γ : ℝ) : NNReal → ℝ → ℝ :=
  fun _ x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.sqrt (γ * x * (1 - x)) else 0

/-- Evaluating the Wright--Fisher scalar diffusion coefficient unfolds the defining truncation to
the unit interval. -/
theorem wrightFisherScalarDiffusionCoeff_apply
    (γ : ℝ) (t : NNReal) (x : ℝ) :
    wrightFisherScalarDiffusionCoeff γ t x =
      if x ∈ Set.Icc (0 : ℝ) 1 then Real.sqrt (γ * x * (1 - x)) else 0 := by
  simp [wrightFisherScalarDiffusionCoeff]

/-- Outside `[0,1]`, the Wright--Fisher scalar diffusion coefficient vanishes. -/
theorem wrightFisherScalarDiffusionCoeff_eq_zero_of_not_mem_unitInterval
    (γ : ℝ) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) (t : NNReal) :
    wrightFisherScalarDiffusionCoeff γ t x = 0 := by
  simp [wrightFisherScalarDiffusionCoeff, hx]

variable {N : ℕ}

/-- The time-independent diffusion coefficient of the interacting Wright–Fisher model is
diagonal, with entry `Real.sqrt (γ * max (x i) 0 * max (1 - x i) 0)` at coordinate `i`
for any real parameter `γ`. -/
def wrightFisherDiffusionMatrix (γ : ℝ) :
    NNReal → (Fin N → ℝ) → Fin N → Fin N → ℝ :=
  fun _ x ↦ Matrix.diagonal fun i ↦ Real.sqrt (γ * max (x i) 0 * max (1 - x i) 0)

/-- The time-independent migration drift at coordinate `i` is
`∑ j, r i j * (x j - x i)` for arbitrary real weights `r`. -/
def wrightFisherMigrationDrift (r : Fin N → Fin N → ℝ) :
    NNReal → (Fin N → ℝ) → Fin N → ℝ :=
  fun _ x i ↦ ∑ j, r i j * (x j - x i)

/-- The polynomial duality observable of the interacting Wright–Fisher model is the
complex-valued coordinatewise monomial `∏ i, (x i : ℂ) ^ (φ i)`. -/
def wrightFisherDualityMonomial (x : Fin N → ℝ) (φ : Fin N → ℕ) : ℂ :=
  ∏ i, (x i : ℂ) ^ (φ i)

/-- The migration drift vanishes on constant configurations because every coordinate
difference is zero. -/
theorem wrightFisherMigrationDrift_const
    (r : Fin N → Fin N → ℝ) (c : ℝ) (t : NNReal) (i : Fin N) :
    wrightFisherMigrationDrift r t (fun _ ↦ c) i = 0 := by
  simp [wrightFisherMigrationDrift]

/-- The duality observable evaluates to the product of the complexified coordinates
of `x` raised to the respective natural exponents `φ i`. -/
theorem wrightFisherDualityMonomial_apply (x : Fin N → ℝ) (φ : Fin N → ℕ) :
    wrightFisherDualityMonomial x φ = ∏ i, (x i : ℂ) ^ (φ i) := by
  rfl

end ProbabilityTheory
