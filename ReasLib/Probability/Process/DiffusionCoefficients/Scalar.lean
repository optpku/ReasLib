/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Probability.Process.DiffusionCoefficients

/-!
# Scalar drift and diffusion coefficients

Scalar states and time-dependent drift and diffusion coefficients embed
into the coefficient spaces indexed by `Fin 1`. Evaluating the unique
coordinate recovers the original scalar formula. A nonnegative time shift
preserves a uniform spatial Lipschitz bound for the drift and a uniform
spatial Hölder bound for the diffusion.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 26.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-- The one-dimensional real SDE state space, with coordinates indexed by `Fin 1`. -/
abbrev OneDimensionalSDEState := StroockVaradhanState 1

/-- Embed a real scalar as a state whose unique coordinate has that value. -/
abbrev oneDimensionalState (x : ℝ) : OneDimensionalSDEState :=
  fun _ ↦ x

/-- Evaluating `oneDimensionalState x` at its unique coordinate recovers the scalar `x`. -/
theorem oneDimensionalState_apply (x : ℝ) (i : Fin 1) :
    oneDimensionalState x i = x :=
  rfl

/-- Lift a scalar drift coefficient by evaluating it at the state's unique coordinate. -/
abbrev oneDimensionalDrift (b : NNReal → ℝ → ℝ) : StroockVaradhanDriftCoeff 1 :=
  fun t x _ ↦ b t (x 0)

/-- Evaluating the lifted one-dimensional drift recovers the original scalar coefficient. -/
theorem oneDimensionalDrift_apply
    (b : NNReal → ℝ → ℝ) (t : NNReal) (x : StroockVaradhanState 1) (i : Fin 1) :
    oneDimensionalDrift b t x i = b t (x 0) :=
  rfl

/-- Lift a scalar diffusion coefficient to one state coordinate and one driver coordinate
by evaluating it at the state's unique coordinate. -/
abbrev oneDimensionalDiffusion (σ : NNReal → ℝ → ℝ) : SDEDiffusionCoeff 1 1 :=
  fun t x _ _ ↦ σ t (x 0)

/-- Evaluating the lifted one-dimensional diffusion recovers the original scalar coefficient. -/
theorem oneDimensionalDiffusion_apply
    (σ : NNReal → ℝ → ℝ) (t : NNReal) (x : StroockVaradhanState 1) (i j : Fin 1) :
    oneDimensionalDiffusion σ t x i j = σ t (x 0) :=
  rfl

/-- A one-dimensional state is recovered by embedding its coordinate at zero. -/
theorem state_eq_oneDimensionalState (x : StroockVaradhanState 1) :
    x = oneDimensionalState (x 0) := by
  funext i
  exact congrArg x (Subsingleton.elim i (0 : Fin 1))

/-- A nonnegative time shift preserves the uniform spatial Lipschitz estimate for a scalar
drift coefficient with the same constant `K`. -/
theorem oneDimensionalShiftedDrift_lipschitz
    {b : NNReal → ℝ → ℝ} {K : ℝ}
    (hb_lipschitz :
      ∀ t : NNReal, ∀ x x' : ℝ, |b t x - b t x'| ≤ K * |x - x'|)
    (s : NNReal) :
    ∀ t : NNReal, ∀ x x' : ℝ, |b (s + t) x - b (s + t) x'| ≤ K * |x - x'| := by
  intro t x x'
  exact hb_lipschitz (s + t) x x'

/-- A nonnegative time shift preserves the uniform spatial Hölder estimate for a scalar
diffusion coefficient with the same exponent `α`. -/
theorem oneDimensionalShiftedDiffusion_holder
    {σ : NNReal → ℝ → ℝ} {α : ℝ}
    (hσ_holder :
      ∀ t : NNReal, ∀ x x' : ℝ, |σ t x - σ t x'| ≤ Real.rpow (|x - x'|) α)
    (s : NNReal) :
    ∀ t : NNReal, ∀ x x' : ℝ, |σ (s + t) x - σ (s + t) x'| ≤ Real.rpow (|x - x'|) α := by
  intro t x x'
  exact hσ_holder (s + t) x x'

end ProbabilityTheory
