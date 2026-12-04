module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseParameters

/-!
# Positive penalty and proximal parameters for stochastic LALM

`PositivePenaltyParameters` supplies the two positive coefficients needed to
define a stochastic NR-LALM run. A pair of positive reals supplies the
penalty and proximal coefficients in that order. An initialized LALM
parameter certificate supplies the same interface through its existing
penalty and proximal fields.
-/

public section

open scoped NNReal

namespace LALM

/-- The part of an algorithmic parameter configuration needed to define a
stochastic NR-LALM run: positive penalty and proximal coefficients. -/
class PositivePenaltyParameters (Param : Type*) where
  /-- The fixed penalty coefficient. -/
  penalty : Param → ℝ
  /-- The fixed proximal coefficient. -/
  proximal : Param → ℝ
  /-- The penalty coefficient is positive. -/
  rho_pos (params : Param) : 0 < penalty params
  /-- The proximal coefficient is positive. -/
  beta_pos (params : Param) : 0 < proximal params

/-- A pair of strictly positive reals gives the penalty and proximal coefficients in order. -/
instance PositivePenaltyParameters.positivePair :
    PositivePenaltyParameters ({r : ℝ // 0 < r} × {r : ℝ // 0 < r}) where
  penalty params := params.1.val
  proximal params := params.2.val
  rho_pos params := params.1.property
  beta_pos params := params.2.property

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- An initialized parameter certificate supplies its positive penalty and proximal coefficients. -/
@[expose] noncomputable def Parameters.positivePenaltyParameters
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    {h : EqualityConstrained.Regularity f c} :
    PositivePenaltyParameters (Parameters h x₀ multiplier₀) where
  penalty params := (params.toAdmissibleParameters.rho : ℝ)
  proximal params := (params.toAdmissibleParameters.beta : ℝ)
  rho_pos params := params.spec.1.2.2.1
  beta_pos params := params.spec.1.2.1

namespace Base

/-- The positive-parameter interface reads the original penalty field from an
initialized parameter certificate. -/
@[simp] theorem positivePenaltyParameters_rho
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    {h : EqualityConstrained.Regularity f c}
    (params : _root_.LALM.Parameters h x₀ multiplier₀) :
    @PositivePenaltyParameters.penalty _ _root_.LALM.Parameters.positivePenaltyParameters params =
      (params.toAdmissibleParameters.rho : ℝ) := rfl

/-- The positive-parameter interface reads the original proximal field from an
initialized parameter certificate. -/
@[simp] theorem positivePenaltyParameters_beta
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {multiplier₀ : EuclideanSpace ℝ (Fin m)}
    {h : EqualityConstrained.Regularity f c}
    (params : _root_.LALM.Parameters h x₀ multiplier₀) :
    @PositivePenaltyParameters.proximal _ _root_.LALM.Parameters.positivePenaltyParameters params =
      (params.toAdmissibleParameters.beta : ℝ) := rfl

end Base

end LALM

end
