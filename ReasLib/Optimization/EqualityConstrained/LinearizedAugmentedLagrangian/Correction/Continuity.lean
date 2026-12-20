/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FunProp

/-!
# Continuity of the LALM correction

The linear independence constraint qualification makes the continuous Gram operator
invertible at each point of the regularity region. At a regular trial point its
inverse gives the same correction as the algebraically chosen Gram inverse.

Continuity of the derivative and of operator inversion gives continuity of both the
correction and the corrected next point on the domain where the base point and
trial point lie in the regularity region.
-/

public section

namespace LALM.Correction

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The constraint gradient's Gram endomorphism, as a continuous linear map on
the constraint space. -/
@[expose] noncomputable def gramOperator
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.adjoint
    (EqualityConstrained.constraintGradient c z)).comp
      (EqualityConstrained.constraintGradient c z)

/-- The underlying linear map of the continuous Gram operator is the algebraic
Gram endomorphism of the constraint gradient. -/
theorem gramOperator_toLinearMap
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    (gramOperator c z).toLinearMap = gram c z := by
  -- Both spellings are the adjoint of the constraint gradient composed with it.
  rfl

/-- LICQ makes the continuous Gram operator invertible at each point of the
regularity region. -/
private lemma gramOperator_isInvertible
    (h : EqualityConstrained.Regularity f c)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ h.region) :
    (gramOperator c z).IsInvertible := by
  -- Injectivity follows from the existing linear-map Gram argument.
  have hinjective : Function.Injective (gramOperator c z) := by
    intro p q hpq
    have hgramInjective : Function.Injective (gram c z) := by
      rw [gram_def, ← ContinuousLinearMap.adjoint_toLinearMap]
      simpa only [LinearMap.coe_comp, Function.comp_apply] using
        (LinearMap.adjoint_comp_self_injective_iff
          (EqualityConstrained.constraintGradient c z).toLinearMap).mpr
            (h.constraintGradientInjective z hz)
    exact hgramInjective hpq
  -- Finite dimensionality upgrades the operator to a continuous equivalence.
  have hsurjective : Function.Surjective (gramOperator c z).toLinearMap :=
    LinearMap.surjective_of_injective (f := (gramOperator c z).toLinearMap) hinjective
  let gramEquiv : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    LinearEquiv.ofBijective (gramOperator c z).toLinearMap
      ⟨hinjective, hsurjective⟩
  refine ⟨gramEquiv.toContinuousLinearEquiv, ?_⟩
  ext p
  rfl

/-- The correction obtained by applying the inverse continuous Gram operator
to the residual and mapping it back along the negative constraint gradient. -/
private noncomputable def regularStep
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -EqualityConstrained.constraintGradient c (trialPoint x p)
    ((gramOperator c (trialPoint x p)).inverse (residual c x p))

/-- At a regular trial point, the correction using continuous-map inversion
agrees with the correction using the chosen linear Gram inverse. -/
private lemma regularStep_eq_step
    (h : EqualityConstrained.Regularity f c)
    (x p : EuclideanSpace ℝ (Fin n))
    (hz : trialPoint x p ∈ h.region) :
    regularStep c x p = step c x p := by
  have hinverse :
      (gramOperator c (trialPoint x p)).inverse (residual c x p) =
        gramInverse c (trialPoint x p) (residual c x p) := by
    -- The existing right-inverse equation uniquely identifies the continuous inverse.
    apply ((gramOperator_isInvertible h (trialPoint x p) hz).inverse_apply_eq).2
    simpa only [gramOperator, gram_def, ContinuousLinearMap.comp_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
        (comp_gramInverse h (trialPoint x p) hz (residual c x p)).symm
  -- Substitute the uniquely identified inverse into the two correction formulas.
  rw [regularStep, step_def, hinverse]

/-- Pairs of a point and a step whose current and trial points both lie in the
regularity region. -/
@[expose] def stepRegularityDomain (h : EqualityConstrained.Regularity f c) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ h.region ∧ trialPoint z.1 z.2 ∈ h.region}

/-- Membership in the corrected transition domain
is exactly regularity of the current and trial points. -/
theorem mem_stepRegularityDomain_iff
    (h : EqualityConstrained.Regularity f c)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    z ∈ stepRegularityDomain h ↔
      z.1 ∈ h.region ∧ trialPoint z.1 z.2 ∈ h.region := Iff.rfl

/-- The correction varies continuously while its
current and trial points remain in the regularity region. -/
theorem continuousOn_step (h : EqualityConstrained.Regularity f c) :
    ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        step c z.1 z.2)
      (stepRegularityDomain h) := by
  have htrial : Continuous
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        trialPoint z.1 z.2) := by
    -- Keep the pointwise lambda spelling expected by the correction formulas.
    unfold trialPoint
    fun_prop
  have hregular : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        regularStep c z.1 z.2)
      (stepRegularityDomain h) := by
    intro z hz
    have hConstraintCurrent : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          c y.1) z :=
      (h.continuousAt_constraint hz.1).comp continuous_fst.continuousAt
    have hConstraintTrial : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          c (trialPoint y.1 y.2)) z :=
      (h.continuousAt_constraint hz.2).comp'
        (f := fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          trialPoint y.1 y.2) htrial.continuousAt
    have hConstraintFDerivCurrent : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ c y.1) z :=
      (h.continuousOn_constraintFDeriv.continuousAt
        (h.isOpen_region.mem_nhds hz.1)).comp continuous_fst.continuousAt
    have hConstraintGradientTrial : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          EqualityConstrained.constraintGradient c (trialPoint y.1 y.2)) z :=
      (h.continuousAt_constraintGradient hz.2).comp'
        (f := fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          trialPoint y.1 y.2) htrial.continuousAt
    have hAdjointTrial : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ContinuousLinearMap.adjoint
            (EqualityConstrained.constraintGradient c (trialPoint y.1 y.2))) z :=
      ContinuousLinearMap.adjoint.continuous.continuousAt.comp
        hConstraintGradientTrial
    have hGramTrial : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          gramOperator c (trialPoint y.1 y.2)) z := by
      unfold gramOperator
      exact hAdjointTrial.clm_comp hConstraintGradientTrial
    have hResidual : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          residual c y.1 y.2) z := by
      simp only [residual_def]
      exact (hConstraintTrial.sub hConstraintCurrent).sub
        (hConstraintFDerivCurrent.clm_apply continuous_snd.continuousAt)
    have hinverseAt : ContinuousAt ContinuousLinearMap.inverse
        (gramOperator c (trialPoint z.1 z.2)) :=
      ((gramOperator_isInvertible h (trialPoint z.1 z.2) hz.2
        |>.contDiffAt_map_inverse (n := 0)).continuousAt)
    have hinversePair : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (gramOperator c (trialPoint y.1 y.2)).inverse) z :=
      hinverseAt.comp'
        (f := fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          gramOperator c (trialPoint y.1 y.2)) hGramTrial
    have hregularAt : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          regularStep c y.1 y.2) z := by
      -- Apply the inverse to the residual, then the constraint gradient to that result.
      unfold regularStep
      exact (hConstraintGradientTrial.clm_apply
        (hinversePair.clm_apply hResidual)).neg
    exact hregularAt.continuousWithinAt
  -- The two formulas agree pointwise on the regularity domain.
  exact hregular.congr fun z hz ↦ (regularStep_eq_step h z.1 z.2 hz.2).symm

/-- The corrected next point varies continuously
while its current and trial points remain in the regularity region. -/
theorem continuousOn_nextPoint (h : EqualityConstrained.Regularity f c) :
    ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        nextPoint c z.1 z.2)
      (stepRegularityDomain h) := by
  have htrial : Continuous
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        trialPoint z.1 z.2) := by
    -- Keep the pointwise lambda spelling expected by `nextPoint`.
    unfold trialPoint
    fun_prop
  -- Add the globally continuous trial point to the localized correction.
  intro z hz
  unfold nextPoint
  have hpointwise :
      (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        trialPoint y.1 y.2 + step c y.1 y.2) =
      (fun y ↦ trialPoint y.1 y.2) + (fun y ↦ step c y.1 y.2) := by
    funext y
    rfl
  rw [hpointwise]
  exact htrial.continuousAt.continuousWithinAt.add
    ((continuousOn_step h) z hz)

end LALM.Correction

end
