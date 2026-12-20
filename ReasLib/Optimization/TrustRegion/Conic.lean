/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conic trust-region models

A conic trust-region model divides its linear and quadratic terms by an
affine denominator and by its square, respectively. Admissible steps satisfy
the scaled norm bound and have positive denominator. A certified collinear
scaling maps parameters with positive denominator onto the admissible steps
and identifies the conic model with a quadratic objective in the parameters.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- A conic trust-region subproblem on `ℝ^n` records the
step-space model data: the scalar `f = f(x)` at the current approximation `x`, the gradient
`g = ∇ f(x)`, the Hessian approximation `A`, the horizontal vector `a`, the scaling matrix `D`,
and the trust-region radius `Δ` for the model
`ψ(s) = f + (gᵀ s) / (1 - aᵀ s) + (1 / 2) (sᵀ A s) / (1 - aᵀ s)^2`
on steps satisfying `‖D s‖ ≤ Δ` and `0 < 1 - aᵀ s`, with `0 ≤ Δ`. The iterate
`x` is ambient context for the value `f` and gradient `g`. -/
structure ConicTrustRegion (n : ℕ) where
  fAtCenter : ℝ
  gradient : EuclideanSpace ℝ (Fin n)
  hessianApprox : Matrix (Fin n) (Fin n) ℝ
  horizontalVector : EuclideanSpace ℝ (Fin n)
  scalingMatrix : Matrix (Fin n) (Fin n) ℝ
  radius : ℝ
  radius_nonneg : 0 ≤ radius

namespace ConicTrustRegion

/-- Add a constant to the model value while keeping its derivatives and trust region. -/
def addConstant (P : ConicTrustRegion n) (c : ℝ) : ConicTrustRegion n :=
  { P with fAtCenter := c + P.fAtCenter }

/-- The denominator `1 - aᵀ s` in the conic model. -/
def stepDenominator (P : ConicTrustRegion n) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - dotProduct P.horizontalVector s

/-- Expanding `stepDenominator` gives the denominator `1 - aᵀ s`. -/
theorem stepDenominator_eq (P : ConicTrustRegion n) (s : EuclideanSpace ℝ (Fin n)) :
    P.stepDenominator s = 1 - dotProduct P.horizontalVector s :=
  rfl

/-- The weighted trust-region norm `‖D s‖`. -/
def weightedNorm (P : ConicTrustRegion n) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Matrix.toEuclideanLin P.scalingMatrix s‖

/-- Expanding `weightedNorm` gives the quantity `‖D s‖`. -/
theorem weightedNorm_eq (P : ConicTrustRegion n) (s : EuclideanSpace ℝ (Fin n)) :
    P.weightedNorm s = ‖Matrix.toEuclideanLin P.scalingMatrix s‖ :=
  rfl

/-- The trust-region constraint set `‖D s‖ ≤ Δ`. -/
def trustRegionSet (P : ConicTrustRegion n) : Set (EuclideanSpace ℝ (Fin n)) :=
  { s | P.weightedNorm s ≤ P.radius }

/-- Membership in `trustRegionSet` is exactly the inequality `‖D s‖ ≤ Δ`. -/
theorem mem_trustRegionSet_iff (P : ConicTrustRegion n) (s : EuclideanSpace ℝ (Fin n)) :
    s ∈ P.trustRegionSet ↔ P.weightedNorm s ≤ P.radius :=
  Iff.rfl

/-- The admissible set of the conic model consists of trust-region steps with positive
denominator `1 - aᵀ s`. -/
def admissibleSet (P : ConicTrustRegion n) : Set (EuclideanSpace ℝ (Fin n)) :=
  { s | s ∈ P.trustRegionSet ∧ 0 < P.stepDenominator s }

/-- Membership in `admissibleSet` is the trust-region constraint together with the side
condition `1 - aᵀ s > 0`. -/
theorem mem_admissibleSet_iff (P : ConicTrustRegion n) (s : EuclideanSpace ℝ (Fin n)) :
    s ∈ P.admissibleSet ↔ s ∈ P.trustRegionSet ∧ 0 < P.stepDenominator s :=
  Iff.rfl

/-- The conic trust-region model
`ψ(s) = f + (gᵀ s) / (1 - aᵀ s) + (1 / 2) (sᵀ A s) / (1 - aᵀ s)^2`,
viewed on the admissible domain `P.admissibleSet`. -/
def objective (P : ConicTrustRegion n) (s : P.admissibleSet) : ℝ :=
  P.fAtCenter +
    dotProduct P.gradient s.val / P.stepDenominator s +
      (((1 : ℝ) / 2) * dotProduct s.val (Matrix.toEuclideanLin P.hessianApprox s.val)) /
        (P.stepDenominator s) ^ (2 : ℕ)

/-- Expanding `objective` gives the conic-model formula on admissible steps. -/
theorem objective_eq (P : ConicTrustRegion n) (s : P.admissibleSet) :
    P.objective s =
      P.fAtCenter +
        dotProduct P.gradient s.val / P.stepDenominator s +
          (((1 : ℝ) / 2) * dotProduct s.val (Matrix.toEuclideanLin P.hessianApprox s.val)) /
            (P.stepDenominator s) ^ (2 : ℕ) :=
  rfl

/-- Evaluating `objective` on an admissible point `s` expands to the conic-model
formula. -/
theorem objective_mk_eq (P : ConicTrustRegion n) {s : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ P.admissibleSet) :
    P.objective ⟨s, hs⟩ =
      P.fAtCenter +
        dotProduct P.gradient s / P.stepDenominator s +
          (((1 : ℝ) / 2) * dotProduct s (Matrix.toEuclideanLin P.hessianApprox s)) /
            (P.stepDenominator s) ^ (2 : ℕ) :=
  rfl

/-- Collinear-scaling data `J`, `h`, and `B` for representing a conic trust-region model `P`
in quadratic form. The rewritten step
`s = J w / (1 + hᵀ w)` sends every parameter with `0 < 1 + hᵀ w` into `P.admissibleSet`,
every admissible step of `P` is represented by such a parameter `w`, and the conic objective
agrees with the quadratic objective `f + gᵀ J w + (1 / 2) wᵀ B w`. -/
structure CollinearScaling (P : ConicTrustRegion n) where
  stepMatrix : Matrix (Fin n) (Fin n) ℝ
  horizontalVector : EuclideanSpace ℝ (Fin n)
  quadraticMatrix : Matrix (Fin n) (Fin n) ℝ
  admissible_step (w : EuclideanSpace ℝ (Fin n)) (hw : 0 < 1 + dotProduct horizontalVector w) :
      (((1 + dotProduct horizontalVector w) : ℝ)⁻¹ •
        Matrix.toEuclideanLin stepMatrix w) ∈ P.admissibleSet
  admissible_step_surjective (s : EuclideanSpace ℝ (Fin n)) (hs : s ∈ P.admissibleSet) :
      ∃ w : EuclideanSpace ℝ (Fin n),
        0 < 1 + dotProduct horizontalVector w ∧
          s = (((1 + dotProduct horizontalVector w) : ℝ)⁻¹ •
            Matrix.toEuclideanLin stepMatrix w)
  objective_eq (w : EuclideanSpace ℝ (Fin n)) (hw : 0 < 1 + dotProduct horizontalVector w) :
      P.objective
          ⟨(((1 + dotProduct horizontalVector w) : ℝ)⁻¹ •
              Matrix.toEuclideanLin stepMatrix w), admissible_step w hw⟩ =
        P.fAtCenter + dotProduct P.gradient (Matrix.toEuclideanLin stepMatrix w) +
          ((1 : ℝ) / 2) * dotProduct w (quadraticMatrix.mulVec w)

namespace CollinearScaling

/-- Transport the scaling certificate when the conic and quadratic objectives are shifted
by the same constant. -/
def addConstant {P : ConicTrustRegion n} (R : P.CollinearScaling) (c : ℝ) :
    (P.addConstant c).CollinearScaling where
  stepMatrix := R.stepMatrix
  horizontalVector := R.horizontalVector
  quadraticMatrix := R.quadraticMatrix
  admissible_step := R.admissible_step
  admissible_step_surjective := R.admissible_step_surjective
  objective_eq w hw := by
    simpa only [ConicTrustRegion.objective, ConicTrustRegion.addConstant,
      ConicTrustRegion.stepDenominator, add_assoc] using
      congrArg (fun t : ℝ ↦ c + t) (R.objective_eq w hw)

/-- The denominator `1 + hᵀ w` in the rewritten step formula. -/
def stepDenominator {P : ConicTrustRegion n} (R : P.CollinearScaling)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + dotProduct R.horizontalVector w

/-- Expanding `stepDenominator` gives the denominator `1 + hᵀ w`. -/
theorem stepDenominator_eq {P : ConicTrustRegion n} (R : P.CollinearScaling)
    (w : EuclideanSpace ℝ (Fin n)) :
    R.stepDenominator w = 1 + dotProduct R.horizontalVector w :=
  rfl

/-- The rewritten step `s = J w / (1 + hᵀ w)`. -/
def step {P : ConicTrustRegion n} (R : P.CollinearScaling)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (R.stepDenominator w)⁻¹ • Matrix.toEuclideanLin R.stepMatrix w

/-- Expanding `step` gives the relation `s = J w / (1 + hᵀ w)`. -/
theorem step_eq {P : ConicTrustRegion n} (R : P.CollinearScaling) (w : EuclideanSpace ℝ (Fin n)) :
    R.step w = (R.stepDenominator w)⁻¹ • Matrix.toEuclideanLin R.stepMatrix w :=
  rfl

/-- Positive rewritten denominator forces the rewritten step into the original admissible set. -/
theorem step_mem_admissibleSet_of_pos {P : ConicTrustRegion n}
    (R : P.CollinearScaling) (w : EuclideanSpace ℝ (Fin n)) (hpos : 0 < R.stepDenominator w) :
    R.step w ∈ P.admissibleSet := by
  simpa [step, stepDenominator] using
    R.admissible_step w (by simpa [stepDenominator] using hpos)

/-- Every admissible step of the conic problem is represented by a rewritten parameter `w`
with `0 < 1 + hᵀ w` and `s = J w / (1 + hᵀ w)`. -/
theorem exists_parameter_of_mem_admissibleSet {P : ConicTrustRegion n}
    (R : P.CollinearScaling) (s : EuclideanSpace ℝ (Fin n))
    (hs : s ∈ P.admissibleSet) :
    ∃ w : EuclideanSpace ℝ (Fin n), 0 < R.stepDenominator w ∧ s = R.step w := by
  rcases R.admissible_step_surjective s hs with ⟨w, hw, hstep⟩
  exact ⟨w, by simpa [stepDenominator] using hw, by simpa [step, stepDenominator] using hstep⟩

/-- Positive rewritten denominator forces the rewritten step to satisfy the trust-region bound
`‖D s‖ ≤ Δ`. -/
theorem weightedNorm_le_radius_of_pos {P : ConicTrustRegion n}
    (R : P.CollinearScaling) (w : EuclideanSpace ℝ (Fin n)) (hpos : 0 < R.stepDenominator w) :
    P.weightedNorm (R.step w) ≤ P.radius := by
  have hmem : R.step w ∈ P.admissibleSet := R.step_mem_admissibleSet_of_pos w hpos
  have htrust : R.step w ∈ P.trustRegionSet := (P.mem_admissibleSet_iff (R.step w)).1 hmem |>.1
  exact (P.mem_trustRegionSet_iff (R.step w)).1 htrust

/-- The rewritten quadratic objective `f + gᵀ J w + (1 / 2) wᵀ B w`. -/
def objective {P : ConicTrustRegion n} (R : P.CollinearScaling) (w : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  P.fAtCenter + dotProduct P.gradient (Matrix.toEuclideanLin R.stepMatrix w) +
    ((1 : ℝ) / 2) * dotProduct w (R.quadraticMatrix.mulVec w)

/-- At every parameter `w`, the rewritten objective evaluates to
`f + gᵀ J w + (1 / 2) wᵀ B w`. -/
theorem objective_apply {P : ConicTrustRegion n} (R : P.CollinearScaling)
    (w : EuclideanSpace ℝ (Fin n)) :
    R.objective w =
      P.fAtCenter + dotProduct P.gradient (Matrix.toEuclideanLin R.stepMatrix w) +
        ((1 : ℝ) / 2) * dotProduct w (R.quadraticMatrix.mulVec w) :=
  rfl

/-- The rewritten feasible set consists of the parameters with positive denominator
`1 + hᵀ w > 0`; admissibility of the rewritten step is derived from the certificate
law `admissible_step`. -/
def feasibleSet {P : ConicTrustRegion n} (R : P.CollinearScaling) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { w | 0 < R.stepDenominator w }

/-- Membership in the rewritten feasible set is exactly the positive denominator condition
`1 + hᵀ w > 0`. -/
theorem mem_feasibleSet_iff {P : ConicTrustRegion n} (R : P.CollinearScaling)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ R.feasibleSet ↔ 0 < R.stepDenominator w :=
  Iff.rfl

/-- On points with positive denominator, the rewrite certificate identifies the original conic
objective with the rewritten quadratic objective. -/
theorem objective_eq_of_pos {P : ConicTrustRegion n}
    (R : P.CollinearScaling) (w : EuclideanSpace ℝ (Fin n)) (hpos : 0 < R.stepDenominator w) :
    P.objective ⟨R.step w, R.step_mem_admissibleSet_of_pos w hpos⟩ = R.objective w := by
  simpa [objective, step, stepDenominator] using
    R.objective_eq w (by simpa [stepDenominator] using hpos)

/-- On rewritten feasible points, the conic objective equals the rewritten quadratic
objective. -/
theorem objective_eq_of_mem_feasibleSet {P : ConicTrustRegion n}
    (R : P.CollinearScaling) (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ R.feasibleSet) :
    P.objective ⟨R.step w, R.step_mem_admissibleSet_of_pos w hw⟩ = R.objective w :=
  R.objective_eq_of_pos w hw

/-- A step of the original conic subproblem is admissible exactly when it is represented by a
rewritten feasible point `w` with `s = J w / (1 + hᵀ w)`. -/
theorem reformulatesSubproblem {P : ConicTrustRegion n}
    (R : P.CollinearScaling) (s : EuclideanSpace ℝ (Fin n)) :
    s ∈ P.admissibleSet ↔ ∃ w : EuclideanSpace ℝ (Fin n), w ∈ R.feasibleSet ∧ s = R.step w := by
  constructor
  · intro hs
    rcases R.exists_parameter_of_mem_admissibleSet s hs with ⟨w, hw, hstep⟩
    exact ⟨w, (R.mem_feasibleSet_iff w).2 hw, hstep⟩
  · rintro ⟨w, hw, hstep⟩
    simpa [hstep] using R.step_mem_admissibleSet_of_pos w ((R.mem_feasibleSet_iff w).1 hw)

end CollinearScaling
end ConicTrustRegion
