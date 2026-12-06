/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Chenyi Li, Wanli Ma, Zichen Wang, Yifan Bai
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Matrix.CenteredQuadratic
public import ReasLib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Calculus.Gradient.CriticalPoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Displacements and objective gaps for quadratics

The displacement from the total inverse candidate is defined for every real
square matrix. For a positive definite matrix, the candidate is stationary and
minimizes the quadratic. The matrix energy norm of the displacement measures
the approximation error.

For a quadratic objective with positive definite Hessian `G`, the objective
gap at `x` equals one half of the quadratic form of `G` on the displacement
from a minimizer. The gradient is `G` applied to that displacement, so the
same gap equals one half of the quadratic form of `G⁻¹` on the gradient.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

namespace Matrix.QuadraticError

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The displacement of `f` from the total inverse candidate `A.quadraticMinimizer b`.
If `A` is positive definite, the candidate solves `A x = -b` and minimizes the affine
quadratic with matrix `A` and linear coefficient `b`. -/
@[expose] def displacement (A : Matrix ι ι ℝ) (b f : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  f - A.quadraticMinimizer b

/-- For positive definite `A`, the `A`-energy norm of the displacement of `f` from
the quadratic minimizer with linear coefficient `b`. -/
@[expose] def energyNorm (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (hA : A.PosDef)
    (f : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.energyNorm A hA (displacement A b f)

/-- The displacement from the total inverse candidate is `f - A.quadraticMinimizer b`. -/
theorem displacement_eq_sub (A : Matrix ι ι ℝ) (b f : EuclideanSpace ℝ ι) :
    displacement A b f = f - A.quadraticMinimizer b :=
  rfl

/-- For positive definite `A`, the quadratic error norm is the matrix energy norm
applied to the displacement from the minimizer. -/
theorem energyNorm_eq (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (hA : A.PosDef)
    (f : EuclideanSpace ℝ ι) :
    energyNorm A b hA f = Matrix.energyNorm A hA (displacement A b f) :=
  rfl

/-- The objective gap `quadraticObjective G b c x - quadraticObjective G b c xStar`. -/
@[expose] def gap
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (xStar x : EuclideanSpace ℝ ι) : ℝ :=
  quadraticObjective G b c x - quadraticObjective G b c xStar

/-- The displacement energy `(1 / 2) * (x - xStar)ᵀ G (x - xStar)` relative to `xStar`. -/
@[expose] def energy (G : Matrix ι ι ℝ) (xStar x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (x - xStar) (Matrix.toEuclideanLin G (x - xStar))

/-- At a minimizer of the quadratic objective, the
suboptimality gap is exactly the centered quadratic energy. -/
theorem gap_eq_energy_of_minimizer
    {G : Matrix ι ι ℝ} {b xStar x : EuclideanSpace ℝ ι} {c : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef) :
    gap G b c xStar x = energy G xStar x := by
  have hGsymm := Matrix.isHermitian_iff_isSymm.mp hGpos.isHermitian
  have hDiff : DifferentiableAt ℝ (quadraticObjective G b c) xStar :=
    (hasGradientAt_quadraticObjective G b c hGsymm xStar).differentiableAt
  -- First-order optimality at the minimizer kills the linear term in the quadratic expansion.
  have hGradZero : gradient (quadraticObjective G b c) xStar = 0 := by
    exact gradient_eq_zero_of_isLocalMinOn
      Set.univ (quadraticObjective G b c) xStar isOpen_univ (by simp) hDiff hMin.localize
  -- Expand around `xStar`; the remaining quadratic remainder is exactly the energy.
  have hExpand :
      quadraticObjective G b c x =
        quadraticObjective G b c xStar +
          dotProduct ((gradient (quadraticObjective G b c) xStar : EuclideanSpace ℝ ι)) (x - xStar) +
            (1 / 2 : ℝ) * dotProduct (x - xStar) (Matrix.toEuclideanLin G (x - xStar)) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, Matrix.toEuclideanLin_apply] using
      quadraticObjective_eq_at_reference_add_gradient_displacement G b c hGsymm xStar (x - xStar)
  unfold gap energy
  rw [hExpand]
  simp [hGradZero, add_assoc, add_left_comm, add_comm]

/-- At a quadratic minimizer, the gradient at `x`
is the Hessian applied to the displacement `x - xStar`. -/
theorem gradient_eq_displacement_of_minimizer
    {G : Matrix ι ι ℝ} {b xStar x g : EuclideanSpace ℝ ι} {c : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) g x) :
    g = Matrix.toEuclideanLin G (x - xStar) := by
  have hGsymm := Matrix.isHermitian_iff_isSymm.mp hGpos.isHermitian
  have hDiff : DifferentiableAt ℝ (quadraticObjective G b c) xStar :=
    (hasGradientAt_quadraticObjective G b c hGsymm xStar).differentiableAt
  -- First-order optimality makes the gradient vanish at the minimizer.
  have hGradZero : gradient (quadraticObjective G b c) xStar = 0 := by
    exact gradient_eq_zero_of_isLocalMinOn
      Set.univ (quadraticObjective G b c) xStar isOpen_univ (by simp) hDiff hMin.localize
  have hAtStar :
      Matrix.toEuclideanLin G xStar + b = 0 := by
    simpa [gradient_quadraticObjective G b c hGsymm xStar] using hGradZero
  have hb :
      b = -Matrix.toEuclideanLin G xStar := by
    exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hAtStar)
  -- Rewrite the current gradient by subtracting the vanishing minimizer gradient.
  calc
    g = gradient (quadraticObjective G b c) x := hGrad.gradient.symm
    _ = Matrix.toEuclideanLin G x + b := by
      rw [gradient_quadraticObjective G b c hGsymm x]
    _ = Matrix.toEuclideanLin G x - Matrix.toEuclideanLin G xStar := by
      rw [hb]
      abel
    _ = Matrix.toEuclideanLin G (x - xStar) := by
      simp [sub_eq_add_neg]

/-- At a minimizer of the quadratic objective, the current
suboptimality gap equals `(1 / 2) * gkᵀ G⁻¹ gk` for the gradient `gk` at `xk`. -/
theorem gap_eq_half_inverse_gradient_form
    {G : Matrix ι ι ℝ} {b xStar xk gk : EuclideanSpace ℝ ι} {c : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk) :
    gap G b c xStar xk =
      (1 / 2 : ℝ) * dotProduct gk (Matrix.toEuclideanLin G⁻¹ gk) := by
  rw [gap_eq_energy_of_minimizer hMin hGpos,
    gradient_eq_displacement_of_minimizer hMin hGpos hGrad]
  calc
    energy G xStar xk = quadraticObjective G 0 0 (xk - xStar) := by
      simp [energy, quadraticObjective_apply]
    _ = _ := CenteredQuadratic.objective_eq_half_inverse_gradient_form G hGpos (xk - xStar)

end

end Matrix.QuadraticError
