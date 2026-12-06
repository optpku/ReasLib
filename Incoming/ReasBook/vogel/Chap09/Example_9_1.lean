/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.PoissonGaussian
public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Optimization.Applications.Tikhonov
public import ReasLib.Optimization.Applications.Tikhonov.LeastSquares
public import ReasLib.Probability.Likelihood.Poisson.ShiftedMinimizer
public import ReasLib.Probability.PoissonLikelihood

/-!
# Poisson–Gaussian inverse reconstruction

The checks record the mixed observation model, the least-squares objective and its
reconstruction, and the shifted likelihood with its differential and minimization laws.
-/

public section

open scoped BigOperators InnerProduct Matrix NNReal

section DataModel

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ]
  (K : Matrix (Fin n) (Fin n) ℝ) (fTrue : EuclideanSpace ℝ (Fin n))
  (rate : Fin n → ℝ≥0) (σ2 : ℝ≥0) (d : Ω → EuclideanSpace ℝ (Fin n))

/- vogel | Chap09.Example_9_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap09.Example_9_1
Example 9.1-extra-1 (0). The mixed data model (9.1) requires independent
coordinates with Poisson–Gaussian marginal laws whose nonnegative rates
realize the corresponding coordinates of `K fTrue`.
-/
#check (_root_.PoissonInverse.HasPoissonGaussianDataModel (m := Fin n) (n := Fin n) μ :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → (Fin n → ℝ≥0) →
    ℝ≥0 → (Ω → EuclideanSpace ℝ (Fin n)) → Prop)

#check (_root_.PoissonInverse.hasPoissonGaussianDataModel_iff
    (μ := μ) (K := K) (fTrue := fTrue) (rate := rate) (σ2 := σ2) (d := d) :
  PoissonInverse.HasPoissonGaussianDataModel μ K fTrue rate σ2 d ↔
    (∀ i : Fin n, (rate i : ℝ) = Matrix.toEuclideanLin K fTrue i) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ d ω i) μ ∧
        ∀ i : Fin n,
          ProbabilityTheory.HasLaw (fun ω ↦ d ω i) (Blur2D.pixelNoiseLaw (rate i) σ2) μ)

end DataModel

section LeastSquares

variable (n : ℕ)

/- Example 9.1-extra-1 (1). The objective (9.2) uses the continuous linear
map induced by the matrix and takes half the identity as penalty operator. -/
#check (_root_.Matrix.regularizedLeastSquaresObjective_apply (m := Fin n) (n := Fin n) :
  ∀ (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n)),
    ContinuousLinearMap.tikhonovFunctional
      K.toEuclideanLin.toContinuousLinearMap
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      d α f =
      ‖Matrix.toEuclideanLin K f - d‖ ^ 2 / 2 + (α / 2) * ‖f‖ ^ 2)

/- Example 9.1-extra-1 (2). The inverse formula after (9.2) uses the total
matrix inverse. At positive α it gives an unconstrained minimizer. The matrix
objective in the minimality theorem is twice the objective in (9.2), so the
two objectives have the same minimizers. -/
#check (_root_.Tikhonov.reconstruction_eq (m := Fin n) (n := Fin n) :
  ∀ (K : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (d : EuclideanSpace ℝ (Fin n)),
    Tikhonov.reconstruction K α d =
      Matrix.toEuclideanLin ((Kᵀ * K + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Kᵀ) d)

#check (_root_.Tikhonov.reconstruction_isMinimizer (m := Fin n) (n := Fin n) :
  ∀ (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    0 < α → Matrix.IsTikhonovMinimizer K d α (Tikhonov.reconstruction K α d))

variable (K : Matrix (Fin n) (Fin n) ℝ)

/- Example 9.1-extra-1 (3). The nonnegative least-squares problem (9.3)
specializes the residual-form equivalence to the coordinatewise orthant. -/
#check (_root_.Matrix.isTikhonovMinimizer_half_id_iff K (dual_problem_feasible_set n) :
  ∀ (d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n)),
    ContinuousLinearMap.IsTikhonovMinimizer
      K.toEuclideanLin.toContinuousLinearMap
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (dual_problem_feasible_set n) d α f ↔
      f ∈ dual_problem_feasible_set n ∧
        IsMinOn
          (fun g : EuclideanSpace ℝ (Fin n) ↦
            ‖Matrix.toEuclideanLin K g - d‖ ^ 2 / 2 + (α / 2) * ‖g‖ ^ 2)
          (dual_problem_feasible_set n) f)

/- The least-squares objective is the affine quadratic with matrix
`Kᵀ * K + α I`, linear term `-Kᵀ d` and constant `‖d‖² / 2`.
The apply check above gives its explicit residual form. -/
#check (_root_.Matrix.regularizedLeastSquaresObjective_eq_quadraticAffine K :
  ∀ (d : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    K.regularizedLeastSquaresObjective d α =
      quadraticObjective (K.transpose * K + α • (1 : Matrix (Fin n) (Fin n) ℝ))
        (-K.transpose.toEuclideanLin d) (‖d‖ ^ 2 / 2))

/- The shifted Gramian is positive definite for positive regularization. -/
#check (_root_.Matrix.posDef_transpose_mul_self_add_smul_one K :
  ∀ (α : ℝ), 0 < α → (K.transpose * K + α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)

end LeastSquares

/- Example 9.1-extra-1 (4). For positive α the nonnegative least-squares
problem (9.3) admits a unique Tikhonov minimizer. -/
#check (_root_.Matrix.existsUnique_tikhonovMinimizer_nonnegative :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hα : 0 < α),
    ∃! f : EuclideanSpace ℝ (Fin n),
      ContinuousLinearMap.IsTikhonovMinimizer
        K.toEuclideanLin.toContinuousLinearMap
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (dual_problem_feasible_set n) d α f)

/- vogel | Chap09.Example_9_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap09.Example_9_1.Objectives
Example 9.1-extra-1 (5). The shifted likelihood functional (9.5) uses clipped data and adds the variance
shift to each predicted coordinate before summing.
-/
#check (_root_.PoissonInverse.coordinateShiftedObjective_apply :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)),
    PoissonInverse.coordinateShiftedObjective n K d σ2 α f =
      (∑ i : Fin n, (Matrix.toEuclideanLin K f i + σ2)) -
        (∑ i : Fin n, (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2)) +
          (α / 2) * ‖f‖ ^ 2)

#check (_root_.PoissonInverse.coordinateShiftedObjective :
  (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →
    ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.PoissonInverse.shiftedHessianDiagonal :
  (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →
    ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

/- Example 9.1-extra-1 (8). The curvature matrix D(f) in (9.8) has shifted clipped data divided by
   squared shifted predictions on the diagonal and zero off the diagonal. -/
#check (_root_.PoissonInverse.shiftedHessianDiagonal_apply :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 : ℝ) (f : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
    PoissonInverse.shiftedHessianDiagonal n K d σ2 f i j =
      if i = j then
        (max (d i) 0 + σ2) / (Matrix.toEuclideanLin K f i + σ2) ^ 2
      else 0)

/- The directional Fréchet derivative at positive shifted predictions. -/
#check (_root_.PoissonInverse.fderiv_coordinateShiftedObjective_apply :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f h : EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) →
    fderiv ℝ (PoissonInverse.coordinateShiftedObjective n K d σ2 α) f h =
      (∑ i : Fin n,
        ((Matrix.toEuclideanLin K f i - max (d i) 0) /
            (Matrix.toEuclideanLin K f i + σ2)) *
          Matrix.toEuclideanLin K h i) +
      α * inner ℝ f h)

/- The gradient formula (9.6) at positive shifted predictions. -/
#check (_root_.PoissonInverse.gradient_coordinateShiftedObjective :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) →
    gradient (PoissonInverse.coordinateShiftedObjective n K d σ2 α) f =
      Matrix.toEuclideanLin K.transpose
        (WithLp.toLp 2
          (fun i ↦
            (Matrix.toEuclideanLin K f i - max (d i) 0) /
              (Matrix.toEuclideanLin K f i + σ2))) +
        α • f)

/- The Hessian action (9.7) at positive shifted predictions. -/
#check (_root_.PoissonInverse.hessian_coordinateShiftedObjective_apply :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f h : EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) →
    hessian (PoissonInverse.coordinateShiftedObjective n K d σ2 α) f h =
      Matrix.toEuclideanLin
        (K.transpose * PoissonInverse.shiftedHessianDiagonal n K d σ2 f * K +
          α • (1 : Matrix (Fin n) (Fin n) ℝ)) h)

/- The scalar shifted Poisson term is minimized at its positive weight and
is convex on the positive ray for every nonnegative weight. -/
#check (_root_.PoissonLikelihood.coordinateObjective_le_of_pos :
  ∀ {a b : ℝ}, 0 < a → 0 < b → a - a * Real.log a ≤ b - a * Real.log b)

#check (_root_.PoissonLikelihood.convexOn_coordinateObjective :
  ∀ {a : ℝ}, 0 ≤ a → ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x - a * Real.log x))

section LikelihoodContinuity

variable (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)

/- The likelihood is continuous on the nonnegative orthant when all
shifted predictions there are positive. -/
#check (_root_.PoissonInverse.continuousOn_coordinateShiftedObjective n K d σ2 α
    (dual_problem_feasible_set n) :
  (∀ f : EuclideanSpace ℝ (Fin n), f ∈ dual_problem_feasible_set n →
    ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) →
  ContinuousOn (PoissonInverse.coordinateShiftedObjective n K d σ2 α)
    (dual_problem_feasible_set n))

end LikelihoodContinuity

/- The likelihood is strictly convex on the orthant when shifted predictions
are positive there and the regularization weight is positive. -/
#check (_root_.PoissonInverse.strictConvexOn_coordinateShiftedObjective_nonnegative :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (hα : 0 < α)
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ dual_problem_feasible_set n →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2),
    StrictConvexOn ℝ (dual_problem_feasible_set n)
      (PoissonInverse.coordinateShiftedObjective n K d σ2 α))

/- On the orthant the likelihood is bounded below by a constant from the
scalar log terms plus the quadratic penalty. -/
#check (_root_.PoissonInverse.coordinateShiftedObjective_lowerBound_nonnegative :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ dual_problem_feasible_set n →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2),
    ∀ f : EuclideanSpace ℝ (Fin n),
      f ∈ dual_problem_feasible_set n →
        (∑ i : Fin n,
          ((max (d i) 0 + σ2) - (max (d i) 0 + σ2) * Real.log (max (d i) 0 + σ2))) +
          (α / 2) * ‖f‖ ^ 2 ≤
          PoissonInverse.coordinateShiftedObjective n K d σ2 α f)

/- Example 9.1-extra-1 (9). The nonnegative likelihood problem (9.4)–(9.5)
has a unique minimizer for positive α when every feasible shifted prediction
lies in the positive log domain. -/
#check (_root_.PoissonInverse.existsUnique_isMinOn_coordinateShiftedObjective_nonnegative :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (hα : 0 < α)
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ dual_problem_feasible_set n →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2),
    ∃! f : EuclideanSpace ℝ (Fin n),
      f ∈ dual_problem_feasible_set n ∧
        IsMinOn (PoissonInverse.coordinateShiftedObjective n K d σ2 α)
          (dual_problem_feasible_set n) f)
