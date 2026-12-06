/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Likelihood.Poisson.Shifted

/-!
# Shifted Poisson likelihood in Example 9.1

The objective in (9.5) clips the data at zero and shifts each predicted
coordinate by the variance parameter. The gradient (9.6) and Hessian (9.7)
assume strictly positive shifted predictions, and (9.8) gives the curvature diagonal.
-/

public section

noncomputable section

open scoped BigOperators InnerProduct

/- vogel | Chap09.Example_9_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap09.Example_9_1.Objectives
The shifted likelihood functional (9.5) uses clipped data and adds the variance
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

/- The curvature matrix D(f) in (9.8) has shifted clipped data divided by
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

/-- The shifted Poisson likelihood functional (9.5) with clipped data. -/
abbrev example91LikelihoodFunctional (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  PoissonInverse.coordinateShiftedObjective n K d σ2 α

/-- The defining formula for the shifted likelihood functional (9.5). -/
theorem example91LikelihoodFunctional_def (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    example91LikelihoodFunctional n K d σ2 α f =
      (∑ i : Fin n, (Matrix.toEuclideanLin K f i + σ2)) -
        ∑ i : Fin n, (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2) +
          (α / 2) * ‖f‖ ^ 2 :=
  PoissonInverse.coordinateShiftedObjective_apply n K d σ2 α f

/-- The entries of the shifted likelihood curvature matrix (9.8). -/
theorem example91LikelihoodDiagonal_def (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 : ℝ) (f : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    PoissonInverse.shiftedHessianDiagonal n K d σ2 f i j =
      if i = j then
        (max (d i) 0 + σ2) / (Matrix.toEuclideanLin K f i + σ2) ^ 2
      else 0 :=
  PoissonInverse.shiftedHessianDiagonal_apply n K d σ2 f i j
