/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import ReasLib.Probability.LinearEstimation

/-!
# Second-moment and cross-correlation matrices

The second-moment matrix of a real random vector contains the uncentered
products of its coordinates averaged under the measure. For a square-integrable
vector, its quadratic forms give the expected squares of scalar projections,
and the matrix is positive semidefinite. Its trace gives the expected squared
Euclidean norm under a finite measure.

The cross-correlation matrix records the uncentered coordinate products for
two vectors. The module gives matrix identities for differences and linear
estimates, including the second-moment matrix of a linear estimate.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped Matrix

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v}

/-- The autocorrelation matrix of a real random vector `X` with respect to `μ`. Its entries
are the uncentered coordinate second moments `∫ ω, X ω i * X ω j ∂μ`. -/
@[expose]
def secondMomentMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  fun i j ↦ ∫ ω, X ω i * X ω j ∂μ

/-- Entry `(i, j)` of the second moment matrix is the uncentered coordinate second moment
`∫ ω, X ω i * X ω j ∂μ`. -/
theorem secondMomentMatrix_apply
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} (i j : n) :
    secondMomentMatrix μ X i j = ∫ ω, X ω i * X ω j ∂μ := by
  simp [secondMomentMatrix]

/-- Transposing the second moment matrix of a real random vector leaves it unchanged. -/
theorem secondMomentMatrix_transpose
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} :
    Matrix.transpose (secondMomentMatrix μ X) = secondMomentMatrix μ X := by
  ext i j
  simp [secondMomentMatrix, mul_comm]

/-- For a real random vector with square-integrable coordinates, the quadratic form of its
uncentered second moment matrix along a finitely supported coefficient vector is the integral
of the squared scalar projection. -/
lemma secondMomentMatrix_quadraticForm_eq_integral_sq
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (hX : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ)
    (x : n →₀ ℝ) :
    x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * secondMomentMatrix μ X i j * xj)) =
      ∫ ω, (∑ i ∈ x.support, x i * X ω i) ^ 2 ∂μ := by
  classical
  have hXi : ∀ i, MeasureTheory.MemLp (fun ω ↦ x i * X ω i) 2 μ := fun i ↦
    (hX i).const_mul (x i)
  calc
    x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * secondMomentMatrix μ X i j * xj))
        = x.support.sum fun i ↦ x.support.sum fun j ↦
            (x i * secondMomentMatrix μ X i j) * x j := by
            simp [Finsupp.sum]
    _ = x.support.sum fun i ↦ x.support.sum fun j ↦
          ∫ ω, (x i * X ω i) * (x j * X ω j) ∂μ := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [secondMomentMatrix_apply, ← MeasureTheory.integral_const_mul]
            have hmul :
                (fun ω ↦ x i * ((X ω).ofLp i * (X ω).ofLp j)) =
                  fun ω ↦ x i * (X ω).ofLp i * (X ω).ofLp j := by
              funext ω
              ring
            rw [hmul]
            have hmul_right :
                (∫ ω, x i * (X ω).ofLp i * (x j * (X ω).ofLp j) ∂μ) =
                  ∫ ω, (x i * (X ω).ofLp i * (X ω).ofLp j) * x j ∂μ := by
              congr 1 with ω
              ring
            rw [hmul_right, MeasureTheory.integral_mul_const]
    _ = ∫ ω, ∑ i ∈ x.support, ∑ j ∈ x.support, (x i * X ω i) * (x j * X ω j) ∂μ := by
          symm
          have hInner :
              ∀ i ∈ x.support, MeasureTheory.Integrable
                (fun ω ↦ ∑ j ∈ x.support, (x i * X ω i) * (x j * X ω j)) μ := by
            intro i hi
            exact MeasureTheory.integrable_finsetSum _ fun j hj ↦ (hXi i).integrable_mul (hXi j)
          calc
            ∫ ω, ∑ i ∈ x.support, ∑ j ∈ x.support, (x i * X ω i) * (x j * X ω j) ∂μ
                = ∑ i ∈ x.support, ∫ ω, ∑ j ∈ x.support, (x i * X ω i) * (x j * X ω j) ∂μ := by
                    simpa using
                      (MeasureTheory.integral_finsetSum x.support hInner)
            _ = ∑ i ∈ x.support, ∑ j ∈ x.support, ∫ ω, (x i * X ω i) * (x j * X ω j) ∂μ := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  simpa using
                    (MeasureTheory.integral_finsetSum x.support
                      (fun j hj ↦ (hXi i).integrable_mul (hXi j)))
    _ = ∫ ω, (∑ i ∈ x.support, x i * X ω i) * (∑ j ∈ x.support, x j * X ω j) ∂μ := by
          congr 1 with ω
          symm
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
    _ = ∫ ω, (∑ i ∈ x.support, x i * X ω i) ^ 2 ∂μ := by
          congr 1 with ω
          ring

/-- The uncentered second moment matrix of a square-integrable finite-dimensional real random
vector is positive semidefinite. -/
theorem secondMomentMatrix_posSemidef
    [Fintype n] {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (hX : MeasureTheory.MemLp X 2 μ) :
    Matrix.PosSemidef (secondMomentMatrix μ X) := by
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  refine ⟨?_, ?_⟩
  · exact Matrix.isHermitian_iff_isSymm.mpr secondMomentMatrix_transpose
  · intro x
    rw [secondMomentMatrix_quadraticForm_eq_integral_sq hXcoord x]
    exact MeasureTheory.integral_nonneg fun ω ↦ by positivity

/-- For a square-integrable real Euclidean random vector `X` under a finite measure `μ`,
the integral of its squared norm equals the trace of its uncentered second-moment matrix. -/
theorem integral_norm_sq_eq_trace_secondMomentMatrix
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MeasureTheory.MemLp X 2 μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = Matrix.trace (secondMomentMatrix μ X) := by
  classical
  -- Extract the scalar `L²` control for each coordinate of the random vector.
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  -- Each coordinate square is integrable, so the finite sum may pass through the integral.
  have hCoordSq : ∀ i, MeasureTheory.Integrable (fun ω ↦ (X ω i) ^ 2) μ := by
    intro i
    simpa [Real.norm_eq_abs, sq_abs] using (hXcoord i).integrable_norm_pow' (p := 2)
  -- Normalize both sides to the same sum of coordinatewise second moments.
  calc
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = ∫ ω, ∑ i, (X ω i) ^ 2 ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simp [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ i, ∫ ω, (X ω i) ^ 2 ∂μ := by
      simpa using
        (MeasureTheory.integral_finsetSum (s := Finset.univ)
          (f := fun i ω ↦ (X ω i) ^ 2) fun i _ ↦ hCoordSq i)
    _ = Matrix.trace (secondMomentMatrix μ X) := by
      symm
      simp [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply, pow_two]

/-- For a square-integrable real Euclidean random vector `X` under a probability measure `μ`,
the expected squared norm equals the trace of its uncentered second-moment matrix. -/
theorem expected_sqNorm_eq_trace_secondMomentMatrix
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MeasureTheory.MemLp X 2 μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = Matrix.trace (secondMomentMatrix μ X) :=
  integral_norm_sq_eq_trace_secondMomentMatrix hX


universe w

variable {m : Type w}

/-- The cross-correlation matrix of real random vectors `X` and `Z` with respect to `μ`.
Its rectangular array of entries consists of the uncentered coordinate product integrals
`∫ ω, X ω i * Z ω j ∂μ`. -/
@[expose]
def crossCorrelationMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) : Matrix n m ℝ :=
  fun i j ↦ ∫ ω, X ω i * Z ω j ∂μ

/-- Entry `(i, j)` of the cross-correlation matrix is `∫ ω, X ω i * Z ω j ∂μ`. -/
theorem crossCorrelationMatrix_apply
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} (i : n) (j : m) :
    crossCorrelationMatrix μ X Z i j = ∫ ω, X ω i * Z ω j ∂μ := by
  simp [crossCorrelationMatrix]

/-- Swapping the two random vectors transposes their cross-correlation matrix. -/
theorem crossCorrelationMatrix_transpose
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {Z : Ω → EuclideanSpace ℝ m} :
    crossCorrelationMatrix μ Z X = Matrix.transpose (crossCorrelationMatrix μ X Z) := by
  ext i j
  simp [crossCorrelationMatrix, mul_comm]

/-- The cross-correlation matrix of a real random vector with itself is its second moment matrix. -/
theorem crossCorrelationMatrix_self
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} :
    crossCorrelationMatrix μ X X = secondMomentMatrix μ X := by
  ext i j
  rw [crossCorrelationMatrix_apply, secondMomentMatrix_apply]

section

variable [Fintype n]

/-- For square-integrable real random vectors `Y` and `X`, the uncentered second moment of
`Y - X` is the sum of their second moments minus both mixed cross-correlation matrices. -/
lemma secondMomentMatrix_sub
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Y X : Ω → EuclideanSpace ℝ n}
    (hY : MeasureTheory.MemLp Y 2 μ) (hX : MeasureTheory.MemLp X 2 μ) :
    secondMomentMatrix μ (fun ω ↦ Y ω - X ω) =
      secondMomentMatrix μ Y - crossCorrelationMatrix μ Y X -
        crossCorrelationMatrix μ X Y + secondMomentMatrix μ X := by
  have hYcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ Y ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hY
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, secondMomentMatrix_apply,
    crossCorrelationMatrix_apply]
  have hYY : MeasureTheory.Integrable (fun ω ↦ Y ω i * Y ω j) μ :=
    (hYcoord i).integrable_mul (hYcoord j)
  have hYX : MeasureTheory.Integrable (fun ω ↦ Y ω i * X ω j) μ :=
    (hYcoord i).integrable_mul (hXcoord j)
  have hXY : MeasureTheory.Integrable (fun ω ↦ X ω i * Y ω j) μ :=
    (hXcoord i).integrable_mul (hYcoord j)
  have hXX : MeasureTheory.Integrable (fun ω ↦ X ω i * X ω j) μ :=
    (hXcoord i).integrable_mul (hXcoord j)
  have hExpand :
      (fun ω ↦ (Y ω i - X ω i) * (Y ω j - X ω j)) =
        fun ω ↦ (Y ω i * Y ω j - Y ω i * X ω j) - (X ω i * Y ω j - X ω i * X ω j) := by
    funext ω
    ring
  -- Expand the integrand algebraically and then split the integral termwise.
  change ∫ ω, (Y ω i - X ω i) * (Y ω j - X ω j) ∂μ = _
  rw [hExpand]
  have hSplit :
      ∫ ω, Y ω i * Y ω j - Y ω i * X ω j - (X ω i * Y ω j - X ω i * X ω j) ∂μ =
        (∫ ω, Y ω i * Y ω j - Y ω i * X ω j ∂μ) -
          ∫ ω, X ω i * Y ω j - X ω i * X ω j ∂μ := by
    simpa using
      (MeasureTheory.integral_sub (μ := μ)
        (f := fun ω ↦ Y ω i * Y ω j - Y ω i * X ω j)
        (g := fun ω ↦ X ω i * Y ω j - X ω i * X ω j)
        (hYY.sub hYX) (hXY.sub hXX))
  have hSplitLeft :
      ∫ ω, Y ω i * Y ω j - Y ω i * X ω j ∂μ =
        (∫ ω, Y ω i * Y ω j ∂μ) - ∫ ω, Y ω i * X ω j ∂μ := by
    simpa using
      (MeasureTheory.integral_sub (μ := μ)
        (f := fun ω ↦ Y ω i * Y ω j) (g := fun ω ↦ Y ω i * X ω j) hYY hYX)
  have hSplitRight :
      ∫ ω, X ω i * Y ω j - X ω i * X ω j ∂μ =
        (∫ ω, X ω i * Y ω j ∂μ) - ∫ ω, X ω i * X ω j ∂μ := by
    simpa using
      (MeasureTheory.integral_sub (μ := μ)
        (f := fun ω ↦ X ω i * Y ω j) (g := fun ω ↦ X ω i * X ω j) hXY hXX)
  calc
    ∫ ω, Y ω i * Y ω j - Y ω i * X ω j - (X ω i * Y ω j - X ω i * X ω j) ∂μ
        = (∫ ω, Y ω i * Y ω j - Y ω i * X ω j ∂μ) -
          ∫ ω, X ω i * Y ω j - X ω i * X ω j ∂μ := hSplit
    _ = ((∫ ω, Y ω i * Y ω j ∂μ) - ∫ ω, Y ω i * X ω j ∂μ) -
          ((∫ ω, X ω i * Y ω j ∂μ) - ∫ ω, X ω i * X ω j ∂μ) := by
            rw [hSplitLeft, hSplitRight]
    _ = _ := by
          ring

end

namespace MinimumVarianceLinear

/-- For square-integrable real random vectors, applying the coefficient matrix `B` to the
second vector multiplies their uncentered cross-correlation matrix on the right by `Bᵀ`. -/
lemma crossCorrelationMatrix_linearEstimator_right
    {Ω : Type u} [MeasurableSpace Ω] {n : Type v} [Fintype n]
    {m : Type w} [Fintype m] [DecidableEq m]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {p : Type*} [Fintype p]
    {X : Ω → EuclideanSpace ℝ p} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ)
    (B : Matrix n m ℝ) :
    crossCorrelationMatrix μ X (linearEstimator B Z) =
      crossCorrelationMatrix μ X Z * Bᵀ := by
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  have hZcoord : ∀ j, MeasureTheory.MemLp (fun ω ↦ Z ω j) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hZ
  ext i j
  rw [crossCorrelationMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  -- Expand the `j`th coordinate of the linear estimator into a finite linear combination.
  have hPointwise :
      (fun ω ↦ X ω i * (linearEstimator B Z ω) j) =
        fun ω ↦ ∑ k, B j k * (X ω i * Z ω k) := by
    funext ω
    rw [linearEstimator_apply, Matrix.toLpLin_apply]
    change X ω i * (∑ k, B j k * Z ω k) = ∑ k, B j k * (X ω i * Z ω k)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hPointwise]
  -- Move the finite sum and constant coefficients through the integral coordinatewise.
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
    (f := fun k ω ↦ B j k * (X ω i * Z ω k))
    (fun k _ ↦ ((hXcoord i).integrable_mul (hZcoord k)).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [crossCorrelationMatrix_apply]
  ring

variable [Fintype n] [Fintype m] [DecidableEq m]

/-- For a square-integrable observation `Z`, the uncentered second-moment matrix of its linear
estimate with coefficient `B` is `B * secondMomentMatrix μ Z * Bᵀ`. -/
lemma secondMomentMatrix_linearEstimator
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ m}
    (hZ : MeasureTheory.MemLp Z 2 μ) (B : Matrix n m ℝ) :
    secondMomentMatrix μ (linearEstimator B Z) =
      B * secondMomentMatrix μ Z * Bᵀ := by
  have hLinear : MeasureTheory.MemLp (linearEstimator B Z) 2 μ := by
    have hLinearEq : linearEstimator B Z = fun ω ↦ B.toEuclideanLin (Z ω) := by
      funext ω
      rw [linearEstimator_apply]
    rw [hLinearEq]
    exact hZ.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  have hLeft :
      crossCorrelationMatrix μ (linearEstimator B Z) Z = B * secondMomentMatrix μ Z := by
    -- Obtain the left-action identity by transposing the right-action identity.
    rw [crossCorrelationMatrix_transpose, crossCorrelationMatrix_linearEstimator_right hZ hZ B]
    simp [Matrix.transpose_mul, secondMomentMatrix_transpose, crossCorrelationMatrix_self]
  -- Rewrite the square self cross-correlation through the right-action lemma.
  calc
    secondMomentMatrix μ (linearEstimator B Z)
        = crossCorrelationMatrix μ (linearEstimator B Z) (linearEstimator B Z) := by
            rw [← crossCorrelationMatrix_self]
    _ = crossCorrelationMatrix μ (linearEstimator B Z) Z * Bᵀ := by
          rw [crossCorrelationMatrix_linearEstimator_right hLinear hZ B]
    _ = B * secondMomentMatrix μ Z * Bᵀ := by
          rw [hLeft]

end MinimumVarianceLinear
end ProbabilityTheory
