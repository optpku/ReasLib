/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Probability.Moments.Variance
public import ReasLib.Probability.Moments.Covariance
public import ReasLib.Probability.Moments.SecondMomentMatrix
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import ReasLib.Probability.Expectation

/-!
# Covariance matrices of real random vectors

The covariance and cross-covariance matrices collect centered covariances of
the coordinates. For square-integrable vectors under a probability measure,
the covariance matrix is symmetric and positive semidefinite. Independent
coordinates give a diagonal matrix. Centering relates these matrices to second
moments and cross-correlations.

For a linear observation `Z = K X + N` with independent signal and noise,
the cross-covariance of `X` and `Z` is `C_X Kᵀ` and the covariance of `Z`
is `K C_X Kᵀ + C_N`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped Matrix ProbabilityTheory

namespace ProbabilityTheory

universe u v w

/-- If the real-valued components of a random vector are mutually independent and have finite
second moments with respect to `μ`, their centered covariance matrix
`fun i j ↦ cov[X i, X j; μ]` is diagonal. -/
theorem iIndepFun.isDiag_covarianceMatrix
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_memLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ) :
    Matrix.IsDiag (fun i j ↦ cov[X i, X j; μ]) := by
  intro i j hij
  exact h_indep.covariance_eq_zero h_memLp hij

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v}
variable {m : Type w}

/-- The centered covariance matrix of a real random vector indexed by an arbitrary type `n`,
with entries
`cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]`. -/
@[expose]
def covarianceMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]

/-- The entries of `covarianceMatrix μ X` are the coordinatewise centered covariances of `X`. -/
theorem covarianceMatrix_apply {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (i j : n) :
    covarianceMatrix μ X i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] := by
  simp [covarianceMatrix]

/-- The centered cross-covariance matrix of real random vectors `X` and `Z` indexed by
arbitrary types `n` and `m`, respectively, with entries
`cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ]`. -/
@[expose]
def crossCovarianceMatrix (μ : MeasureTheory.Measure Ω) (X : Ω → EuclideanSpace ℝ n)
    (Z : Ω → EuclideanSpace ℝ m) : Matrix n m ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ]

/-- The entries of `crossCovarianceMatrix μ X Z` are the coordinatewise centered covariances of
`X` against `Z`. -/
theorem crossCovarianceMatrix_apply {μ : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m} (i : n) (j : m) :
    crossCovarianceMatrix μ X Z i j = cov[fun ω ↦ X ω i, fun ω ↦ Z ω j; μ] := by
  simp [crossCovarianceMatrix]

/-- The covariance matrix of a finite real random vector is symmetric for any measure. -/
theorem covarianceMatrix_isSymm [Finite n]
    {μ : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ n} :
    Matrix.IsSymm (covarianceMatrix μ X) := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [covarianceMatrix_apply, covarianceMatrix_apply, covariance_comm]

/-- Under a probability measure, if the coordinates of `X` lie in `L²(μ)`, the quadratic
form of its covariance matrix along a finitely supported vector `x` equals the self-covariance
of the scalar random variable `ω ↦ ∑ i ∈ x.support, x i * X ω i`. -/
lemma covarianceMatrix_quadraticForm_eq_covariance
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n}
    (hX : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ)
    (x : n →₀ ℝ) :
    x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * covarianceMatrix μ X i j * xj)) =
      cov[∑ i ∈ x.support, fun ω ↦ x i * X ω i,
        ∑ i ∈ x.support, fun ω ↦ x i * X ω i; μ] := by
  classical
  -- First expand the `Finsupp` quadratic form to a support-indexed double sum.
  calc
    x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * covarianceMatrix μ X i j * xj))
        = x.support.sum fun i ↦ x.support.sum fun j ↦
            (x i * covarianceMatrix μ X i j) * x j := by
            simp [Finsupp.sum]
    _ = x.support.sum fun i ↦ x.support.sum fun j ↦
          cov[fun ω ↦ x i * X ω i, fun ω ↦ x j * X ω j; μ] := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [covariance_const_mul_left, covariance_const_mul_right, covarianceMatrix_apply]
            ring
    -- Then collapse the double covariance sum back to one covariance of finite sums.
    _ = cov[∑ i ∈ x.support, fun ω ↦ x i * X ω i,
          ∑ i ∈ x.support, fun ω ↦ x i * X ω i; μ] := by
            symm
            rw [covariance_sum_sum'
              (X := fun i ω ↦ x i * X ω i)
              (Y := fun i ω ↦ x i * X ω i)
              (s := x.support)
              (t := x.support)
              (fun i _ ↦ (hX i).const_mul (x i))
              (fun i _ ↦ (hX i).const_mul (x i))]

/-- Under a probability measure, the covariance matrix of a finite real random vector with
square-integrable coordinates is positive semidefinite. -/
theorem covarianceMatrix_posSemidef [Finite n]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n}
    (hX : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ) :
    Matrix.PosSemidef (covarianceMatrix μ X) := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr covarianceMatrix_isSymm, ?_⟩
  intro x
  have hLx : MeasureTheory.MemLp (∑ i ∈ x.support, fun ω ↦ x i * X ω i) 2 μ :=
    MeasureTheory.memLp_finsetSum' (s := x.support)
      (f := fun i ω ↦ x i * X ω i) fun i _ ↦ (hX i).const_mul (x i)
  rw [covarianceMatrix_quadraticForm_eq_covariance hX x, covariance_self hLx.aemeasurable]
  exact variance_nonneg _ μ

/-- The covariance matrix of a zero finite real random vector is the zero matrix. -/
theorem covarianceMatrix_zero [Finite n] {μ : MeasureTheory.Measure Ω} :
    covarianceMatrix μ (fun _ : Ω ↦ (0 : EuclideanSpace ℝ n)) = 0 := by
  ext i j
  simp only [covarianceMatrix_apply, PiLp.zero_apply, Matrix.zero_apply]
  exact covariance_zero_left (μ := μ) (Y := fun _ : Ω ↦ (0 : ℝ))

/-- The covariance matrix of the zero real random vector on a nonempty finite coordinate type
is not positive definite. -/
theorem covarianceMatrix_zero_not_posDef [Finite n] [Nonempty n]
    {μ : MeasureTheory.Measure Ω} :
    ¬ Matrix.PosDef (covarianceMatrix μ (fun _ : Ω ↦ (0 : EuclideanSpace ℝ n))) := by
  intro h_posDef
  obtain ⟨i⟩ := ‹Nonempty n›
  have h_diag := h_posDef.diag_pos (i := i)
  simp [covarianceMatrix_zero] at h_diag

/-- A square-integrable finite-dimensional real random vector with mean zero under a
probability measure has equal uncentered second moment and centered covariance matrices. -/
theorem secondMomentMatrix_eq_covarianceMatrix_of_mean_zero
    [Fintype n] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} (hX : MeasureTheory.MemLp X 2 μ) (h_mean_zero : μ[X] = 0) :
    secondMomentMatrix μ X = covarianceMatrix μ X := by
  have hXcoord : ∀ k, MeasureTheory.MemLp (fun ω ↦ X ω k) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX
  have hXint : ∀ k, MeasureTheory.Integrable (fun ω ↦ X ω k) μ :=
    fun k ↦ (hXcoord k).integrable (by norm_num)
  have h_mean_coord (k : n) : μ[fun ω ↦ X ω k] = 0 := by
    rw [← MeasureTheory.eval_integral_piLp hXint k]
    exact congrArg (fun x : EuclideanSpace ℝ n ↦ x k) h_mean_zero
  ext i j
  rw [secondMomentMatrix_apply, covarianceMatrix_apply]
  rw [ProbabilityTheory.covariance_eq_sub (hXcoord i) (hXcoord j)]
  simp [h_mean_coord]


variable [Fintype n] [Fintype m]

/-- For square-integrable random vectors under a probability measure, the cross-correlation
matrix of the vectors centered by their respective means equals their cross-covariance matrix. -/
theorem crossCorrelationMatrix_centered_eq_crossCovarianceMatrix
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m}
    (hX : MeasureTheory.MemLp X 2 μ) (hZ : MeasureTheory.MemLp Z 2 μ) :
    crossCorrelationMatrix μ (X - fun _ ↦ μ[X]) (Z - fun _ ↦ μ[Z]) =
      crossCovarianceMatrix μ X Z := by
  -- Compare the matrix entries and rewrite the coordinate means via `integral_euclideanSpace_apply`.
  have hX_int : MeasureTheory.Integrable X μ := hX.integrable (by norm_num)
  have hZ_int : MeasureTheory.Integrable Z μ := hZ.integrable (by norm_num)
  ext i j
  rw [crossCorrelationMatrix_apply, crossCovarianceMatrix_apply, ProbabilityTheory.covariance]
  simp [← integral_euclideanSpace_apply hX_int i, ← integral_euclideanSpace_apply hZ_int j]

/-- For a square-integrable random vector under a probability measure, the second-moment
matrix after subtracting the vector mean equals the covariance matrix of the original vector. -/
theorem secondMomentMatrix_centered_eq_covarianceMatrix
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ m} (hZ : MeasureTheory.MemLp Z 2 μ) :
    secondMomentMatrix μ (Z - fun _ ↦ μ[Z]) = covarianceMatrix μ Z := by
  -- Compare the matrix entries and rewrite the coordinate means via `integral_euclideanSpace_apply`.
  have hZ_int : MeasureTheory.Integrable Z μ := hZ.integrable (by norm_num)
  ext i j
  rw [secondMomentMatrix_apply, covarianceMatrix_apply, ProbabilityTheory.covariance]
  simp [← integral_euclideanSpace_apply hZ_int i, ← integral_euclideanSpace_apply hZ_int j]

end

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]
variable {m : Type w} [Fintype m]

/-- For independent square-integrable signal `X` and noise `N` under a probability measure,
the centered cross-covariance of `X` with the linear observation
`Z = fun ω ↦ K.toEuclideanLin (X ω) + N ω` is `C_X * Kᵀ`, where `C_X` is the
centered covariance matrix of `X`. -/
theorem crossCovarianceMatrix_of_linearModel
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {N Z : Ω → EuclideanSpace ℝ m}
    {K : Matrix m n ℝ} {C_X : Matrix n n ℝ}
    (hX_memLp : MeasureTheory.MemLp X 2 μ)
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (h_indep : ProbabilityTheory.IndepFun X N μ)
    (hX_cov : covarianceMatrix μ X = C_X)
    (h_model : Z = fun ω ↦ K.toEuclideanLin (X ω) + N ω) :
    crossCovarianceMatrix μ X Z = C_X * Kᵀ := by
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX_memLp
  have hNcoord : ∀ j, MeasureTheory.MemLp (fun ω ↦ N ω j) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hN_memLp
  have hXcovEntry :
      ∀ a b, cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] = C_X a b := by
    intro a b
    simpa [covarianceMatrix_apply] using
      congrArg (fun M : Matrix n n ℝ ↦ M a b) hX_cov
  have hSignalCoord : ∀ j, MeasureTheory.MemLp (fun ω ↦ ∑ k, K j k * X ω k) 2 μ := by
    intro j
    convert
      (MeasureTheory.memLp_finsetSum' (μ := μ) (s := Finset.univ)
        (f := fun k ω ↦ K j k * X ω k)
        (fun k _ ↦ (hXcoord k).const_mul (K j k))) using 1
    ext ω
    simp
  ext i j
  rw [crossCovarianceMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [h_model]
  have hZj :
      (fun ω ↦ (K.toEuclideanLin (X ω) + N ω) j) =
        ((fun ω ↦ ∑ k, K j k * X ω k) + fun ω ↦ N ω j) := by
    funext ω
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hZj]
  rw [covariance_add_right (hXcoord i) (hSignalCoord j) (hNcoord j)]
  have hNoise :
      cov[fun ω ↦ X ω i, fun ω ↦ N ω j; μ] = 0 := by
    have hMeasX :
        Measurable (fun x : EuclideanSpace ℝ n ↦ x.ofLp i) :=
      by
        fun_prop
    have hMeasN :
        Measurable (fun x : EuclideanSpace ℝ m ↦ x.ofLp j) :=
      by
        fun_prop
    have hNoiseComp :
        cov[(fun x : EuclideanSpace ℝ n ↦ x.ofLp i) ∘ X,
          (fun x : EuclideanSpace ℝ m ↦ x.ofLp j) ∘ N; μ] = 0 := by
      exact (h_indep.comp hMeasX hMeasN).covariance_eq_zero (hXcoord i) (hNcoord j)
    have hCovEq :
        cov[fun ω ↦ (X ω).ofLp i, fun ω ↦ (N ω).ofLp j; μ] =
          cov[(fun x : EuclideanSpace ℝ n ↦ x.ofLp i) ∘ X,
            (fun x : EuclideanSpace ℝ m ↦ x.ofLp j) ∘ N; μ] := by
      simp [ProbabilityTheory.covariance, Function.comp]
    exact hCovEq.trans hNoiseComp
  rw [hNoise, add_zero]
  rw [covariance_fun_sum_right (X := fun k ω ↦ K j k * X ω k)
    (fun k ↦ (hXcoord k).const_mul (K j k)) (hXcoord i)]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [covariance_const_mul_right, hXcovEntry i k]
  ring

/-- For independent square-integrable signal `X` and noise `N` under a probability measure,
the centered covariance of the linear observation `Z = fun ω ↦ K.toEuclideanLin (X ω) + N ω`
is `K * C_X * Kᵀ + C_N`, where `C_X` and `C_N` are the centered covariance matrices
of `X` and `N`, respectively. -/
theorem covarianceMatrix_of_linearModel
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ n} {N Z : Ω → EuclideanSpace ℝ m}
    {K : Matrix m n ℝ} {C_X : Matrix n n ℝ} {C_N : Matrix m m ℝ}
    (hX_memLp : MeasureTheory.MemLp X 2 μ)
    (hN_memLp : MeasureTheory.MemLp N 2 μ)
    (h_indep : ProbabilityTheory.IndepFun X N μ)
    (hX_cov : covarianceMatrix μ X = C_X)
    (hN_cov : covarianceMatrix μ N = C_N)
    (h_model : Z = fun ω ↦ K.toEuclideanLin (X ω) + N ω) :
    covarianceMatrix μ Z = K * C_X * Kᵀ + C_N := by
  have hXcoord : ∀ i, MeasureTheory.MemLp (fun ω ↦ X ω i) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hX_memLp
  have hNcoord : ∀ j, MeasureTheory.MemLp (fun ω ↦ N ω j) 2 μ :=
    MeasureTheory.memLp_piLp_iff.mp hN_memLp
  have hXcovEntry :
      ∀ a b, cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] = C_X a b := by
    intro a b
    simpa [covarianceMatrix_apply] using
      congrArg (fun M : Matrix n n ℝ ↦ M a b) hX_cov
  have hNcovEntry :
      ∀ a b, cov[fun ω ↦ N ω a, fun ω ↦ N ω b; μ] = C_N a b := by
    intro a b
    simpa [covarianceMatrix_apply] using
      congrArg (fun M : Matrix m m ℝ ↦ M a b) hN_cov
  have hSignalCoord : ∀ j, MeasureTheory.MemLp (fun ω ↦ ∑ k, K j k * X ω k) 2 μ := by
    intro j
    convert
      (MeasureTheory.memLp_finsetSum' (μ := μ) (s := Finset.univ)
        (f := fun k ω ↦ K j k * X ω k)
        (fun k _ ↦ (hXcoord k).const_mul (K j k))) using 1
    ext ω
    simp
  have hSignalNoise :
      ∀ i j, cov[fun ω ↦ ∑ k, K i k * X ω k, fun ω ↦ N ω j; μ] = 0 := by
    intro i j
    rw [covariance_fun_sum_left (X := fun k ω ↦ K i k * X ω k)
      (fun k ↦ (hXcoord k).const_mul (K i k)) (hNcoord j)]
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hMeasX :
        Measurable (fun x : EuclideanSpace ℝ n ↦ x.ofLp k) :=
      by
        fun_prop
    have hMeasN :
        Measurable (fun x : EuclideanSpace ℝ m ↦ x.ofLp j) :=
      by
        fun_prop
    have hNoiseComp :
        cov[(fun x : EuclideanSpace ℝ n ↦ x.ofLp k) ∘ X,
          (fun x : EuclideanSpace ℝ m ↦ x.ofLp j) ∘ N; μ] = 0 := by
      exact (h_indep.comp hMeasX hMeasN).covariance_eq_zero (hXcoord k) (hNcoord j)
    rw [covariance_const_mul_left]
    rw [show cov[fun ω ↦ X ω k, fun ω ↦ N ω j; μ] = 0 by
      have hCovEq :
          cov[fun ω ↦ (X ω).ofLp k, fun ω ↦ (N ω).ofLp j; μ] =
            cov[(fun x : EuclideanSpace ℝ n ↦ x.ofLp k) ∘ X,
              (fun x : EuclideanSpace ℝ m ↦ x.ofLp j) ∘ N; μ] := by
        simp [ProbabilityTheory.covariance, Function.comp]
      exact hCovEq.trans hNoiseComp]
    ring
  have hSignalSignal :
      ∀ i j,
        cov[fun ω ↦ ∑ k, K i k * X ω k, fun ω ↦ ∑ l, K j l * X ω l; μ] =
          (K * C_X * Kᵀ) i j := by
    intro i j
    rw [covariance_fun_sum_fun_sum
      (X := fun k ω ↦ K i k * X ω k)
      (Y := fun l ω ↦ K j l * X ω l)
      (fun k ↦ (hXcoord k).const_mul (K i k))
      (fun l ↦ (hXcoord l).const_mul (K j l))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hXcovEntry]
    have hMatrixExpansion :
        (K * C_X * Kᵀ) i j = ∑ b, ∑ a, K i a * (C_X a b * K j b) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_left_comm, mul_comm]
    calc
      ∑ a, ∑ b, K i a * (K j b * C_X a b)
          = ∑ a, ∑ b, K i a * C_X a b * K j b := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            refine Finset.sum_congr rfl ?_
            intro b hb
            ring
      _ = ∑ b, ∑ a, K i a * (C_X a b * K j b) := by
            rw [Finset.sum_comm]
            simp [mul_assoc]
      _ = (K * C_X * Kᵀ) i j := by
            symm
            exact hMatrixExpansion
  ext i j
  rw [covarianceMatrix_apply, Matrix.add_apply]
  rw [h_model]
  have hZi :
      (fun ω ↦ (K.toEuclideanLin (X ω) + N ω) i) =
        ((fun ω ↦ ∑ k, K i k * X ω k) + fun ω ↦ N ω i) := by
    funext ω
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hZj :
      (fun ω ↦ (K.toEuclideanLin (X ω) + N ω) j) =
        ((fun ω ↦ ∑ k, K j k * X ω k) + fun ω ↦ N ω j) := by
    funext ω
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hZi, hZj]
  rw [covariance_add_left (hSignalCoord i) (hNcoord i) ((hSignalCoord j).add (hNcoord j))]
  rw [covariance_add_right (hSignalCoord i) (hSignalCoord j) (hNcoord j)]
  rw [covariance_add_right (hNcoord i) (hSignalCoord j) (hNcoord j)]
  rw [hSignalSignal i j, hSignalNoise i j, covariance_comm, hSignalNoise j i]
  rw [hNcovEntry i j]
  ring

end

end ProbabilityTheory
