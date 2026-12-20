/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.ThirdOrderTensor
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr

/-!
# Diagonal interpolation by third-order tensors

The interpolation constraints prescribe the vector obtained by contracting a tensor
with each sample vector in both input slots. The squared Gram matrix of the sample
vectors is the Gram matrix of their self outer products, so it is positive definite
when the sample vectors are linearly independent.

The columns of the data matrix times the inverse squared Gram matrix give the
coefficients of a sum of rank-one tensors. The resulting tensor satisfies the
constraints and has minimum Frobenius norm because its difference from any other
interpolant is orthogonal to it.
-/

noncomputable section

open scoped BigOperators ThirdOrderTensor

namespace ThirdOrderTensor

variable {n p : ℕ}

/-- The squared Gram matrix `M` with entries `M[i,j] = ((s i)ᵀ (s j))^2`. -/
@[expose] public def squaredGramMatrix (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (dotProduct (s i) (s j)) ^ 2

/-- The interpolation data matrix `Z` whose `k`-th column is `z k`. -/
@[expose] public def interpolationDataMatrix (z : Fin p → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i k ↦ z k i

/-- The coefficient matrix `A = Z M⁻¹` formed from the data matrix `Z` and the squared Gram
matrix `M` of the sites `s`, using the total matrix inverse. -/
@[expose] public def interpolationCoefficients (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin p) ℝ :=
  interpolationDataMatrix z * (squaredGramMatrix s)⁻¹

/-- The `k`-th column `a_k` of the coefficient matrix `Z M⁻¹`, as a Euclidean vector. -/
@[expose] public def interpolationCoefficientColumn (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) (k : Fin p) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((interpolationCoefficients s z).col k)

/-- Coordinate `i` of the `k`-th coefficient column is entry `(i, k)` of `Z M⁻¹`. -/
public theorem interpolationCoefficientColumn_apply (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) (k : Fin p) (i : Fin n) :
    interpolationCoefficientColumn s z k i = interpolationCoefficients s z i k := rfl

/-- A tensor `T` interpolates the values `z` at the sites `s` if its contraction with
`s k` in both vector arguments equals `z k` for every `k`. -/
@[expose] public def Interpolates (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) (T : ThirdOrderTensor n) : Prop :=
  ∀ k, T.mulVecVec (s k) (s k) = z k

/-- The feasible set of third-order tensors interpolating the data `z` on the sites `s`. -/
@[expose] public def interpolationFeasibleSet (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) : Set (ThirdOrderTensor n) :=
  {T | Interpolates s z T}

/-- Membership in the interpolation feasible set is equivalent to satisfying the diagonal
interpolation predicate. -/
public theorem mem_interpolationFeasibleSet (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) (T : ThirdOrderTensor n) :
    T ∈ interpolationFeasibleSet s z ↔ Interpolates s z T := Iff.rfl

/-- The tensor `∑ k, a_k ⊗ s_k ⊗ s_k` formed from the sites `s` and the columns `a_k` of
the coefficient matrix `Z M⁻¹`. -/
@[expose] public def gramInterpolant (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) : ThirdOrderTensor n :=
  ∑ k, ⟪interpolationCoefficientColumn s z k, s k, s k⟫₃

/-- The inverse-Gram tensor construction expands as the sum of the rank-one tensors
`a_k ⊗ s_k ⊗ s_k`. -/
public theorem gramInterpolant_eq_sum (s : Fin p → EuclideanSpace ℝ (Fin n))
    (z : Fin p → EuclideanSpace ℝ (Fin n)) :
    gramInterpolant s z = ∑ k, ⟪interpolationCoefficientColumn s z k, s k, s k⟫₃ := rfl

/-- The squared Gram matrix is the ordinary Gram matrix of
the coordinatewise self-outer-product vectors `k ↦ ((i, j) ↦ s k i * s k j)`. -/
public theorem squaredGramMatrix_eq_gram_self_outer
    (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    ThirdOrderTensor.squaredGramMatrix s =
      Matrix.gram ℝ
        (fun k : Fin p ↦ WithLp.toLp 2 fun i : Fin n ↦
          WithLp.toLp 2 fun j : Fin n ↦ s k i * s k j) := by
  ext i j
  -- Expand the pair-indexed inner product and regroup it into the square of the Euclidean
  -- pairing.
  rw [ThirdOrderTensor.squaredGramMatrix, Matrix.of_apply, Matrix.gram_apply, dotProduct,
    pow_two, PiLp.inner_apply]
  simp_rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    (∑ x, (s i).ofLp x * (s j).ofLp x) * ∑ x, (s i).ofLp x * (s j).ofLp x =
        ∑ a, (∑ x, (s i).ofLp x * (s j).ofLp x) * ((s i).ofLp a * (s j).ofLp a) := by
      rw [Finset.mul_sum]
    _ =
        ∑ a, ((s i).ofLp a * (s j).ofLp a) * ∑ x, (s i).ofLp x * (s j).ofLp x := by
      refine Finset.sum_congr rfl ?_
      intro a _
      ring
    _ = (∑ a, (s i).ofLp a * (s j).ofLp a) * ∑ x, (s i).ofLp x * (s j).ofLp x := by
      rw [Finset.sum_mul]
    _ = ∑ x, ∑ a, ((s i).ofLp a * (s j).ofLp a) * ((s i).ofLp x * (s j).ofLp x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_mul]
    _ = ∑ x, ∑ x_1, (s j).ofLp x * (s j).ofLp x_1 * ((s i).ofLp x * (s i).ofLp x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      refine Finset.sum_congr rfl ?_
      intro x_1 _
      ring

/-- The self outer-product family
`k ↦ ((i, j) ↦ s k i * s k j)` is linearly independent when `s` is. -/
private theorem linearIndependent_self_outer_family
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    LinearIndependent ℝ
      (fun k : Fin p ↦ WithLp.toLp 2 fun l : Fin n ↦
        WithLp.toLp 2 fun m : Fin n ↦ s k l * s k m) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro x hx j
  by_contra hxj
  -- Fixing the first coordinate turns the vanishing self-outer sum into a vanishing linear
  -- combination of the original vectors `s i`.
  have hcomb (l : Fin n) : ∑ i, (x i * s i l) • s i = 0 := by
    ext m
    have hl := congrArg (fun v ↦ v l) hx
    have hlm := congrArg (fun v ↦ v m) hl
    simpa [Pi.smul_apply, mul_assoc, mul_left_comm, mul_comm] using hlm
  have hcoeff (l : Fin n) :
      ∀ i, x i * s i l = 0 := (Fintype.linearIndependent_iff.mp hlin) _ (hcomb l)
  have hs_zero : s j = 0 := by
    ext l
    have hxl : x j * s j l = 0 := hcoeff l j
    exact (mul_eq_zero.mp hxl).resolve_left hxj
  exact (hlin.ne_zero j) hs_zero

/-- For a linearly independent family
`s : Fin p → ℝ^n`, the matrix `M[i,j] = ((s i)ᵀ (s j))^2` is positive definite.
Linear independence already implies `p ≤ n`. -/
public theorem squaredGramMatrix_posDef
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    (ThirdOrderTensor.squaredGramMatrix s).PosDef := by
  -- Rewrite the squared Gram matrix as a Gram matrix in the pair-indexed Euclidean space.
  rw [squaredGramMatrix_eq_gram_self_outer]
  -- Positive definiteness is the standard Gram-matrix criterion for linearly independent vectors.
  exact Matrix.posDef_gram_of_linearIndependent (linearIndependent_self_outer_family s hlin)

/-- Evaluating the explicit tensor combination at a data site
recovers the corresponding squared-Gram-weighted coefficient sum. -/
public theorem rankOne_sum_apply_self
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (∑ k, (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n)).mulVecVec (s i) (s i) =
      ∑ k, ThirdOrderTensor.squaredGramMatrix s i k • a k := by
  -- Distribute the contraction across the rank-one sum and evaluate each rank-one summand.
  calc
    (∑ k, (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n)).mulVecVec (s i) (s i) =
        ∑ k, (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n).mulVecVec (s i) (s i) := by
      simpa using
        (sum_mulVecVec (Finset.univ : Finset (Fin p))
          (fun k : Fin p ↦ (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n))
          (s i) (s i))
    _ = ∑ k, ThirdOrderTensor.squaredGramMatrix s i k • a k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [rankOne_mulVecVec]
      congr 1
      simp [ThirdOrderTensor.squaredGramMatrix, pow_two]

/-- Under linear independence, the explicit Gram-inverse
combination satisfies the interpolation equations. -/
public theorem gramInterpolant_mem_feasibleSet
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (z : Fin p → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ s) :
    ThirdOrderTensor.gramInterpolant s z ∈ ThirdOrderTensor.interpolationFeasibleSet s z := by
  -- The interpolation equations are exactly the matrix identity
  -- `(ThirdOrderTensor.interpolationDataMatrix z * M⁻¹) * M = ThirdOrderTensor.interpolationDataMatrix z`.
  intro i
  have hMatrixUnit : IsUnit (ThirdOrderTensor.squaredGramMatrix s) :=
    (squaredGramMatrix_posDef s hlin).isUnit
  have hdetUnit : IsUnit (ThirdOrderTensor.squaredGramMatrix s).det :=
    (Matrix.isUnit_iff_isUnit_det (ThirdOrderTensor.squaredGramMatrix s)).mp hMatrixUnit
  ext l
  calc
    (ThirdOrderTensor.gramInterpolant s z).mulVecVec (s i) (s i) l
        = ∑ k, ThirdOrderTensor.squaredGramMatrix s i k *
            ThirdOrderTensor.interpolationCoefficients s z l k := by
      simpa [ThirdOrderTensor.gramInterpolant_eq_sum,
          ThirdOrderTensor.interpolationCoefficientColumn_apply]
        using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v l)
          (rankOne_sum_apply_self s (ThirdOrderTensor.interpolationCoefficientColumn s z) i)
    _ = ∑ k, ThirdOrderTensor.interpolationCoefficients s z l k *
          ThirdOrderTensor.squaredGramMatrix s k i := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [mul_comm]
      congr 1
      simp [ThirdOrderTensor.squaredGramMatrix, dotProduct_comm]
    _ = (ThirdOrderTensor.interpolationCoefficients s z * ThirdOrderTensor.squaredGramMatrix s) l i := by
      simp [Matrix.mul_apply]
    _ = (ThirdOrderTensor.interpolationDataMatrix z) l i := by
      rw [ThirdOrderTensor.interpolationCoefficients, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetUnit,
        Matrix.mul_one]
    _ = z i l := rfl

/-- Flattening the explicit tensor combination turns it into
the corresponding finite sum in the Hilbert space. -/
private theorem flatten_combination_eq_sum
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) :
    ThirdOrderTensor.flatten (∑ k, (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n)) =
      ∑ k, ThirdOrderTensor.flatten (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n) := by
  -- Extensionality on the nested `PiLp` coordinates reduces flattening to the tensor definition.
  ext i j k
  simp [ThirdOrderTensor.flatten]

/-- The inner product of the flattened explicit combination
with a residual tensor is the sum of the residual sample vectors paired with the coefficients. -/
private theorem flatten_combination_inner_eq_sum
    (s a : Fin p → EuclideanSpace ℝ (Fin n)) (R : ThirdOrderTensor n) :
    inner ℝ (ThirdOrderTensor.flatten (∑ k, (⟪a k, s k, s k⟫₃ : ThirdOrderTensor n)))
      (ThirdOrderTensor.flatten R) =
      ∑ k, dotProduct (a k) (R.mulVecVec (s k) (s k)) := by
  -- Rewrite the flattened combination as a sum and evaluate each rank-one summand by the rank-one
  -- contraction identity.
  rw [flatten_combination_eq_sum, sum_inner]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [flatten_rankOne_inner]

/-- Any feasible residual is orthogonal in the flattened
Hilbert space to the explicit Gram-inverse tensor combination. -/
private theorem gramInterpolant_flatten_orthogonal_residual
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (z : Fin p → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ s) {T : ThirdOrderTensor n}
    (hT : T ∈ ThirdOrderTensor.interpolationFeasibleSet s z) :
    inner ℝ (ThirdOrderTensor.flatten (ThirdOrderTensor.gramInterpolant s z))
      (ThirdOrderTensor.flatten (T - ThirdOrderTensor.gramInterpolant s z)) = 0 := by
  have hTInterpolates := hT
  have hTcInterpolates := gramInterpolant_mem_feasibleSet s z hlin
  -- Rewrite the inner product as a sum of residual sample vectors paired with the coefficients.
  rw [ThirdOrderTensor.gramInterpolant_eq_sum, flatten_combination_inner_eq_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  -- Both feasible tensors satisfy the same interpolation equations, so the residual vanishes on
  -- every sampled direction `(s k, s k)`.
  have hResidual :
      (T - ThirdOrderTensor.gramInterpolant s z).mulVecVec (s k) (s k) = 0 := by
    calc
      (T - ThirdOrderTensor.gramInterpolant s z).mulVecVec (s k) (s k)
          = T.mulVecVec (s k) (s k) -
              (ThirdOrderTensor.gramInterpolant s z).mulVecVec (s k) (s k) := by
        simpa using sub_mulVecVec T (ThirdOrderTensor.gramInterpolant s z) (s k) (s k)
      _ = z k - z k := by rw [hTInterpolates k, hTcInterpolates k]
      _ = 0 := sub_self _
  have hResidualCombination :
      ThirdOrderTensor.mulVecVec
          (T - ∑ j, (⟪ThirdOrderTensor.interpolationCoefficientColumn s z j, s j, s j⟫₃ : ThirdOrderTensor n))
          (s k) (s k) = 0 := by
    simpa [ThirdOrderTensor.gramInterpolant_eq_sum] using hResidual
  rw [hResidualCombination]
  simp

/-- If `s : Fin p → ℝ^n` is linearly independent and
`z : Fin p → ℝ^n`, then the least-Frobenius-norm solution of the interpolation problem
`T s_k s_k = z_k` is the explicit tensor
`Tc = ThirdOrderTensor.gramInterpolant s z = ∑ k, a_k ⊗ s_k ⊗ s_k`, where `a_k` is the `k`-th
column of the coefficient matrix `ThirdOrderTensor.interpolationCoefficients s z = Z M⁻¹`.
Linear independence already implies `p ≤ n`. The objective is the Frobenius norm on all
tensor coordinates. -/
public theorem gramInterpolant_mem_and_isMinOn
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (z : Fin p → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ s) :
    let Tc := ThirdOrderTensor.gramInterpolant s z
    Tc ∈ ThirdOrderTensor.interpolationFeasibleSet s z ∧
      IsMinOn (fun T ↦ T.fullFrobeniusNorm) (ThirdOrderTensor.interpolationFeasibleSet s z) Tc := by
  dsimp
  refine ⟨gramInterpolant_mem_feasibleSet s z hlin, ?_⟩
  rw [isMinOn_iff]
  intro T hT
  let Tc := ThirdOrderTensor.gramInterpolant s z
  let R := T - Tc
  have horth :
      inner ℝ (ThirdOrderTensor.flatten Tc) (ThirdOrderTensor.flatten R) = 0 := by
    -- The residual is orthogonal to the explicit Gram-inverse solution in the flattened
    -- Hilbert space.
    simpa [Tc, R] using
      gramInterpolant_flatten_orthogonal_residual s z hlin hT
  have hflatten_add :
      ThirdOrderTensor.flatten T = ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R := by
    -- Flatten the decomposition via the subtraction law before applying Pythagoras.
    have hflatten_sub' :
        ThirdOrderTensor.flatten R =
          ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten Tc := by
      simpa [R] using flatten_sub T Tc
    calc
      ThirdOrderTensor.flatten T =
          ThirdOrderTensor.flatten Tc +
            (ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten Tc) := by
        simp [sub_eq_add_neg, add_left_comm]
      _ = ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R := by
        rw [hflatten_sub'.symm]
  have hpyth :
      ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ *
          ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ =
        ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
          ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ := by
    -- Orthogonality gives the Hilbert-space Pythagoras identity in the flattened Hilbert space.
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hmul_le :
      ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ ≤
        ‖ThirdOrderTensor.flatten T‖ * ‖ThirdOrderTensor.flatten T‖ := by
    -- The residual norm contributes a nonnegative term, so the candidate norm square is minimal.
    calc
      ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ ≤
          ‖ThirdOrderTensor.flatten Tc‖ * ‖ThirdOrderTensor.flatten Tc‖ +
            ‖ThirdOrderTensor.flatten R‖ * ‖ThirdOrderTensor.flatten R‖ := by
        exact le_add_of_nonneg_right (mul_self_nonneg ‖ThirdOrderTensor.flatten R‖)
      _ = ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ *
            ‖ThirdOrderTensor.flatten Tc + ThirdOrderTensor.flatten R‖ := by
        symm
        exact hpyth
      _ = ‖ThirdOrderTensor.flatten T‖ * ‖ThirdOrderTensor.flatten T‖ := by
        rw [← hflatten_add]
  have hnorm_flat :
      ‖ThirdOrderTensor.flatten Tc‖ ≤ ‖ThirdOrderTensor.flatten T‖ := by
    -- Since both norms are nonnegative reals, the squared inequality descends to the norms.
    have habs :
        |‖ThirdOrderTensor.flatten Tc‖| ≤ |‖ThirdOrderTensor.flatten T‖| :=
      (abs_le_iff_mul_self_le).2 hmul_le
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using habs
  -- Rewrite the Hilbert-space norm inequality back to the stated Frobenius norm objective.
  calc
    Tc.fullFrobeniusNorm = ‖ThirdOrderTensor.flatten Tc‖ :=
      ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm Tc
    _ ≤ ‖ThirdOrderTensor.flatten T‖ := hnorm_flat
    _ = T.fullFrobeniusNorm := by
      symm
      exact ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm T

/-- Under `LinearIndependent ℝ s`, the explicit candidate `ThirdOrderTensor.gramInterpolant s z`
satisfies the interpolation conditions `T (s k) (s k) = z k`. -/
public theorem gramInterpolant_interpolates
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (z : Fin p → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ s) :
    ThirdOrderTensor.Interpolates s z (ThirdOrderTensor.gramInterpolant s z) :=
  (mem_interpolationFeasibleSet s z _).1 (gramInterpolant_mem_feasibleSet s z hlin)

/-- Under `LinearIndependent ℝ s`, the explicit candidate `ThirdOrderTensor.gramInterpolant s z`
is a least point of the feasible set for the full coordinate Frobenius norm. -/
public theorem gramInterpolant_isMinOn
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (z : Fin p → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ s) :
    IsMinOn (fun T ↦ T.fullFrobeniusNorm) (ThirdOrderTensor.interpolationFeasibleSet s z)
      (ThirdOrderTensor.gramInterpolant s z) :=
  (gramInterpolant_mem_and_isMinOn s z hlin).2

/-- Under `LinearIndependent ℝ s`, evaluating `ThirdOrderTensor.gramInterpolant s z` on a data site
recovers the prescribed value `z k`. -/
public theorem gramInterpolant_apply_self
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (z : Fin p → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ s) (k : Fin p) :
    (ThirdOrderTensor.gramInterpolant s z).mulVecVec (s k) (s k) = z k :=
  gramInterpolant_interpolates s z hlin k

end ThirdOrderTensor
