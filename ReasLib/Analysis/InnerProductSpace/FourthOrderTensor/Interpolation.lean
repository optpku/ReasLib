/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.FourthOrderTensor
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr

/-!
# Minimum-norm interpolation by fourth-order tensors

The quartic Gram matrix of interpolation sites has entries equal to the
fourth powers of the pairwise inner products. For linearly independent sites
it is positive definite. Solving the corresponding Gram system gives the
coefficients of a linear combination of the pure fourth powers of the sites.

The resulting symmetric tensor interpolates the prescribed data by diagonal
contraction at each site. Its difference from any other feasible tensor is
orthogonal to it in the Frobenius inner product, so it minimizes the Frobenius
norm among symmetric interpolants.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 6.
-/

public section

noncomputable section

open scoped BigOperators Tensor4

namespace Tensor4.Quartic

variable {n p : ℕ}

/-- The quartic Gram matrix with entries given by the fourth powers of the inner products
of the sites. -/
@[expose] def gramMatrix (s : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ (inner ℝ (s i) (s j)) ^ 4

/-- The coefficient vector `γ = M⁻¹ β` for the quartic Gram matrix `M` and data `β`. -/
@[expose] def coefficients (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 <| (gramMatrix s)⁻¹.mulVec β

/-- The sum of the pure fourth powers of the sites, weighted by the coefficients `γ`. -/
@[expose] def combination (s : Fin p → EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin p)) :
    Tensor4 n :=
  ∑ k, γ k • ⟪s k, s k, s k, s k⟫₄

/-- A fourth-order tensor interpolates `β` on `s` if its diagonal contraction at each
site `s k` is `β k`. -/
@[expose] def Interpolates
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) (V : Tensor4 n) : Prop :=
  ∀ k, V.apply (s k) (s k) (s k) (s k) = β k

/-- The quartic interpolant is the sum of the pure fourth powers of the sites with
coefficients `γ = M⁻¹ β`, where `M` is the quartic Gram matrix. -/
@[expose] def interpolant (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    Tensor4 n :=
  combination s (coefficients s β)

/-- The feasible set of symmetric fourth-order tensors interpolating the data `β` on the sites
`s`. -/
@[expose] def feasibleSet
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) : Set (Tensor4 n) :=
  {V | V.IsSymmetric ∧ Interpolates s β V}

/-- The quartic Gram matrix is the ordinary Gram matrix of the flattened pure fourth powers
of the sites. -/
lemma gramMatrix_eq_gram
    (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    gramMatrix s =
      Matrix.gram ℝ (fun k : Fin p ↦
        flatten (⟪s k, s k, s k, s k⟫₄ : Tensor4 n)) := by
  ext i j
  rw [Matrix.gram_apply, inner_flatten_rankOne, Tensor4.apply_rankOne]
  change (inner ℝ (s i) (s j)) ^ 4 =
    inner ℝ (s j) (s i) * inner ℝ (s j) (s i) * inner ℝ (s j) (s i) * inner ℝ (s j) (s i)
  simp only [← real_inner_comm (s i) (s j), pow_succ, pow_zero, one_mul]

/-- The quartic Gram matrix is positive definite for linearly independent sites. -/
lemma gramMatrix_posDef
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    (gramMatrix s).PosDef := by
  -- After identifying the matrix as a Gram matrix, the standard positive-definiteness criterion
  -- gives positive definiteness.
  rw [gramMatrix_eq_gram]
  exact Matrix.posDef_gram_of_linearIndependent
    (linearIndependent_flatten_rankOne_diag s hlin)

/-- A weighted sum of pure fourth powers of the sites is a symmetric fourth-order tensor. -/
lemma combination_isSymmetric
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin p)) :
    (combination s γ).IsSymmetric := by
  -- Check symmetry on adjacent transpositions and reduce each component equality to commutativity
  -- of scalar multiplication.
  rw [Tensor4.isSymmetric_iff_adjacent_transpositions]
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    simp [combination, Tensor4.rankOne_apply, mul_assoc, mul_comm]
  · intro i j k l
    simp [combination, Tensor4.rankOne_apply, mul_assoc, mul_left_comm, mul_comm]
  · intro i j k l
    simp [combination, Tensor4.rankOne_apply, mul_assoc, mul_left_comm, mul_comm]

/-- Flattening the weighted sum of pure fourth powers preserves the sum and its coefficients. -/
lemma flatten_combination
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin p)) :
    flatten (combination s γ) =
      ∑ k, γ k • flatten (⟪s k, s k, s k, s k⟫₄ : Tensor4 n) := by
  ext i j k l
  change ((((flatten (combination s γ)).ofLp i).ofLp j).ofLp k).ofLp l =
    (((((∑ t, γ t • flatten ⟪s t, s t, s t, s t⟫₄) : Flattened n).ofLp i).ofLp j).ofLp k).ofLp l
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, flatten_apply,
    combination]

/-- The Hilbert inner product of a flattened weighted sum of pure fourth powers with a flattened
tensor is the coefficient-weighted sum of its diagonal contractions at the sites. -/
private lemma inner_flatten_combination
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin p)) (R : Tensor4 n) :
    inner ℝ (flatten (combination s γ)) (flatten R) =
      ∑ k, γ k * R.apply (s k) (s k) (s k) (s k) := by
  -- Rewrite the flattened combination as a sum and evaluate each rank-one summand by the
  -- contraction identity.
  rw [flatten_combination, sum_inner]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [real_inner_smul_left, inner_flatten_rankOne]

/-- The diagonal contraction of the weighted tensor sum at a site is the corresponding row of
the quartic Gram matrix applied to the coefficients. -/
lemma combination_apply_site
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (combination s γ).apply (s i) (s i) (s i) (s i) =
      ((gramMatrix s).mulVec γ) i := by
  rw [← inner_flatten_rankOne, flatten_combination, inner_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right]
  have hentry := congrFun (congrFun (gramMatrix_eq_gram s) i) k
  rw [Matrix.gram_apply] at hentry
  rw [← hentry, mul_comm]

/-- The quartic interpolant is the explicit sum of pure fourth powers with the inverse-Gram
coefficients. -/
theorem interpolant_eq_sum
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    interpolant s β =
      ∑ k, (coefficients s β) k • ⟪s k, s k, s k, s k⟫₄ := by
  -- This is just the defining expansion of `interpolant`.
  rfl

/-- For linearly independent sites, the inverse-Gram tensor is symmetric and interpolates the
given data. -/
theorem interpolant_mem
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p))
    (hlin : LinearIndependent ℝ s) :
    interpolant s β ∈ feasibleSet s β := by
  refine ⟨combination_isSymmetric s _, ?_⟩
  -- The interpolation equations are exactly the linear system `gramMatrix s * γ = β`.
  intro i
  have hMatrixUnit : IsUnit (gramMatrix s) := (gramMatrix_posDef s hlin).isUnit
  have hdetUnit : IsUnit (gramMatrix s).det :=
    (Matrix.isUnit_iff_isUnit_det (gramMatrix s)).mp hMatrixUnit
  calc
    (interpolant s β).apply (s i) (s i) (s i) (s i)
        = ((gramMatrix s).mulVec (coefficients s β)) i :=
      combination_apply_site s _ i
    _ = (((gramMatrix s) * (gramMatrix s)⁻¹).mulVec β) i := by
      change ((gramMatrix s).mulVec ((gramMatrix s)⁻¹.mulVec β)) i = _
      rw [Matrix.mulVec_mulVec]
    _ = β i := by
      rw [Matrix.mul_nonsing_inv _ hdetUnit, Matrix.one_mulVec]

/-- The flattened difference of any symmetric interpolant and the inverse-Gram tensor is
orthogonal to the flattened inverse-Gram tensor. -/
private lemma interpolant_orthogonal_residual
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p))
    (hlin : LinearIndependent ℝ s) {V : Tensor4 n}
    (hV : V ∈ feasibleSet s β) :
    inner ℝ (flatten (interpolant s β))
      (flatten (V - interpolant s β)) = 0 := by
  rcases hV with ⟨_, hVInterpolates⟩
  rcases interpolant_mem s β hlin with ⟨_, hVcInterpolates⟩
  -- Rewrite the inner product as a coefficient-weighted sum of residual sample values.
  rw [interpolant, inner_flatten_combination]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  -- Both feasible tensors satisfy the same interpolation equations, so the residual vanishes on
  -- every sampled quartic direction.
  have hResidual :
      (V - interpolant s β).apply (s k) (s k) (s k) (s k) = 0 := by
    calc
      (V - interpolant s β).apply (s k) (s k) (s k) (s k)
          = V.apply (s k) (s k) (s k) (s k) -
              (interpolant s β).apply (s k) (s k) (s k) (s k) := by
        simp [Tensor4.apply_eq, sub_mul, Finset.sum_sub_distrib]
      _ = β k - β k := by rw [hVInterpolates k, hVcInterpolates k]
      _ = 0 := sub_self _
  have hResidualCombination :
      (V - combination s (coefficients s β)).apply
          (s k) (s k) (s k) (s k) = 0 := by
    simpa [interpolant] using hResidual
  rw [hResidualCombination]
  exact mul_zero _

/-- For linearly independent sites, the inverse-Gram tensor minimizes the Frobenius norm among
symmetric fourth-order tensors interpolating the given data. -/
theorem interpolant_isMinOn
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p))
    (hlin : LinearIndependent ℝ s) :
    IsMinOn (fun V ↦ V.frobeniusNorm) (feasibleSet s β)
      (interpolant s β) := by
  rw [isMinOn_iff]
  intro V hV
  let Vc := interpolant s β
  let R := V - Vc
  have horth :
      inner ℝ (flatten Vc) (flatten R) = 0 := by
    -- The residual is orthogonal to the interpolant in Hilbert coordinates.
    simpa [Vc, R] using
      interpolant_orthogonal_residual s β hlin hV
  have hflatten_add :
      flatten V = flatten Vc + flatten R := by
    -- Write the flattened feasible tensor as the sum of the interpolant and its residual.
    have hflatten_sub' :
        flatten R = flatten V - flatten Vc := by
      simpa [R] using flatten_sub V Vc
    calc
      flatten V = flatten Vc + (flatten V - flatten Vc) := by
        simp [sub_eq_add_neg, add_left_comm]
      _ = flatten Vc + flatten R := by
        rw [hflatten_sub'.symm]
  have hpyth :
      ‖flatten Vc + flatten R‖ *
          ‖flatten Vc + flatten R‖ =
        ‖flatten Vc‖ * ‖flatten Vc‖ +
          ‖flatten R‖ * ‖flatten R‖ := by
    -- Orthogonality gives the Hilbert-space Pythagoras identity in the flattened owner.
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hmul_le :
      ‖flatten Vc‖ * ‖flatten Vc‖ ≤
        ‖flatten V‖ * ‖flatten V‖ := by
    -- The residual norm contributes a nonnegative term, so the candidate norm square is minimal.
    calc
      ‖flatten Vc‖ * ‖flatten Vc‖ ≤
          ‖flatten Vc‖ * ‖flatten Vc‖ +
            ‖flatten R‖ * ‖flatten R‖ := by
        exact le_add_of_nonneg_right (mul_self_nonneg ‖flatten R‖)
      _ = ‖flatten Vc + flatten R‖ *
            ‖flatten Vc + flatten R‖ := by
        symm
        exact hpyth
      _ = ‖flatten V‖ * ‖flatten V‖ := by
        rw [← hflatten_add]
  have hnorm_flat :
      ‖flatten Vc‖ ≤ ‖flatten V‖ := by
    -- Since both norms are nonnegative reals, the squared inequality descends to the norms.
    have habs :
        |‖flatten Vc‖| ≤ |‖flatten V‖| :=
      (abs_le_iff_mul_self_le).2 hmul_le
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using habs
  -- Translate the Hilbert norm comparison to Frobenius norms.
  calc
    Vc.frobeniusNorm = ‖flatten Vc‖ := frobeniusNorm_eq_flatten_norm Vc
    _ ≤ ‖flatten V‖ := hnorm_flat
    _ = V.frobeniusNorm := by
      symm
      exact frobeniusNorm_eq_flatten_norm V

/-- For linearly independent sites, the inverse-Gram tensor is a symmetric interpolant of the
given data and minimizes the Frobenius norm over the symmetric interpolants. -/
theorem interpolant_mem_and_isMinOn
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p))
    (hlin : LinearIndependent ℝ s) :
    let Vc := interpolant s β
    Vc ∈ feasibleSet s β ∧
      IsMinOn (fun V ↦ V.frobeniusNorm) (feasibleSet s β) Vc := by
  refine ⟨interpolant_mem s β hlin, ?_⟩
  exact interpolant_isMinOn s β hlin

end Tensor4.Quartic
