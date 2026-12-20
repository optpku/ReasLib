/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem

/-!
# Weighted trust-region subproblems

A symmetric quadratic model with gradient `g` and Hessian approximation `B`
is minimized over the ellipsoid `‖D s‖ ≤ Δ`, where `D` has a stored inverse.
Under `y = D s` the feasible set becomes the Euclidean ball of radius `Δ`,
the gradient becomes `D⁻ᵀ g`, and the Hessian approximation becomes
`D⁻ᵀ B D⁻¹`. The change of variables preserves model values and transports
minimizers in both directions.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- A generalized trust-region subproblem on `ℝ^n` consists of the model value `f`, the
gradient `g`, a symmetric Hessian approximation `B`, an explicit invertible scaling matrix `D`,
and a positive trust-region radius `Δ`. -/
structure GeneralizedTrustRegionSubproblem (n : ℕ) where
  fAtCenter : ℝ
  gradient : EuclideanSpace ℝ (Fin n)
  hessianApprox : Matrix (Fin n) (Fin n) ℝ
  hessianApprox_symm : hessianApprox.IsSymm
  scalingMatrix : Matrix (Fin n) (Fin n) ℝ
  scalingMatrixInv : Matrix (Fin n) (Fin n) ℝ
  scalingMatrix_mul_inv : scalingMatrix * scalingMatrixInv = 1
  scalingMatrixInv_mul : scalingMatrixInv * scalingMatrix = 1
  radius : ℝ
  radius_pos : 0 < radius

/-- The quadratic model attached to the generalized trust-region subproblem is
`f + gᵀ s + (1 / 2) sᵀ B s`. -/
def GeneralizedTrustRegionSubproblem.quadraticModel
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.fAtCenter + dotProduct P.gradient.ofLp s.ofLp +
    (1 / 2 : ℝ) * dotProduct s.ofLp (P.hessianApprox.mulVec s.ofLp)

/-- Expanding the quadratic model gives the coordinate formula
`f + gᵀ s + (1 / 2) sᵀ B s`. -/
theorem GeneralizedTrustRegionSubproblem.quadraticModel_eq
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    P.quadraticModel s =
      P.fAtCenter + dotProduct P.gradient.ofLp s.ofLp +
        (1 / 2 : ℝ) * dotProduct s.ofLp (P.hessianApprox.mulVec s.ofLp) :=
  rfl

/-- The weighted norm in the constraint is `‖D s‖₂`. -/
def GeneralizedTrustRegionSubproblem.weightedNorm
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Matrix.toEuclideanLin P.scalingMatrix s‖

/-- Expanding `weightedNorm` gives the scaled Euclidean norm `‖D s‖₂`. -/
theorem GeneralizedTrustRegionSubproblem.weightedNorm_eq
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    P.weightedNorm s = ‖Matrix.toEuclideanLin P.scalingMatrix s‖ :=
  rfl

/-- The feasible set of the generalized trust-region subproblem is the ellipsoid
`‖D s‖₂ ≤ Δ`. -/
def GeneralizedTrustRegionSubproblem.feasibleSet
    (P : GeneralizedTrustRegionSubproblem n) : Set (EuclideanSpace ℝ (Fin n)) :=
  { s | P.weightedNorm s ≤ P.radius }

/-- Membership in the feasible set is exactly the weighted trust-region constraint. -/
theorem GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    s ∈ P.feasibleSet ↔ P.weightedNorm s ≤ P.radius :=
  Iff.rfl

/-- A step solves the generalized trust-region subproblem when it is feasible and minimizes the
quadratic model on the feasible set. -/
def GeneralizedTrustRegionSubproblem.IsSolution
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  sStar ∈ P.feasibleSet ∧ IsMinOn P.quadraticModel P.feasibleSet sStar

/-- Unfolding `P.IsSolution sStar` gives feasibility together with the canonical minimizer
predicate `IsMinOn` on the weighted trust region. -/
theorem GeneralizedTrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔ sStar ∈ P.feasibleSet ∧ IsMinOn P.quadraticModel P.feasibleSet sStar :=
  Iff.rfl

/-- Expanding `IsSolution` gives feasibility together with global minimality of the quadratic
model on the weighted trust region. -/
theorem GeneralizedTrustRegionSubproblem.isSolution_iff
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔
      sStar ∈ P.feasibleSet ∧
        ∀ s : EuclideanSpace ℝ (Fin n), s ∈ P.feasibleSet → P.quadraticModel sStar ≤ P.quadraticModel s := by
  rw [isSolution_iff_mem_feasibleSet_and_isMinOn, isMinOn_iff]

/-- The scaling matrix `D` is invertible in the matrix ring
because the problem data stores an explicit two-sided inverse. -/
theorem GeneralizedTrustRegionSubproblem.scalingMatrix_isUnit
    (P : GeneralizedTrustRegionSubproblem n) : IsUnit P.scalingMatrix := by
  -- Repackage the stored inverse data as the ring-theoretic `IsUnit` certificate.
  rw [isUnit_iff_exists_inv]
  exact ⟨P.scalingMatrixInv, P.scalingMatrix_mul_inv⟩

/-- The stored inverse matrix `D⁻¹` is itself invertible. -/
theorem GeneralizedTrustRegionSubproblem.scalingMatrixInv_isUnit
    (P : GeneralizedTrustRegionSubproblem n) : IsUnit P.scalingMatrixInv := by
  -- Swap the two-sided inverse identities to certify that `D⁻¹` is also a unit.
  rw [isUnit_iff_exists_inv]
  exact ⟨P.scalingMatrix, P.scalingMatrixInv_mul⟩

/-- Applying `D` after `D⁻¹` recovers the original
standardized vector. -/
theorem GeneralizedTrustRegionSubproblem.scalingMatrix_mulVec_scalingMatrixInv_mulVec
    (P : GeneralizedTrustRegionSubproblem n) (y : EuclideanSpace ℝ (Fin n)) :
    P.scalingMatrix.mulVec (P.scalingMatrixInv.mulVec y.ofLp) = y.ofLp := by
  -- Push the two matrix actions together and use the stored inverse identity.
  rw [Matrix.mulVec_mulVec, P.scalingMatrix_mul_inv, Matrix.one_mulVec]

/-- Applying `D⁻¹` after `D` recovers the original
weighted-space step. -/
theorem GeneralizedTrustRegionSubproblem.scalingMatrixInv_mulVec_scalingMatrix_mulVec
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    P.scalingMatrixInv.mulVec (P.scalingMatrix.mulVec s.ofLp) = s.ofLp := by
  -- Push the two matrix actions together and use the inverse-on-the-left identity.
  rw [Matrix.mulVec_mulVec, P.scalingMatrixInv_mul, Matrix.one_mulVec]

/-- `standardizeStep s` is the Euclidean-space image of the
raw variable change `y = D s`. -/
def GeneralizedTrustRegionSubproblem.standardizeStep
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin P.scalingMatrix s

/-- `destandardizeStep y` is the Euclidean-space image of the
inverse change of variables `s = D⁻¹ y`. -/
def GeneralizedTrustRegionSubproblem.destandardizeStep
    (P : GeneralizedTrustRegionSubproblem n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin P.scalingMatrixInv y

/-- Standardization really applies `D` to the raw
coordinates. -/
theorem GeneralizedTrustRegionSubproblem.standardizeStep_ofLp
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    (P.standardizeStep s).ofLp = P.scalingMatrix.mulVec s.ofLp :=
  Matrix.ofLp_toLpLin 2 2 P.scalingMatrix s

/-- Destandardization really applies `D⁻¹` to the raw
coordinates. -/
theorem GeneralizedTrustRegionSubproblem.destandardizeStep_ofLp
    (P : GeneralizedTrustRegionSubproblem n) (y : EuclideanSpace ℝ (Fin n)) :
    (P.destandardizeStep y).ofLp = P.scalingMatrixInv.mulVec y.ofLp :=
  Matrix.ofLp_toLpLin 2 2 P.scalingMatrixInv y

/-- The Euclidean norm of the standardized point is exactly
the weighted norm of the original step. -/
theorem GeneralizedTrustRegionSubproblem.norm_standardizeStep_eq_weightedNorm
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    ‖P.standardizeStep s‖ = P.weightedNorm s := by
  -- The standardized point is exactly the Euclidean image `D s`, so both norms are identical.
  rfl

/-- Standardizing after destandardizing returns the original
standardized point. -/
theorem GeneralizedTrustRegionSubproblem.standardizeStep_destandardizeStep
    (P : GeneralizedTrustRegionSubproblem n) (y : EuclideanSpace ℝ (Fin n)) :
    P.standardizeStep (P.destandardizeStep y) = y := by
  -- Compare raw coordinates and collapse the identity `D D⁻¹ = I`.
  apply WithLp.ofLp_injective
  rw [P.standardizeStep_ofLp, P.destandardizeStep_ofLp,
    P.scalingMatrix_mulVec_scalingMatrixInv_mulVec]

/-- Destandardizing after standardizing returns the original
weighted-space step. -/
theorem GeneralizedTrustRegionSubproblem.destandardizeStep_standardizeStep
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    P.destandardizeStep (P.standardizeStep s) = s := by
  -- Compare raw coordinates and collapse the identity `D⁻¹ D = I`.
  apply WithLp.ofLp_injective
  rw [P.destandardizeStep_ofLp, P.standardizeStep_ofLp,
    P.scalingMatrixInv_mulVec_scalingMatrix_mulVec]

/-- Destandardizing a point preserves the standardized
Euclidean norm when measured back in the weighted metric. -/
theorem GeneralizedTrustRegionSubproblem.weightedNorm_destandardizeStep_eq
    (P : GeneralizedTrustRegionSubproblem n) (y : EuclideanSpace ℝ (Fin n)) :
    P.weightedNorm (P.destandardizeStep y) = ‖y‖ := by
  rw [← P.norm_standardizeStep_eq_weightedNorm, P.standardizeStep_destandardizeStep]

/-- Conjugating the symmetric Hessian approximation by the
inverse scaling matrix preserves symmetry. -/
private theorem GeneralizedTrustRegionSubproblem.standardized_hessian_isSymm
    (P : GeneralizedTrustRegionSubproblem n) :
    (P.scalingMatrixInv.transpose * P.hessianApprox * P.scalingMatrixInv).IsSymm := by
  -- The transpose reverses the conjugation, and `B` is already symmetric.
  simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, P.hessianApprox_symm.eq]

/-- The weighted trust-region problem becomes an ordinary
ball-constrained trust-region problem after the change of variables `y = D s`. -/
def GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem
    (P : GeneralizedTrustRegionSubproblem n) : TrustRegionSubproblem n :=
  { fAtCenter := P.fAtCenter
    gradient := WithLp.toLp 2 (P.scalingMatrixInv.transpose.mulVec P.gradient.ofLp)
    hessianApprox := P.scalingMatrixInv.transpose * P.hessianApprox * P.scalingMatrixInv
    hessianApprox_symm := by
      exact GeneralizedTrustRegionSubproblem.standardized_hessian_isSymm P
    radius := P.radius
    radius_pos := P.radius_pos }

/-- The quadratic model is unchanged by the bijective
substitution `y = D s`. -/
theorem GeneralizedTrustRegionSubproblem.quadraticModel_eq_standardized_quadraticModel
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    P.quadraticModel s =
      P.toTrustRegionSubproblem.quadraticModel (P.standardizeStep s) := by
  -- Rewrite the standardized model in raw coordinates and simplify the two conjugated terms.
  rw [GeneralizedTrustRegionSubproblem.quadraticModel_eq, TrustRegionSubproblem.quadraticModel_eq]
  have hLinear :
      dotProduct P.toTrustRegionSubproblem.gradient.ofLp (P.standardizeStep s).ofLp =
        dotProduct P.gradient.ofLp s.ofLp := by
    change dotProduct (P.scalingMatrixInv.transpose.mulVec P.gradient.ofLp)
      (P.standardizeStep s).ofLp = _
    rw [P.standardizeStep_ofLp, dotProduct_comm (P.scalingMatrixInv.transpose.mulVec _),
      Matrix.dotProduct_transpose_mulVec, P.scalingMatrixInv_mulVec_scalingMatrix_mulVec]
  have hQuadratic :
      dotProduct (P.standardizeStep s).ofLp
          (P.toTrustRegionSubproblem.hessianApprox.mulVec (P.standardizeStep s).ofLp) =
        dotProduct s.ofLp (P.hessianApprox.mulVec s.ofLp) := by
    change dotProduct (P.standardizeStep s).ofLp
      ((P.scalingMatrixInv.transpose * P.hessianApprox * P.scalingMatrixInv).mulVec
        (P.standardizeStep s).ofLp) = _
    rw [P.standardizeStep_ofLp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      P.scalingMatrixInv_mulVec_scalingMatrix_mulVec, Matrix.dotProduct_transpose_mulVec,
      P.scalingMatrixInv_mulVec_scalingMatrix_mulVec, dotProduct_comm]
  rw [hLinear, hQuadratic]
  rfl

/-- The weighted feasible set becomes the ordinary
trust-region ball after applying `D`. -/
theorem GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff_standardized_mem_feasibleSet
    (P : GeneralizedTrustRegionSubproblem n) (s : EuclideanSpace ℝ (Fin n)) :
    s ∈ P.feasibleSet ↔ P.standardizeStep s ∈ P.toTrustRegionSubproblem.feasibleSet := by
  -- After standardization, the ball constraint is exactly the same scalar inequality.
  simp [GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff,
    TrustRegionSubproblem.mem_feasibleSet_iff,
    GeneralizedTrustRegionSubproblem.norm_standardizeStep_eq_weightedNorm,
    GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem]

/-- Pulling a standardized feasible point back by `D⁻¹`
recovers a feasible point of the weighted problem. -/
theorem GeneralizedTrustRegionSubproblem.destandardizeStep_mem_feasibleSet_iff
    (P : GeneralizedTrustRegionSubproblem n) (y : EuclideanSpace ℝ (Fin n)) :
    P.destandardizeStep y ∈ P.feasibleSet ↔ y ∈ P.toTrustRegionSubproblem.feasibleSet := by
  -- Pulling back a standardized point replaces `‖D (D⁻¹ y)‖` by `‖y‖`.
  simp [GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff,
    TrustRegionSubproblem.mem_feasibleSet_iff,
    GeneralizedTrustRegionSubproblem.weightedNorm_destandardizeStep_eq,
    GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem]

/-- Solving the weighted problem at `sStar` is equivalent to
solving the standardized ordinary trust-region problem at `yStar = D sStar`. -/
theorem GeneralizedTrustRegionSubproblem.isSolution_iff_standardized_isSolution
    (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔
      P.toTrustRegionSubproblem.IsSolution (P.standardizeStep sStar) := by
  -- Rewrite both owners through `IsMinOn`, then transport comparison points by `D` and `D⁻¹`.
  rw [GeneralizedTrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn,
    TrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn,
    GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff_standardized_mem_feasibleSet,
    isMinOn_iff, isMinOn_iff]
  constructor
  · rintro ⟨hsStar, hmin⟩
    refine ⟨hsStar, ?_⟩
    intro y hy
    -- Pull the standardized comparison point back to the weighted problem.
    simpa [GeneralizedTrustRegionSubproblem.quadraticModel_eq_standardized_quadraticModel,
      P.standardizeStep_destandardizeStep y] using
      hmin (P.destandardizeStep y) ((P.destandardizeStep_mem_feasibleSet_iff y).2 hy)
  · rintro ⟨hsStar, hmin⟩
    refine ⟨hsStar, ?_⟩
    intro s hs
    -- Push the weighted comparison point forward to the standardized problem.
    simpa [GeneralizedTrustRegionSubproblem.quadraticModel_eq_standardized_quadraticModel] using
      hmin (P.standardizeStep s) ((P.mem_feasibleSet_iff_standardized_mem_feasibleSet s).1 hs)
