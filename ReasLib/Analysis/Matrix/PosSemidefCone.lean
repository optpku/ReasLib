/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import ReasLib.Analysis.Convex.InnerPolarCone
public import ReasLib.Analysis.Matrix.Symmetric
import ReasLib.LinearAlgebra.Matrix.PosSemidef.Trace

/-!
# The positive semidefinite cone

The positive semidefinite real symmetric matrices form a closed convex cone
that is self-dual for the trace inner product. Testing against rank-one
positive semidefinite matrices recovers the quadratic form criterion for
cone membership. The module also characterizes positive definiteness by strict
positivity of the pairing against nonzero cone elements and defines nonnegative
real powers on the cone.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapters 3 and 5.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open Matrix
open scoped MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-- The positive semidefinite cone consists of the real symmetric matrices whose underlying
matrices satisfy `Matrix.PosSemidef`. -/
@[expose] def positiveSemidefiniteCone (n : ℕ) :
    Set (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  {X | (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef}

/-- The positive semidefinite cone in the space of real symmetric `n × n` matrices. -/
scoped[RealSymmetricMatrixSpace] notation:arg "𝕊^" n:arg "₊" => positiveSemidefiniteCone n

open scoped RealSymmetricMatrixSpace

variable {n : ℕ}

/-- Membership in the positive semidefinite cone is exactly `Matrix.PosSemidef` on the
underlying matrix. -/
@[simp] theorem mem_positiveSemidefiniteCone_iff
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X ∈ 𝕊^n₊ ↔ (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
  Iff.rfl

namespace PositiveSemidefiniteCone

/-- On real symmetric matrices, the inner product induced by the identity matrix is
`(A, B) ↦ Matrix.trace (B.val * A.val)`. -/
private theorem inner_eq_trace_mul (A B : symmetricMatrices n) :
    @inner ℝ _ (InnerProductSpace.toInner
      (self := @Submodule.innerProductSpace ℝ _ _
        ((1 : Matrix (Fin n) (Fin n) ℝ).toMatrixSeminormedAddCommGroup
          Matrix.PosDef.one.posSemidef)
        ((1 : Matrix (Fin n) (Fin n) ℝ).toMatrixInnerProductSpace
          Matrix.PosDef.one.posSemidef) (symmetricMatrices n))) A B =
      Matrix.trace (B.val * A.val) := by
  have hA : A.val.conjTranspose = A.val := A.property
  change Matrix.trace (B.val * 1 * A.val.conjTranspose) = _
  rw [hA, mul_one]

/-- The identity-induced inner product of the symmetric rank-one matrix `xxᵀ` with a
real symmetric matrix `A` is the quadratic form of `A` at `x`. -/
private theorem inner_rankOne_eq_dotProduct_mulVec
    (A : symmetricMatrices n) (x : Fin n → ℝ) :
    @inner ℝ _ (InnerProductSpace.toInner
      (self := @Submodule.innerProductSpace ℝ _ _
        ((1 : Matrix (Fin n) (Fin n) ℝ).toMatrixSeminormedAddCommGroup
          Matrix.PosDef.one.posSemidef)
        ((1 : Matrix (Fin n) (Fin n) ℝ).toMatrixInnerProductSpace
          Matrix.PosDef.one.posSemidef) (symmetricMatrices n)))
      (symmetricRankOne ((EuclideanSpace.equiv (Fin n) ℝ).symm x)) A =
      dotProduct (star x) (A.val.mulVec x) := by
  rw [inner_eq_trace_mul, coe_symmetricRankOne]
  change Matrix.trace (A.val * Matrix.vecMulVec x x) = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, star_trivial]

/-- The positive semidefinite cone in the space of real symmetric `N × N` matrices
is self-dual for the trace inner product induced by the identity matrix. -/
theorem isSelfDual (N : ℕ) :
    @Set.IsSelfDual (symmetricMatrices N)
      (@Submodule.normedAddCommGroup ℝ _ _
        ((1 : Matrix (Fin N) (Fin N) ℝ).toMatrixNormedAddCommGroup Matrix.PosDef.one)
        _ (symmetricMatrices N))
      (@Submodule.innerProductSpace ℝ _ _
        ((1 : Matrix (Fin N) (Fin N) ℝ).toMatrixSeminormedAddCommGroup
          Matrix.PosDef.one.posSemidef)
        ((1 : Matrix (Fin N) (Fin N) ℝ).toMatrixInnerProductSpace
          Matrix.PosDef.one.posSemidef) (symmetricMatrices N))
      {A | A.val.PosSemidef} := by
  rw [@Set.isSelfDual_iff]
  ext A
  constructor
  · intro hA
    rw [@Set.mem_dualCone_iff, @Set.mem_polarCone_iff_forall_inner_nonpos]
    intro B hB
    rw [@inner_neg_right, neg_nonpos, inner_eq_trace_mul]
    exact Matrix.PosSemidef.trace_mul_nonneg hA hB
  · intro hA
    rw [@Set.mem_dualCone_iff, @Set.mem_polarCone_iff_forall_inner_nonpos] at hA
    change A.val.PosSemidef
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg A.property fun x ↦ ?_
    have hx :
        symmetricRankOne ((EuclideanSpace.equiv (Fin N) ℝ).symm x) ∈
          ({B : symmetricMatrices N | B.val.PosSemidef} : Set (symmetricMatrices N)) := by
      change ((symmetricRankOne ((EuclideanSpace.equiv (Fin N) ℝ).symm x) :
        symmetricMatrices N) : Matrix (Fin N) (Fin N) ℝ).PosSemidef
      rw [coe_symmetricRankOne]
      change (Matrix.vecMulVec x x).PosSemidef
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_star_self x
    have htest := hA _ hx
    rwa [@inner_neg_right, neg_nonpos, inner_rankOne_eq_dotProduct_mulVec] at htest

private theorem nnrpow_posSemidef (X : 𝕊^n₊) (p : ℝ≥0) :
    ((X.val : Matrix (Fin n) (Fin n) ℝ) ^ p).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp CFC.nnrpow_nonneg

private theorem nnrpow_mem_symm (X : 𝕊^n₊) (p : ℝ≥0) :
    (X.val : Matrix (Fin n) (Fin n) ℝ) ^ p ∈
      selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  RealSymmetricMatrixSpace.mem_iff_isSymm.mpr
    (Matrix.isHermitian_iff_isSymm.mp (nnrpow_posSemidef X p).isHermitian)

/-- The nonnegative real power of a cone element is its ambient nonunital
continuous-functional-calculus power, regarded as an element of the same cone. -/
@[expose] def nnrpow (X : 𝕊^n₊) (p : ℝ≥0) : 𝕊^n₊ :=
  ⟨⟨(X.val : Matrix (Fin n) (Fin n) ℝ) ^ p, by exact nnrpow_mem_symm X p⟩,
    by exact nnrpow_posSemidef X p⟩

/-- Nonnegative real powers on the positive semidefinite cone are given by `nnrpow`. -/
instance instPowNNReal : Pow (𝕊^n₊) ℝ≥0 where
  pow X p := nnrpow X p

/-- The nonnegative real power notation evaluates to the intrinsic cone power. -/
@[simp] theorem pow_eq_nnrpow (X : 𝕊^n₊) (p : ℝ≥0) :
    X ^ p = nnrpow X p :=
  rfl

/-- The underlying matrix of the intrinsic nonnegative real power is the ambient matrix
power. -/
@[simp] theorem coe_nnrpow (X : 𝕊^n₊) (p : ℝ≥0) :
    ((nnrpow X p).val : Matrix (Fin n) (Fin n) ℝ) =
      (X.val : Matrix (Fin n) (Fin n) ℝ) ^ p :=
  rfl

/-- Coercing a cone element raised to a nonnegative real power to a matrix gives the ambient
matrix power. -/
@[simp] theorem coe_pow (X : 𝕊^n₊) (p : ℝ≥0) :
    ((X ^ p).val : Matrix (Fin n) (Fin n) ℝ) = (X.val : Matrix (Fin n) (Fin n) ℝ) ^ p :=
  rfl

end PositiveSemidefiniteCone

/-- For a symmetric matrix, membership in the positive semidefinite cone is equivalent to
nonnegativity of the quadratic form `u ↦ ⟪Xu, u⟫` on `ℝⁿ`. -/
theorem mem_positiveSemidefiniteCone_iff_inner_nonneg
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X ∈ 𝕊^n₊ ↔ ∀ u : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪(X : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u, u⟫ := by
  rw [mem_positiveSemidefiniteCone_iff, ← Matrix.isPositive_toEuclideanLin_iff,
    LinearMap.isPositive_iff]
  constructor
  · rintro ⟨_, hpos⟩
    exact hpos
  · intro hpos
    -- The symmetry required by operator positivity comes from the carrier.
    exact ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real, hpos⟩

/-- A real symmetric matrix belongs to the positive semidefinite cone exactly when its
coordinate quadratic form is nonnegative on every real vector. -/
private theorem mem_positiveSemidefiniteCone_iff_dotProduct_nonneg
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X ∈ 𝕊^n₊ ↔ ∀ x : Fin n → ℝ,
      0 ≤ x ⬝ᵥ ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
  rw [mem_positiveSemidefiniteCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [star_trivial, (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real,
    true_and]

/-- The positive semidefinite cone is closed in the space of real symmetric `n × n` matrices.
It is the intersection of the closed sets defined by nonnegativity of each coordinate
quadratic-form evaluation. -/
theorem positiveSemidefiniteCone_isClosed (n : ℕ) : IsClosed (𝕊^n₊) := by
  rw [show (𝕊^n₊) =
      ⋂ x : Fin n → ℝ,
        {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) |
          0 ≤ x ⬝ᵥ ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)} by
    ext X
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using
      mem_positiveSemidefiniteCone_iff_dotProduct_nonneg X]
  refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  exact continuous_const.dotProduct (continuous_subtype_val.matrix_mulVec continuous_const)

/-- The positive semidefinite cone in the space of real symmetric `n × n` matrices is convex
over `ℝ`, by closure under addition and nonnegative scalar multiplication. -/
theorem positiveSemidefiniteCone_convex (n : ℕ) : Convex ℝ (𝕊^n₊) := by
  rw [convex_iff_add_mem]
  intro X hX Y hY a b ha hb _
  rw [mem_positiveSemidefiniteCone_iff] at hX hY ⊢
  exact (hX.smul ha).add (hY.smul hb)

/-- The cone of positive semidefinite real symmetric `n × n` matrices is closed and convex. -/
theorem positiveSemidefiniteCone_isClosed_convex (n : ℕ) :
    IsClosed (𝕊^n₊) ∧ Convex ℝ (𝕊^n₊) :=
  ⟨positiveSemidefiniteCone_isClosed n, positiveSemidefiniteCone_convex n⟩

/-- A real symmetric matrix is positive definite exactly when its quadratic form is positive on
every nonzero Euclidean vector. -/
theorem matrix_posDef_iff_forall_inner_pos
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (X : Matrix (Fin n) (Fin n) ℝ).PosDef ↔ ∀ u : EuclideanSpace ℝ (Fin n),
      u ≠ 0 → 0 < ⟪(X : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u, u⟫ := by
  let A : Matrix (Fin n) (Fin n) ℝ := X
  -- Express the Euclidean quadratic form in the coordinates used by `Matrix.PosDef`.
  have hinner (u : EuclideanSpace ℝ (Fin n)) :
      ⟪A.toEuclideanLin u, u⟫ = dotProduct (star u.ofLp) (A *ᵥ u.ofLp) := by
    rw [real_inner_comm, star_trivial]
    exact Matrix.inner_toEuclideanCLM A u u
  change A.PosDef ↔ _
  constructor
  · intro hPos u hu
    have hu' : u.ofLp ≠ 0 := by simpa using hu
    rw [hinner]
    exact hPos.dotProduct_mulVec_pos hu'
  · intro hquad
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real ?_
    intro u hu
    let uE := (EuclideanSpace.equiv (Fin n) ℝ).symm u
    have huE : uE ≠ 0 := by
      intro huE0
      apply hu
      simpa [uE] using congrArg (EuclideanSpace.equiv (Fin n) ℝ) huE0
    have h : 0 < ⟪A.toEuclideanLin uE, uE⟫ := hquad uE huE
    rw [hinner] at h
    exact h
