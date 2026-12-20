/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Normed.VectorNorm
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positive definite real matrices

The inner product induced by a positive definite real matrix, expressed as the
matrix product `xᵀ Q y`.
-/

open Matrix
open scoped Matrix

noncomputable section

variable {n : ℕ}

namespace Matrix

/-- Adding a positive scalar multiple of the identity to the Gramian `Kᵀ * K` of a real
rectangular matrix gives a positive definite matrix. -/
public theorem posDef_transpose_mul_self_add_smul_one
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (α : ℝ) (hα_pos : 0 < α) :
    (Kᵀ * K + α • (1 : Matrix n n ℝ)).PosDef := by
  -- Combine the positive semidefinite Gramian with the positive definite scalar shift.
  have hgram : (Kᵀ * K).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self K
  have hshift : (α • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.smul Matrix.PosDef.one hα_pos
  simpa [add_comm] using hshift.add_posSemidef hgram

/-- The inner product on real coordinate vectors induced by a positive definite matrix
through `Matrix.toInnerProductSpace`. -/
public abbrev qInner (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (x y : Fin n → ℝ) : ℝ :=
  @Inner.inner ℝ (Fin n → ℝ) (Q.toInnerProductSpace hQ.posSemidef).toInner x y

/-- For a positive definite real matrix, the inner product induced by
`Matrix.toInnerProductSpace` agrees with the matrix expression `xᵀ Q y`. -/
public theorem inner_eq_dotProduct_mulVec_of_posDef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    @Inner.inner ℝ (Fin n → ℝ) (Q.toInnerProductSpace hQ.posSemidef).toInner x y =
      dotProduct x (Q.mulVec y) := by
  change dotProduct (Q.mulVec y) x = dotProduct x (Q.mulVec y)
  simp [dotProduct_comm]

end Matrix

/-- The inner product induced by a positive definite real matrix agrees with
the matrix formula `xᵀ Q y`. -/
public theorem qInner_eq_dotProduct_mulVec_of_posDef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    Q.qInner hQ x y = dotProduct x (Q.mulVec y) := by
  simpa [Matrix.qInner] using inner_eq_dotProduct_mulVec_of_posDef Q hQ x y

namespace Matrix

/-- The norm on real coordinate vectors induced by a positive definite matrix. -/
public abbrev qNorm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (x : Fin n → ℝ) : ℝ :=
  @Norm.norm (Fin n → ℝ) (Q.toNormedAddCommGroup hQ).toNorm x

end Matrix

/-- The norm induced by a positive definite real matrix is the square root of
its quadratic form. -/
public theorem norm_eq_sqrt_dotProduct_mulVec_of_posDef
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ x = √(dotProduct x (Q.mulVec x)) := by
  have h_norm := @norm_eq_sqrt_real_inner (Fin n → ℝ)
    (Q.toNormedAddCommGroup hQ).toSeminormedAddCommGroup
    (Q.toInnerProductSpace hQ.posSemidef) x
  rw [Matrix.inner_eq_dotProduct_mulVec_of_posDef Q hQ x x] at h_norm
  exact h_norm

/-- The ellipsoid function of a real square matrix maps each vector to the square root of its
quadratic form. For a positive definite matrix this is a vector norm. -/
@[expose] public def ellipsoidNorm (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun x ↦ Real.sqrt (x ⬝ᵥ (A *ᵥ x))

/-- The ellipsoid norm is given by `sqrt (xᵀ A x)`. -/
public theorem ellipsoidNorm_eq_sqrt_dotProduct_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ellipsoidNorm A x = Real.sqrt (x ⬝ᵥ (A *ᵥ x)) :=
  rfl

/-- With `hA : A.PosDef`, the ellipsoid norm is a vector norm on `ℝ^n`. -/
public theorem ellipsoidNorm_isVectorNorm (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    IsVectorNorm (ellipsoidNorm A) := by
  have hnorm (x : Fin n → ℝ) : ellipsoidNorm A x = A.qNorm hA x :=
    (norm_eq_sqrt_dotProduct_mulVec_of_posDef A hA x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    -- Nonnegativity is inherited from the canonical norm attached to `A`.
    rw [hnorm x]
    exact
      (@norm_nonneg (Fin n → ℝ)
        ((A.toNormedAddCommGroup hA).toNormedAddGroup.toSeminormedAddGroup) x)
  · intro x
    -- Zero detection is inherited from the canonical norm attached to `A`.
    rw [hnorm x]
    exact
      (@norm_eq_zero (Fin n → ℝ) ((A.toNormedAddCommGroup hA).toNormedAddGroup) x)
  · intro a x
    -- Absolute homogeneity follows directly from the quadratic-form formula.
    calc
      ellipsoidNorm A (a • x)
          = Real.sqrt (a ^ 2 * (x ⬝ᵥ (A *ᵥ x))) := by
              simp only [ellipsoidNorm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
                smul_eq_mul, pow_two, mul_assoc]
      _ = Real.sqrt (a ^ 2) * Real.sqrt (x ⬝ᵥ (A *ᵥ x)) := by
            rw [Real.sqrt_mul (sq_nonneg a)]
      _ = |a| * ellipsoidNorm A x := by
            rw [Real.sqrt_sq_eq_abs, ellipsoidNorm]
  · intro x y
    -- The triangle inequality is inherited from the canonical norm attached to `A`.
    rw [hnorm (x + y), hnorm x, hnorm y]
    exact
      (@norm_add_le (Fin n → ℝ)
        ((A.toNormedAddCommGroup hA).toNormedAddGroup.toSeminormedAddGroup) x y)

/-- The square of the norm induced by a positive definite real matrix equals
its quadratic form. -/
public theorem qNorm_sq_eq_dotProduct_mulVec_self
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ x ^ (2 : ℕ) = dotProduct x (Q.mulVec x) := by
  have hnorm : Q.qNorm hQ x = √(dotProduct x (Q.mulVec x)) :=
    norm_eq_sqrt_dotProduct_mulVec_of_posDef Q hQ x
  rw [hnorm]
  exact Real.sq_sqrt (hQ.posSemidef.dotProduct_mulVec_nonneg x)

/-- The square of the norm induced by a positive definite real matrix equals
the inner self-pairing induced by that matrix. -/
public theorem qNorm_sq_eq_qInner_self
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ x ^ (2 : ℕ) =
      @Inner.inner ℝ (Fin n → ℝ) (Q.toInnerProductSpace hQ.posSemidef).toInner x x := by
  rw [Matrix.inner_eq_dotProduct_mulVec_of_posDef Q hQ x x]
  exact qNorm_sq_eq_dotProduct_mulVec_self Q hQ x

/-- The set of positive semidefinite real `n × n` matrices. -/
@[expose] public def positiveSemidefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef

/-- The set of positive definite real `n × n` matrices. -/
@[expose] public def positiveDefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosDef

/-- The set of real `n × n` matrices whose negations are positive semidefinite. -/
@[expose] public def negativeSemidefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosSemidef

/-- The set of real `n × n` matrices whose negations are positive definite. -/
@[expose] public def negativeDefiniteMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosDef

/-- A real matrix belongs to `𝕊_+^n` exactly when it is positive semidefinite. -/
public theorem mem_positiveSemidefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveSemidefiniteMatrices n ↔ A.PosSemidef :=
  Iff.rfl

/-- A real matrix belongs to `𝕊_{++}^n` exactly when it is positive definite. -/
public theorem mem_positiveDefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveDefiniteMatrices n ↔ A.PosDef :=
  Iff.rfl

/-- A real matrix belongs to `𝕊_-^n` exactly when its negation is positive semidefinite. -/
public theorem mem_negativeSemidefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeSemidefiniteMatrices n ↔ (-A).PosSemidef :=
  Iff.rfl

/-- A real matrix belongs to `𝕊_{--}^n` exactly when its negation is positive definite. -/
public theorem mem_negativeDefiniteMatrices_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeDefiniteMatrices n ↔ (-A).PosDef :=
  Iff.rfl

namespace Matrix

/-- A negative definite real square matrix is symmetric. -/
public theorem isSymm_of_mem_negativeDefiniteMatrices {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ negativeDefiniteMatrices n) : A.IsSymm :=
  isSymm_neg_iff.mp
    (isHermitian_iff_isSymm.mp ((mem_negativeDefiniteMatrices_iff A).mp hA).isHermitian)

/-- A negative definite real square matrix is negative semidefinite. -/
public theorem mem_negativeSemidefiniteMatrices_of_mem_negativeDefiniteMatrices
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ negativeDefiniteMatrices n) :
    A ∈ negativeSemidefiniteMatrices n :=
  (mem_negativeSemidefiniteMatrices_iff A).mpr
    ((mem_negativeDefiniteMatrices_iff A).mp hA).posSemidef

/-- A negative semidefinite real square matrix is symmetric. -/
public theorem isSymm_of_mem_negativeSemidefiniteMatrices {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ negativeSemidefiniteMatrices n) : A.IsSymm :=
  isSymm_neg_iff.mp
    (isHermitian_iff_isSymm.mp ((mem_negativeSemidefiniteMatrices_iff A).mp hA).isHermitian)

/-- An indefinite real square matrix is symmetric and is neither positive semidefinite
nor negative semidefinite. -/
@[expose] public def Indefinite (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ¬ A.PosSemidef ∧ A ∉ negativeSemidefiniteMatrices n

/-- Indefiniteness of a real square matrix is classically decidable. -/
public instance instDecidableIndefinite (A : Matrix (Fin n) (Fin n) ℝ) :
    Decidable A.Indefinite :=
  Classical.propDecidable _

/-- A real square matrix is indefinite exactly when it is symmetric and belongs to
neither of the positive and negative semidefinite classes. -/
@[simp] public theorem indefinite_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A.Indefinite ↔ A.IsSymm ∧ ¬ A.PosSemidef ∧ A ∉ negativeSemidefiniteMatrices n :=
  Iff.rfl

namespace Indefinite

/-- An indefinite real square matrix is symmetric. -/
public theorem isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.Indefinite) : A.IsSymm :=
  (indefinite_iff.mp hA).1

/-- An indefinite real square matrix is not positive semidefinite. -/
public theorem not_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.Indefinite) :
    ¬ A.PosSemidef :=
  (indefinite_iff.mp hA).2.1

/-- An indefinite real square matrix is not negative semidefinite. -/
public theorem not_negSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.Indefinite) :
    A ∉ negativeSemidefiniteMatrices n :=
  (indefinite_iff.mp hA).2.2

/-- An indefinite real square matrix cannot be positive definite. -/
public theorem not_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.Indefinite) : ¬ A.PosDef := by
  intro hPosDef
  exact hA.not_posSemidef hPosDef.posSemidef

/-- An indefinite real square matrix cannot be negative definite. -/
public theorem not_negDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.Indefinite) :
    A ∉ negativeDefiniteMatrices n := by
  intro hNegDef
  exact hA.not_negSemidef (mem_negativeSemidefiniteMatrices_of_mem_negativeDefiniteMatrices hNegDef)

end Indefinite

end Matrix

/-- Every positive definite real matrix is positive semidefinite. -/
public theorem positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices (n : ℕ) :
    positiveDefiniteMatrices n ⊆ positiveSemidefiniteMatrices n :=
  fun _ hA ↦ hA.posSemidef

/-- Every positive semidefinite real matrix belongs to the symmetric matrix space `𝕊^n`. -/
public theorem positiveSemidefiniteMatrices_subset_symmetricMatrices (n : ℕ) :
    positiveSemidefiniteMatrices n ⊆
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro A hA
  change IsSelfAdjoint A
  exact hA.isHermitian.isSelfAdjoint

/-- Every vector in the range of a positive-semidefinite real matrix has a unique
preimage that also belongs to that range. -/
public theorem quadratic_positive_semidefinite_range_preimage_existsUnique
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (y : (EuclideanSpace ℝ (Fin n)))
    (hy : y ∈ LinearMap.range A.toEuclideanLin) :
    ∃! x : (EuclideanSpace ℝ (Fin n)), x ∈ LinearMap.range A.toEuclideanLin ∧ A *ᵥ x = y := by
  have hsymm : A.toEuclideanLin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff).2 hA.isHermitian
  rcases hy with ⟨x0, rfl⟩
  obtain ⟨xRange, hxRange, z, hzOrth, hx0⟩ :=
    (LinearMap.range A.toEuclideanLin).exists_add_mem_mem_orthogonal x0
  have hzKer : z ∈ LinearMap.ker A.toEuclideanLin := by
    simpa [hsymm.orthogonal_range] using hzOrth
  have hzZero : A.toEuclideanLin z = 0 := LinearMap.mem_ker.mp hzKer
  have hxRangeEq : A *ᵥ xRange.ofLp = (A.toEuclideanLin x0).ofLp := by
    have hxRangeEqEuclid : A.toEuclideanLin xRange = A.toEuclideanLin x0 := by
      -- The orthogonal complement component lies in the kernel, so only the range part matters.
      calc
        A.toEuclideanLin xRange = A.toEuclideanLin xRange + A.toEuclideanLin z := by
          rw [hzZero, add_zero]
        _ = A.toEuclideanLin (xRange + z) := by
          rw [LinearMap.map_add]
        _ = A.toEuclideanLin x0 := by
          rw [hx0]
    simpa using congrArg WithLp.ofLp hxRangeEqEuclid
  refine ⟨xRange, ⟨hxRange, hxRangeEq⟩, ?_⟩
  intro x hx
  have hdisj : Disjoint (LinearMap.range A.toEuclideanLin) (LinearMap.ker A.toEuclideanLin) := by
    simpa [hsymm.orthogonal_range] using (LinearMap.range A.toEuclideanLin).orthogonal_disjoint
  have hsubRange : x - xRange ∈ LinearMap.range A.toEuclideanLin := by
    exact sub_mem hx.1 hxRange
  have hsubKer : x - xRange ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    -- Equal images force the difference to lie in the kernel.
    calc
      A.toEuclideanLin (x - xRange) = A.toEuclideanLin x - A.toEuclideanLin xRange := by
        rw [LinearMap.map_sub]
      _ = 0 := by
        ext i
        simp [hx.2, hxRangeEq]
  have hsubZero : x - xRange = 0 := by
    have hsubMem :
        x - xRange ∈ LinearMap.range A.toEuclideanLin ⊓ LinearMap.ker A.toEuclideanLin :=
      ⟨hsubRange, hsubKer⟩
    have hbot :
        LinearMap.range A.toEuclideanLin ⊓ LinearMap.ker A.toEuclideanLin = ⊥ :=
      disjoint_iff.mp hdisj
    have hbotMem : x - xRange ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      simpa [hbot] using hsubMem
    simpa using hbotMem
  exact sub_eq_zero.mp hsubZero

namespace Matrix.PosSemidef

/-- A matrix equal to a nonnegative real scalar multiple of a positive
semidefinite real matrix is positive semidefinite. -/
public theorem of_eq_smul_nonneg
    {ι : Type*}
    {a : ℝ}
    {A B : Matrix ι ι ℝ}
    (hA : A = a • B)
    (ha : 0 ≤ a)
    (hB : B.PosSemidef) :
    A.PosSemidef := by
  rw [hA]
  exact hB.smul ha

end Matrix.PosSemidef

end

public section

noncomputable section

namespace Matrix

universe u

section Inner

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The `A`-energy pairing on `EuclideanSpace ℝ n` is the inner product from the canonical
structure induced by the positive semidefinite matrix `A`. The pairing may be degenerate. -/
@[expose] def energyInner (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (f₁ f₂ : EuclideanSpace ℝ n) : ℝ :=
  (A.toInnerProductSpace hA).inner (fun i ↦ f₁ i) (fun i ↦ f₂ i)

end Inner

section Norm

variable {n : Type u} [Fintype n]

/-- The `A`-energy norm on `EuclideanSpace ℝ n`, defined from the canonical norm induced by
the positive-definite matrix `A`. -/
@[expose] def energyNorm (A : Matrix n n ℝ) (hA : A.PosDef) (f : EuclideanSpace ℝ n) : ℝ :=
  (A.toNormedAddCommGroup hA).norm (fun i ↦ f i)

end Norm

namespace Energy

/-- Scoped notation for the `A`-energy inner product `⟪f₁, f₂⟫_[A, hA]`. -/
scoped notation "⟪" f₁ ", " f₂ "⟫_[" A ", " hA "]" =>
  Matrix.energyInner A hA f₁ f₂

/-- Scoped notation for the `A`-energy norm `‖f‖_[A, hA]`. -/
scoped notation:max "‖" f "‖_[" A ", " hA "]" =>
  Matrix.energyNorm A hA f

end Energy

open scoped Matrix.Energy

section InnerFacts

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The energy pairing induced by a positive semidefinite matrix `A` equals the Euclidean
inner product after applying `A` to the first vector. -/
theorem energyInner_eq (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (f₁ f₂ : EuclideanSpace ℝ n) :
    ⟪f₁, f₂⟫_[A, hA] = inner ℝ (A.toEuclideanLin f₁) f₂ := by
  have htoEuclidean :
      (A.toEuclideanLin f₂).ofLp = A *ᵥ f₂.ofLp := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLin'_apply] using
      (Matrix.ofLp_toLpLin (p := 2) (q := 2) A f₂)
  have hsymm : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  -- Identify the induced inner product with `⟪f₁, A f₂⟫` and use self-adjointness of `A`.
  calc
    ⟪f₁, f₂⟫_[A, hA] = inner ℝ f₁ (A.toEuclideanLin f₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, htoEuclidean]
      rfl
    _ = inner ℝ (A.toEuclideanLin f₁) f₂ := by
      symm
      exact hsymm f₁ f₂

end InnerFacts

section NormFacts

variable {n : Type u} [Fintype n]

/-- The `A`-energy norm is the square root of the `A`-energy inner product of a
vector with itself. -/
theorem energyNorm_eq_sqrt_energyInner (A : Matrix n n ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    ‖f‖_[A, hA] = Real.sqrt ⟪f, f⟫_[A, hA.posSemidef] := by
  -- This is the defining relation for the norm induced by `A`.
  rfl

end NormFacts

end Matrix

namespace Matrix.PosDef

variable {n : ℕ}

/-- Real coordinate vectors with the norm and inner product induced by the positive definite
matrix `A`. -/
@[expose] def WeightedSpace (_A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :=
  Fin n → ℝ

/-- The normed additive group on the weighted coordinates uses the norm induced by `A`. -/
instance instNormedAddCommGroupWeightedSpace
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    NormedAddCommGroup (WeightedSpace A) :=
  Matrix.toNormedAddCommGroup A.1 A.2

/-- The weighted coordinates use the inner product induced by `A` and its associated norm. -/
instance instInnerProductSpaceWeightedSpace
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    InnerProductSpace ℝ (WeightedSpace A) :=
  Matrix.toInnerProductSpace A.1 A.2.posSemidef

/-- The linear equivalence from weighted coordinates to ordinary real coordinate vectors sends
each vector to the same coordinates. -/
@[expose] def weightedSpaceEquiv (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    WeightedSpace A ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.refl ℝ (Fin n → ℝ)

/-- The weighted coordinate space is finite dimensional over the reals. -/
instance instFiniteDimensionalWeightedSpace
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    FiniteDimensional ℝ (WeightedSpace A) :=
  FiniteDimensional.of_injective (weightedSpaceEquiv A).toLinearMap
    (weightedSpaceEquiv A).injective

/-- The metric induced by a positive definite matrix on real coordinates is complete. -/
instance instCompleteSpaceWeightedSpace (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    CompleteSpace (WeightedSpace A) :=
  FiniteDimensional.complete ℝ (WeightedSpace A)

/-- The continuous linear equivalence from Euclidean space to the space with the inner
product induced by a positive definite matrix `A` preserves coordinate tuples. -/
@[expose] def weightedSpaceCoordEquiv (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] WeightedSpace A :=
  ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    (weightedSpaceEquiv A).symm).toContinuousLinearEquiv

/-- The weighted image of a Euclidean vector has the same ordinary coordinates as the vector. -/
theorem weightedSpaceCoordEquiv_apply
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x : EuclideanSpace ℝ (Fin n)) :
    weightedSpaceEquiv A (weightedSpaceCoordEquiv A x) = EuclideanSpace.equiv (Fin n) ℝ x :=
  (weightedSpaceEquiv A).apply_symm_apply _

/-- The inner product induced by a positive definite real matrix on two coordinate vectors. -/
abbrev weightedInner (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (x y : Fin n → ℝ) : ℝ :=
  A.1.qInner A.2 x y

/-- The norm induced by a positive definite real matrix on a coordinate vector. -/
abbrev weightedNorm (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (x : Fin n → ℝ) : ℝ :=
  A.1.qNorm A.2 x

/-- The weighted inner product of `x` and `y` is the dot product of `A x` and `y`. -/
theorem inner_eq_dotProduct_mulVec (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (x y : Fin n → ℝ) :
    weightedInner A x y = dotProduct (A.1 *ᵥ x) y := by
  change dotProduct (A.1 *ᵥ y) x = dotProduct (A.1 *ᵥ x) y
  rw [dotProduct_comm (A.1 *ᵥ y) x, dotProduct_mulVec, ← mulVec_transpose,
    ← conjTranspose_eq_transpose_of_trivial A.1, A.2.isHermitian.eq]

/-- The weighted norm of `x` is the square root of the dot product of `A x` and `x`. -/
theorem norm_eq_sqrt_mulVec_dotProduct (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (x : Fin n → ℝ) :
    weightedNorm A x = Real.sqrt (dotProduct (A.1 *ᵥ x) x) := by
  rw [dotProduct_comm (A.1 *ᵥ x) x]
  exact norm_eq_sqrt_dotProduct_mulVec_of_posDef A.1 A.2 x

/-- The weighted norm of the coordinates of a Euclidean vector is the square root of
the Euclidean inner product of its image under the matrix with the vector itself. -/
theorem norm_coordEquiv_eq_sqrt_inner_toEuclideanLin
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm A (EuclideanSpace.equiv (Fin n) ℝ x) =
      Real.sqrt (inner ℝ (A.1.toEuclideanLin x) x) := by
  change A.1.energyNorm A.2 x = Real.sqrt (inner ℝ (A.1.toEuclideanLin x) x)
  rw [energyNorm_eq_sqrt_energyInner, energyInner_eq]

/-- The weighted norm for the identity matrix agrees with the Euclidean norm after
transporting coordinates by `EuclideanSpace.equiv`. -/
theorem one_norm_coordEquiv_eq (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm ⟨(1 : Matrix (Fin n) (Fin n) ℝ), PosDef.one⟩
      (EuclideanSpace.equiv (Fin n) ℝ x) = ‖x‖ := by
  rw [norm_eq_sqrt_mulVec_dotProduct, EuclideanSpace.norm_eq x]
  simp [dotProduct, pow_two]


/-- An invertible real square matrix acts on Euclidean space with positive lower and upper
norm bounds that hold uniformly for all vectors. -/
private theorem isUnit_exists_euclidean_bounds
    (B : Matrix (Fin n) (Fin n) ℝ) (hBunit : IsUnit B) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ y : EuclideanSpace ℝ (Fin n),
        c₁ * ‖y‖ ≤ ‖B.toEuclideanLin y‖ ∧ ‖B.toEuclideanLin y‖ ≤ c₂ * ‖y‖ := by
  -- Bound the image from below by injectivity and from above by continuity.
  have hBinj : Function.Injective B.toEuclideanLin := by
    intro x y hxy
    have hcoords : B *ᵥ x.ofLp = B *ᵥ y.ofLp :=
      congrArg WithLp.ofLp hxy
    have hmulVec_inj : Function.Injective B.mulVec := mulVec_injective_iff_isUnit.mpr hBunit
    exact congrArg (WithLp.toLp 2) (hmulVec_inj hcoords)
  obtain ⟨K, hKpos, hanti⟩ := B.toEuclideanLin.injective_iff_antilipschitz.mp hBinj
  obtain ⟨C, hCpos, hC⟩ := (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B).bound
  have hKpos' : 0 < (K : ℝ) := by exact_mod_cast hKpos
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKpos', C, hCpos, ?_⟩
  intro y
  constructor
  · have hle : ‖y‖ ≤ (K : ℝ) * ‖B.toEuclideanLin y‖ := by
      simpa only [dist_eq_norm, map_zero, sub_zero] using hanti.le_mul_dist y 0
    exact (inv_mul_le_iff₀ hKpos').2 hle
  · exact hC y

/-- If `A = Bᵀ B` for real square matrices, the square root of the quadratic form of `A`
at `x` equals the Euclidean norm of `Bx`. -/
private theorem sqrt_inner_eq_euclidean_image_norm
    (A B : Matrix (Fin n) (Fin n) ℝ) (hAeq : A = Bᴴ * B) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (inner ℝ (A.toEuclideanLin x) x) = ‖B.toEuclideanLin x‖ := by
  rw [hAeq, ← star_eq_conjTranspose]
  change Real.sqrt (inner ℝ (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star B * B) x) x) =
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B x‖
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  exact ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B).apply_norm_eq_sqrt_inner_adjoint_left x).symm

open scoped MatrixOrder in
/-- The weighted norm induced by a positive definite real matrix is bounded above and below
by positive multiples of the identity-induced norm on the same coordinate space. -/
theorem exists_weightedNorm_bounds (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x : Fin n → ℝ,
        c₁ * weightedNorm ⟨(1 : Matrix (Fin n) (Fin n) ℝ), PosDef.one⟩ x ≤ weightedNorm A x ∧
        weightedNorm A x ≤ c₂ * weightedNorm ⟨(1 : Matrix (Fin n) (Fin n) ℝ), PosDef.one⟩ x := by
  -- Factor the positive definite matrix as a Gram matrix of an invertible factor.
  obtain ⟨B, hBunit, hAeq⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp A.2.isStrictlyPositive
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := isUnit_exists_euclidean_bounds B hBunit
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro x
  let y := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  have hy_coord : EuclideanSpace.equiv (Fin n) ℝ y = x :=
    (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply x
  -- Transport the two coordinate norms to Euclidean space.
  rw [← hy_coord, one_norm_coordEquiv_eq, norm_coordEquiv_eq_sqrt_inner_toEuclideanLin,
    sqrt_inner_eq_euclidean_image_norm A.1 B hAeq]
  exact hbounds y

/-- For a positive definite real matrix `A`, the square root of its Euclidean quadratic
form `⟪Ax, x⟫` is bounded above and below by positive multiples of the Euclidean norm of `x`. -/
theorem exists_sqrt_inner_bounds (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x : EuclideanSpace ℝ (Fin n),
        c₁ * ‖x‖ ≤ Real.sqrt (inner ℝ (A.toEuclideanLin x) x) ∧
          Real.sqrt (inner ℝ (A.toEuclideanLin x) x) ≤ c₂ * ‖x‖ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hcoord⟩ := exists_weightedNorm_bounds ⟨A, hA⟩
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro x
  simpa only [one_norm_coordEquiv_eq x, norm_coordEquiv_eq_sqrt_inner_toEuclideanLin ⟨A, hA⟩ x]
    using hcoord (EuclideanSpace.equiv (Fin n) ℝ x)

end Matrix.PosDef

/-- The Euclidean quadratic form of a positive definite real matrix is bounded above
and below by positive multiples of the squared Euclidean norm. -/
theorem posDef_exists_quadraticForm_bounds {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∃ m > 0, ∃ M > 0,
      ∀ x : EuclideanSpace ℝ (Fin n),
        m * ‖x‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin x) x ∧
          inner ℝ (A.toEuclideanLin x) x ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := Matrix.PosDef.exists_sqrt_inner_bounds A hA
  refine ⟨c₁ ^ 2, by positivity, c₂ ^ 2, by positivity, ?_⟩
  intro x
  obtain ⟨hlower, hupper⟩ := hbounds x
  -- Positive semidefiniteness gives nonnegativity, so squaring removes the square root.
  have hq_nonneg : 0 ≤ inner ℝ (A.toEuclideanLin x) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change 0 ≤ dotProduct x.ofLp (star ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x).ofLp))
    simpa only [ofLp_toEuclideanCLM, star_trivial] using
      hA.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hlower_sq := pow_le_pow_left₀ (mul_nonneg hc₁.le (norm_nonneg x)) hlower 2
  have hupper_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hupper 2
  constructor
  · simpa only [mul_pow, Real.sq_sqrt hq_nonneg] using hlower_sq
  · simpa only [mul_pow, Real.sq_sqrt hq_nonneg] using hupper_sq

namespace Matrix

/-- The domain of positive definite real symmetric matrices. -/
@[expose] public def positiveDefiniteSymmetricMatrices (n : Type*) : Set (Matrix n n ℝ) :=
  {X | X.PosDef}

/-- The positive-definite cone is convex. -/
public theorem positiveDefiniteSymmetricMatrices_convex {n : Type*} :
    Convex ℝ (positiveDefiniteSymmetricMatrices n) := by
  intro X hX Y hY a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_one : b = 1 := by linarith
    simpa [positiveDefiniteSymmetricMatrices, hb_one] using hY
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha_one : a = 1 := by linarith
    simpa [positiveDefiniteSymmetricMatrices, ha_one] using hX
  exact Matrix.PosDef.add (Matrix.PosDef.smul hX ha_pos) (Matrix.PosDef.smul hY hb_pos)

end Matrix
