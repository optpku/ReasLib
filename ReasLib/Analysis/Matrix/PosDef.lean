module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Positive definite real matrices

The inner product induced by a positive definite real matrix, expressed as the
matrix product `xᵀ Q y`.
-/

open Matrix

noncomputable section

variable {n : ℕ}

namespace Matrix

/-- For a positive definite real matrix, the inner product induced by
`Matrix.toInnerProductSpace` agrees with the matrix expression `xᵀ Q y`. -/
public theorem inner_eq_dotProduct_mulVec_of_posDef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    @Inner.inner ℝ (Fin n → ℝ) (Q.toInnerProductSpace hQ.posSemidef).toInner x y =
      dotProduct x (Q.mulVec y) := by
  change dotProduct (Q.mulVec y) x = dotProduct x (Q.mulVec y)
  simp [dotProduct_comm]

end Matrix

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
