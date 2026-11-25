module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric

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
