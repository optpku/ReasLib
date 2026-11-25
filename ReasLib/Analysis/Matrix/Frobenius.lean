module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius inner product on matrices

The canonical Frobenius inner products on finite real and complex matrices. The real pairing
is the trace pairing `Matrix.trace (Aᵀ * B)` and the sum of entrywise products. Entrywise
complexification preserves the pairing.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

variable {m n : ℕ}

universe u v

namespace Matrix

/-- View a real matrix in the nested `ℓ²` model, grouping entries by row. -/
@[expose] public def frobeniusToLp {ι : Type u} {κ : Type v} (A : Matrix ι κ ℝ) :
    WithLp 2 (ι → WithLp 2 (κ → ℝ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j

/-- The Frobenius pairing on finite real matrices is the inner product of their images
in the nested finite-product `ℓ²` model. -/
@[expose, instance_reducible] public def frobeniusInner
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] : Inner ℝ (Matrix ι κ ℝ) where
  inner A B := inner ℝ (frobeniusToLp A) (frobeniusToLp B)

/-- Finite real matrices with the Frobenius norm and pairing form a real inner product space. -/
@[expose, instance_reducible] public def frobeniusInnerProductSpace
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] :
    InnerProductSpace ℝ (Matrix ι κ ℝ) := by
  refine
    { toInner := frobeniusInner
      norm_sq_eq_re_inner := ?_
      conj_inner_symm := ?_
      add_left := ?_
      smul_left := ?_ }
  · intro A
    -- Transport the Frobenius norm and pairing to the nested `PiLp 2` model.
    change ‖frobeniusToLp A‖ ^ 2 = RCLike.re (inner ℝ (frobeniusToLp A) (frobeniusToLp A))
    exact norm_sq_eq_re_inner (frobeniusToLp A)
  · intro A B
    -- The transported pairing inherits conjugate symmetry from the nested inner product.
    change star (inner ℝ (frobeniusToLp B) (frobeniusToLp A)) =
        inner ℝ (frobeniusToLp A) (frobeniusToLp B)
    exact inner_conj_symm (frobeniusToLp A) (frobeniusToLp B)
  · intro A B C
    -- The rowwise transport preserves addition.
    simpa [frobeniusToLp] using!
      inner_add_left (frobeniusToLp A) (frobeniusToLp B) (frobeniusToLp C)
  · intro A B r
    -- The rowwise transport preserves scalar multiplication.
    simpa [frobeniusToLp] using!
      inner_smul_left (frobeniusToLp A) (frobeniusToLp B) r

namespace Norms.Frobenius

attribute [scoped instance] Matrix.frobeniusInner
attribute [scoped instance] Matrix.frobeniusInnerProductSpace

public section

/-- The Frobenius inner product on finite complex matrices is the pairing in the
nested finite-product ℓ² model. -/
scoped instance frobeniusInnerProductSpaceComplex
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] :
    InnerProductSpace ℂ (Matrix ι κ ℂ) where
  inner A B := inner ℂ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i))
    (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (B i))
  norm_sq_eq_re_inner A :=
    norm_sq_eq_re_inner (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i))
  conj_inner_symm A B :=
    inner_conj_symm (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i))
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (B i))
  add_left A B C :=
    inner_add_left (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i))
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (B i))
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (C i))
  smul_left A B z :=
    inner_smul_left (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (A i))
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (B i)) z

end

end Norms.Frobenius

/-- Entrywise complexification of finite real matrices carries their Frobenius inner product
to its image under `Complex.ofReal`. -/
public theorem frobenius_inner_map_ofReal
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    inner ℂ (A.map Complex.ofReal) (B.map Complex.ofReal) = Complex.ofReal (inner ℝ A B) := by
  -- Expand both Frobenius inner products entrywise and compare the resulting finite sums.
  change inner ℂ
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ Complex.ofReal (Matrix.of.symm A i j))
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ Complex.ofReal (Matrix.of.symm B i j)) =
    Complex.ofReal
      (inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (Matrix.of.symm A i))
        (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (Matrix.of.symm B i)))
  have hstar (x : ℝ) : star (Complex.ofReal x) = Complex.ofReal x := Complex.conj_ofReal x
  simp only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply, hstar, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul]

end Matrix

/-- The Frobenius pairing on real matrices is the trace formula `Tr(Aᵀ B)`, equivalently the sum
of the entrywise products. -/
public theorem trace_transpose_mul_eq_sum_entrywise_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j := by
  rw [show Matrix.trace (Aᵀ * B) = ∑ j, ∑ i, A i j * B i j by
    simp [Matrix.trace, Matrix.mul_apply]]
  rw [Finset.sum_comm]

/-- The Frobenius norm of a real matrix is the square root of the trace of its transpose
multiplied by itself. -/
public theorem frobenius_norm_eq_sqrt_trace_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = √(Matrix.trace (Aᵀ * A)) := by
  rw [Matrix.frobenius_norm_def, trace_transpose_mul_eq_sum_entrywise_mul, Real.sqrt_eq_rpow]
  congr 1
  simp [pow_two]

/-- The trace `Matrix.trace (Aᵀ * A)` is the sum of the squares of the entries of `A`. -/
public theorem trace_transpose_mul_eq_sum_sq_entries (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simpa [pow_two] using
    (trace_transpose_mul_eq_sum_entrywise_mul (A := A) (B := A))

namespace Matrix

/-- The Frobenius inner product of two finite real matrices is the sum of their entrywise
products. -/
public theorem frobenius_inner_eq_sum_mul
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    inner ℝ A B = ∑ i, ∑ j, A i j * B i j := by
  change inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) =
    ∑ i, ∑ j, A i j * B i j
  rw [PiLp.inner_apply]
  have hrow (i : m) :
      inner ℝ (WithLp.toLp 2 fun j ↦ A i j) (WithLp.toLp 2 fun j ↦ B i j) =
        ∑ j, A i j * B i j := by
    simpa [dotProduct, mul_comm] using
      EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) (fun j ↦ B i j)
  simp [hrow]

/-- The Frobenius norm of a finite real matrix is the square root of the sum of the
squares of its entries. -/
public theorem frobenius_norm_eq_sqrt_sum_sq
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, (A i j) ^ (2 : ℕ)) := by
  simp only [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two,
    Real.norm_eq_abs, sq_abs]

/-- Squaring the Frobenius norm of a finite real matrix gives the sum of the
squares of all its entries. -/
public theorem frobenius_norm_sq_eq_sum_sq
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ (2 : ℕ) = ∑ i, ∑ j, A i j ^ (2 : ℕ) := by
  have hnorm :
      ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)) := by
    simpa [Real.sqrt_eq_rpow] using (Matrix.frobenius_norm_def A)
  calc
    ‖A‖ ^ (2 : ℕ) = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)) ^ (2 : ℕ) := by
      rw [hnorm]
    _ = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) := by
      apply Real.sq_sqrt
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    _ = ∑ i, ∑ j, A i j ^ (2 : ℕ) := by
      simp_rw [Real.norm_eq_abs, sq_abs]

/-- The Frobenius inner product on real matrices is the trace pairing `Tr(Bᵀ A)`. -/
public theorem inner_eq_trace_transpose_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    inner ℝ A B = Matrix.trace (Bᵀ * A) := by
  rw [trace_transpose_mul_eq_sum_entrywise_mul]
  change inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) =
    ∑ i, ∑ j, B i j * A i j
  rw [PiLp.inner_apply]
  have hrow :
      ∀ i,
        inner ℝ (WithLp.toLp 2 fun j ↦ A i j) (WithLp.toLp 2 fun j ↦ B i j) =
          ∑ j, B i j * A i j := by
    intro i
    simpa [dotProduct, mul_comm] using
      EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) (fun j ↦ B i j)
  simp [hrow]

/-- The inner product of two real rectangular matrices in the nested `ℓ²` model is the trace
of the transpose of the first matrix multiplied by the second. -/
public theorem frobeniusToLp_inner_eq_trace_transpose_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    inner ℝ (frobeniusToLp A) (frobeniusToLp B) = Matrix.trace (Aᵀ * B) := by
  have h := inner_eq_trace_transpose_mul B A
  change inner ℝ (frobeniusToLp B) (frobeniusToLp A) = Matrix.trace (Aᵀ * B) at h
  exact (real_inner_comm (frobeniusToLp B) (frobeniusToLp A)).trans h

/-- The Frobenius norm of a real rectangular matrix is the square root of the sum of the
squared norms of its entries. -/
public theorem frobenius_norm_eq_sqrt_sum_mul_norm (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ * ‖A i j‖) := by
  simp only [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two, pow_two]

universe w

/-- Left multiplication by a bundled unitary matrix preserves the Frobenius norm
of a finite rectangular matrix over an `RCLike` field. -/
public theorem frobenius_norm_mul_eq_of_unitary
    {n : Type u} {m : Type v} {𝕜 : Type w}
    [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
    (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n m 𝕜) :
    ‖(U : Matrix n n 𝕜) * A‖ = ‖A‖ := by
  have hsum :
      ∑ i, ∑ j, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ) =
        ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by
    calc
      ∑ i : n, ∑ j : m, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ)
          = ∑ j : m, ∑ i : n, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ) := by
              exact
                (Finset.sum_comm :
                  (∑ i : n, ∑ j : m, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ)) =
                    ∑ j : m, ∑ i : n, ‖((U : Matrix n n 𝕜) * A) i j‖ ^ (2 : ℝ))
      _ = ∑ j : m, ∑ i : n, ‖A i j‖ ^ (2 : ℝ) := by
            apply Finset.sum_congr rfl
            intro j _
            have hUnitary :
                ((Matrix.toEuclideanCLM :
                    Matrix n n 𝕜 ≃⋆ₐ[𝕜]
                      (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n))
                  (U : Matrix n n 𝕜)) ∈
                  unitary (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) := by
              exact Unitary.map_mem
                (Matrix.toEuclideanCLM :
                  Matrix n n 𝕜 ≃⋆ₐ[𝕜]
                    (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n))
                U.2
            have hmul_col :
                (U : Matrix n n 𝕜) *ᵥ A.col j = ((U : Matrix n n 𝕜) * A).col j := by
              ext i
              simp [Matrix.mulVec, Matrix.col_apply, Matrix.mul_apply, dotProduct]
            have hcol :
                ‖WithLp.toLp 2 (((U : Matrix n n 𝕜) * A).col j)‖ = ‖WithLp.toLp 2 (A.col j)‖ := by
              simpa only [Matrix.toEuclideanCLM_toLp, hmul_col] using
                ContinuousLinearMap.norm_map_of_mem_unitary hUnitary (WithLp.toLp 2 (A.col j))
            have hsq : ‖WithLp.toLp 2 (((U : Matrix n n 𝕜) * A).col j)‖ ^ 2 = ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
              exact congrArg (fun x : ℝ ↦ x ^ (2 : ℕ)) hcol
            simpa only [PiLp.norm_sq_eq_of_L2, Matrix.col_apply, Real.rpow_two] using hsq
      _ = ∑ i : n, ∑ j : m, ‖A i j‖ ^ (2 : ℝ) := by
            exact
              (Finset.sum_comm : (∑ j : m, ∑ i : n, ‖A i j‖ ^ (2 : ℝ)) =
                ∑ i : n, ∑ j : m, ‖A i j‖ ^ (2 : ℝ))
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, hsum]

/-- If `U` belongs to the unitary group, then left multiplication by `U` preserves
the Frobenius norm of a finite rectangular matrix over an `RCLike` field. -/
public theorem frobenius_norm_mul_eq_of_mem_unitary
    {n : Type u} {m : Type v} {𝕜 : Type w}
    [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n m 𝕜) :
    ‖U * A‖ = ‖A‖ := by
  exact frobenius_norm_mul_eq_of_unitary ⟨U, hU⟩ A

/-- Right multiplication by a unitary matrix preserves the Frobenius norm of a finite
rectangular matrix over an `RCLike` field. -/
public theorem frobenius_norm_right_mul_eq_of_mem_unitary
    {m : Type u} {n : Type v} {𝕜 : Type w}
    [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix m n 𝕜) :
    ‖A * U‖ = ‖A‖ := by
  have hUt : Uᵀ ∈ Matrix.unitaryGroup n 𝕜 := Matrix.transpose_mem_unitaryGroup_iff.mpr hU
  calc
    ‖A * U‖ = ‖(A * U)ᵀ‖ := (Matrix.frobenius_norm_transpose _).symm
    _ = ‖Uᵀ * Aᵀ‖ := by rw [Matrix.transpose_mul]
    _ = ‖Aᵀ‖ := frobenius_norm_mul_eq_of_mem_unitary hUt Aᵀ
    _ = ‖A‖ := Matrix.frobenius_norm_transpose A

/-- The Frobenius distance from `A` to `Uᴴ * B * U` equals the distance from
`U * A * Uᴴ` to `B` when `U` is unitary. -/
public theorem frobenius_norm_sub_unitaryConj_eq
    {n : Type u} {𝕜 : Type w} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) :
    ‖A - Uᴴ * B * U‖ = ‖U * A * Uᴴ - B‖ := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hleft : U * (Uᴴ * B * U) = B * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, one_mul]
  have hright : U * A * Uᴴ * U = U * A := by
    rw [Matrix.mul_assoc (U * A), hU'U, mul_one]
  calc
    ‖A - Uᴴ * B * U‖ = ‖U * (A - Uᴴ * B * U)‖ :=
      (frobenius_norm_mul_eq_of_mem_unitary hU _).symm
    _ = ‖(U * A * Uᴴ - B) * U‖ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hleft, hright]
    _ = ‖U * A * Uᴴ - B‖ := frobenius_norm_right_mul_eq_of_mem_unitary hU _

/-- The squared Frobenius residual to `diagonal d` splits into the squared off-diagonal
residual to `diagonal X.diag` and the sum of the squared diagonal entry errors. -/
public theorem frobenius_norm_sq_sub_diagonal
    {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] (X : Matrix ι ι E) (d : ι → E) :
    ‖X - diagonal d‖ ^ (2 : ℕ) =
      ‖X - diagonal X.diag‖ ^ (2 : ℕ) +
        ∑ i : ι, ‖X i i - d i‖ ^ (2 : ℕ) := by
  have hnormSq (M : Matrix ι ι E) :
      ‖M‖ ^ (2 : ℕ) = ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℕ) := by
    have hnonneg : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) := by
      refine Finset.sum_nonneg ?_
      intro i _
      refine Finset.sum_nonneg ?_
      intro j _
      simp
    -- Rewrite the Frobenius norm through the upstream `rpow (1/2)` formula and square it away.
    rw [Matrix.frobenius_norm_def]
    rw [← Real.sqrt_eq_rpow (∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ))]
    rw [Real.sq_sqrt hnonneg]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    simp
  have hentry (i j : ι) :
      ‖(X - diagonal d) i j‖ ^ (2 : ℕ) =
        ‖(X - diagonal X.diag) i j‖ ^ (2 : ℕ) +
          if i = j then ‖X i i - d i‖ ^ (2 : ℕ) else 0 := by
    -- Separate the diagonal entry from the unchanged off-diagonal entries.
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hdiagSum (i : ι) :
      ∑ j : ι, (if i = j then ‖X i i - d i‖ ^ (2 : ℕ) else 0) =
        ‖X i i - d i‖ ^ (2 : ℕ) := by
    -- Only the diagonal index contributes to the error sum.
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := fun hij => hji hij.symm
      simp [hij]
    · simp
  -- Compare the residuals entrywise and collapse the diagonal error sum.
  calc
    ‖X - diagonal d‖ ^ (2 : ℕ) = ∑ i, ∑ j, ‖(X - diagonal d) i j‖ ^ (2 : ℕ) := hnormSq _
    _ = ∑ i, ∑ j,
          (‖(X - diagonal X.diag) i j‖ ^ (2 : ℕ) +
            if i = j then ‖X i i - d i‖ ^ (2 : ℕ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [hentry i j]
    _ = (∑ i, ∑ j, ‖(X - diagonal X.diag) i j‖ ^ (2 : ℕ)) +
          ∑ i, ∑ j, (if i = j then ‖X i i - d i‖ ^ (2 : ℕ) else 0) := by
            simp_rw [Finset.sum_add_distrib]
    _ = ‖X - diagonal X.diag‖ ^ (2 : ℕ) +
          ∑ i, ∑ j, (if i = j then ‖X i i - d i‖ ^ (2 : ℕ) else 0) := by
            rw [← hnormSq (X - diagonal X.diag)]
    _ = ‖X - diagonal X.diag‖ ^ (2 : ℕ) +
          ∑ i, ‖X i i - d i‖ ^ (2 : ℕ) := by
            refine congrArg (fun t : ℝ => ‖X - diagonal X.diag‖ ^ (2 : ℕ) + t) ?_
            refine Finset.sum_congr rfl ?_
            intro i _
            exact hdiagSum i

/-- If `diagonal d` is at least as close to `X` in Frobenius norm as `diagonal X.diag`, then
`d` is the diagonal of `X`. -/
public theorem eq_diag_of_frobenius_norm_sub_diagonal_le
    {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] (X : Matrix ι ι E) {d : ι → E}
    (hle : ‖X - diagonal d‖ ≤ ‖X - diagonal X.diag‖) :
    d = X.diag := by
  have hsq_le : ‖X - diagonal d‖ ^ (2 : ℕ) ≤ ‖X - diagonal X.diag‖ ^ (2 : ℕ) := by
    -- Square the norm inequality; both sides are nonnegative.
    nlinarith [hle, norm_nonneg (X - diagonal d), norm_nonneg (X - diagonal X.diag)]
  have hsum_nonneg : 0 ≤ ∑ i : ι, ‖X i i - d i‖ ^ (2 : ℕ) := by
    refine Finset.sum_nonneg ?_
    intro i _
    exact sq_nonneg ‖X i i - d i‖
  have hsum_zero : ∑ i : ι, ‖X i i - d i‖ ^ (2 : ℕ) = 0 := by
    -- The diagonal-error sum cannot be positive if `diagonal d` is no farther than the minimizer.
    rw [frobenius_norm_sq_sub_diagonal] at hsq_le
    nlinarith
  ext i
  have hterm_zero : ‖X i i - d i‖ ^ (2 : ℕ) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖X j j - d j‖)).mp hsum_zero i
      (Finset.mem_univ i)
  have hnorm_zero : ‖X i i - d i‖ = 0 := by
    -- Each diagonal error has zero squared norm, hence the error itself vanishes.
    nlinarith [norm_nonneg (X i i - d i), hterm_zero]
  have hentry_zero : X i i - d i = 0 := by
    exact norm_eq_zero.mp hnorm_zero
  have hentry : X i i = d i := by
    rwa [sub_eq_zero] at hentry_zero
  simpa using hentry.symm

end Matrix
