module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NNNorm

@[expose] public section

open WithLp

namespace Matrix

scoped syntax:max "‖" term "‖[" term "," term "]" : term
scoped macro_rules
  | `(‖$A‖[$a,$b]) => `(‖(($A).toLpLin $a $b).toContinuousLinearMap‖)

open scoped Matrix

section

variable {m n : ℕ}

/-- The maximum absolute column sum of a real matrix, as a real number. -/
def maxAbsColumnSum (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
    ∑ i : Fin m, ‖A i j‖₊ : NNReal)

/-- The maximum absolute column sum is the real coercion of the finite supremum of the
nonnegative column sums. -/
@[simp] theorem maxAbsColumnSum_eq_sup (A : Matrix (Fin m) (Fin n) ℝ) :
    maxAbsColumnSum A =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊ : NNReal) := rfl

/-- The nonnegative operator norm of a real matrix between coordinate ℓ¹ spaces equals
the supremum of its absolute column sums. -/
theorem induced_l1_opNNNorm_eq_max_column_sum (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(A.toLpLin 1 1).toContinuousLinearMap‖₊ =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊) := by
  -- Work with the nonnegative operator norm so positivity is built into the bounds.
  let φ : WithLp 1 (Fin n → ℝ) →L[ℝ] WithLp 1 (Fin m → ℝ) :=
    (A.toLpLin 1 1).toContinuousLinearMap
  let colSum : Fin n → NNReal := fun j ↦ ∑ i : Fin m, ‖A i j‖₊
  let M : NNReal := (Finset.univ : Finset (Fin n)).sup colSum
  -- Expand the `ℓ¹` norm of `A *ᵥ x`, apply the triangle inequality rowwise,
  -- and then factor out the maximal column sum.
  have h_upper : ∀ x : WithLp 1 (Fin n → ℝ), ‖φ x‖₊ ≤ M * ‖x‖₊ := by
    intro x
    calc
      ‖φ x‖₊ = ∑ i : Fin m, ‖(A *ᵥ x.ofLp) i‖₊ := by
        simp [φ, PiLp.nnnorm_eq_of_L1]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j * x.ofLp j‖₊ := by
        refine Finset.sum_le_sum ?_
        intro i hi
        simpa [Matrix.mulVec] using!
          nnnorm_sum_le (Finset.univ : Finset (Fin n)) (fun j : Fin n ↦ A i j * x.ofLp j)
      _ = ∑ j : Fin n, (∑ i : Fin m, ‖A i j‖₊) * ‖x.ofLp j‖₊ := by
        rw [Finset.sum_comm]
        congr with j
        rw [Finset.sum_mul]
        congr with i
        simp
      _ ≤ ∑ j : Fin n, M * ‖x.ofLp j‖₊ := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have h_col_le : colSum j ≤ M := by
          simpa [M] using
            (Finset.univ : Finset (Fin n)).le_sup (by simp : j ∈ (Finset.univ : Finset (Fin n)))
        simpa using mul_le_mul_left h_col_le ‖x.ofLp j‖₊
      _ = M * ‖x‖₊ := by
        rw [← Finset.mul_sum]
        simp [PiLp.nnnorm_eq_of_L1]
  -- Test the operator on a standard basis vector to recover each column sum.
  have h_lower : M ≤ ‖φ‖₊ := by
    refine Finset.sup_le_iff.mpr ?_
    intro j hj
    let e : WithLp 1 (Fin n → ℝ) := WithLp.toLp 1 (Pi.single j (1 : ℝ))
    have h_image : φ e = WithLp.toLp 1 (A.col j) := by
      simpa [e, φ, Matrix.mulVec_single_one] using
        (Matrix.toLpLin_toLp 1 1 A (Pi.single j (1 : ℝ)))
    have h_col : ‖WithLp.toLp 1 (A.col j)‖₊ = ∑ i : Fin m, ‖A i j‖₊ := by
      simp [PiLp.nnnorm_eq_of_L1, Matrix.col]
    have h_basis : ‖e‖₊ = 1 := by
      simp [e]
    calc
      ∑ i : Fin m, ‖A i j‖₊ = ‖φ e‖₊ := by
        rw [h_image, h_col]
      _ ≤ ‖φ‖₊ * ‖e‖₊ := ContinuousLinearMap.le_opNNNorm φ e
      _ = ‖φ‖₊ := by
        rw [h_basis, mul_one]
  -- The upper and lower bounds identify the exact `ℓ¹` operator norm.
  exact le_antisymm (ContinuousLinearMap.opNNNorm_le_bound φ M h_upper) h_lower

/-- The operator norm of a real matrix between coordinate ℓ¹ spaces equals its maximum
absolute column sum. -/
theorem induced_l1_norm_eq_max_column_sum (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(A.toLpLin 1 1).toContinuousLinearMap‖ = maxAbsColumnSum A := by
  have h_eq : ‖(A.toLpLin 1 1).toContinuousLinearMap‖₊ =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊) :=
    induced_l1_opNNNorm_eq_max_column_sum A
  simpa [maxAbsColumnSum] using congrArg (fun t : NNReal ↦ (t : ℝ)) h_eq

end

section

variable {m n : ℕ}
variable (a b : ENNReal) [Fact (1 ≤ a)] [Fact (1 ≤ b)]
variable (A : Matrix (Fin m) (Fin n) ℝ)

/-- For exponents `a` and `b` at least one, the `b`-norm of a real matrix applied to a
coordinate vector is bounded by the induced `(a,b)`-norm times the vector's `a`-norm. -/
theorem norm_mulVec_le_opNorm_toLpLin_mul_norm (x : Fin n → ℝ) :
    ‖toLp b (A *ᵥ x)‖ ≤ ‖A‖[a,b] * ‖toLp a x‖ := by
  simpa [toLpLin_toLp] using (A.toLpLin a b).toContinuousLinearMap.le_opNorm (toLp a x)

-- Proof sketch: apply `ContinuousLinearMap.unit_le_opNorm` to the continuous linear map induced by
-- `A`, then rewrite its value on a coordinate vector using `Matrix.toLpLin_toLp`.
/-- Every vector in the closed unit ball of the `a`-norm is sent to a vector whose `b`-norm is
bounded by the induced matrix norm. -/
theorem norm_mulVec_le_opNorm_toLpLin {x : Fin n → ℝ} (hx : ‖toLp a x‖ ≤ 1) :
    ‖toLp b (A *ᵥ x)‖ ≤ ‖A‖[a,b] := by
  simpa [toLpLin_toLp] using
    (A.toLpLin a b).toContinuousLinearMap.unit_le_opNorm (toLp a x) hx

-- Proof sketch: the closed unit ball in `WithLp a (Fin n → ℝ)` is compact, and the map induced by
-- `A.toLpLin a b` is continuous. Therefore it attains a maximum on that ball, and the preceding
-- bound identifies that maximum with `‖A‖[a,b]`.
/-- A vector in the closed unit ball of the `a`-norm realizes the induced `(a,b)`-norm. -/
theorem exists_norm_le_one_eq_opNorm_toLpLin :
    ∃ x : Fin n → ℝ,
      ‖toLp a x‖ ≤ 1 ∧ ‖A‖[a,b] = ‖toLp b (A *ᵥ x)‖ := by
  let f : WithLp a (Fin n → ℝ) →L[ℝ] WithLp b (Fin m → ℝ) :=
    (A.toLpLin a b).toContinuousLinearMap
  have hcompact : IsCompact (Metric.closedBall (0 : WithLp a (Fin n → ℝ)) 1) :=
    isCompact_closedBall _ _
  have hnonempty : (Metric.closedBall (0 : WithLp a (Fin n → ℝ)) 1).Nonempty := ⟨0, by simp⟩
  have hnorm : ContinuousOn (fun z : WithLp a (Fin n → ℝ) ↦ ‖f z‖) (Metric.closedBall 0 1) := by
    let hf : Continuous fun z : WithLp a (Fin n → ℝ) ↦ ‖f z‖ := f.continuous.norm
    simpa using hf.continuousOn
  obtain ⟨y, hy, hySup⟩ :=
    hcompact.exists_sSup_image_eq hnonempty hnorm
  refine ⟨y.ofLp, ?_, ?_⟩
  · simpa using hy
  · calc
      ‖A‖[a,b] = ‖f‖ := rfl
      _ = sSup ((fun z : WithLp a (Fin n → ℝ) ↦ ‖f z‖) '' Metric.closedBall 0 1) := by
        symm
        exact ContinuousLinearMap.sSup_unitClosedBall_eq_norm f
      _ = ‖f y‖ := hySup
      _ = ‖toLp b (A *ᵥ y.ofLp)‖ := by
        change ‖A.toLpLin a b y‖ = ‖toLp b (A *ᵥ y.ofLp)‖
        rw [toLpLin_apply]

end

section

open scoped Matrix.Norms.Frobenius

universe u v

/-- The Euclidean norm of a matrix applied to a vector is bounded by the product of the
matrix's Frobenius norm and the vector's Euclidean norm. -/
private lemma toEuclideanLin_apply_le_frobenius_norm {𝕜 : Type*} [RCLike 𝕜]
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin.toContinuousLinearMap x‖ ≤ ‖A‖ * ‖x‖ := by
  have hmulVec :
      ‖replicateCol (Fin 1) (A.mulVec x.ofLp)‖ = ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ :=
    frobenius_norm_replicateCol (ι := Fin 1) (v := A.mulVec x.ofLp)
  have hx :
      ‖replicateCol (Fin 1) x.ofLp‖ = ‖WithLp.toLp 2 x.ofLp‖ :=
    frobenius_norm_replicateCol (ι := Fin 1) (v := x.ofLp)
  calc
    ‖A.toEuclideanLin.toContinuousLinearMap x‖ = ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ := by
      change ‖A.toEuclideanLin x‖ = _
      rfl
    _ = ‖replicateCol (Fin 1) (A.mulVec x.ofLp)‖ := by
      symm
      exact hmulVec
    _ = ‖A * replicateCol (Fin 1) x.ofLp‖ := by
      rw [← replicateCol_mulVec]
    _ ≤ ‖A‖ * ‖replicateCol (Fin 1) x.ofLp‖ := frobenius_norm_mul A _
    _ = ‖A‖ * ‖WithLp.toLp 2 x.ofLp‖ := by
      rw [hx]
    _ = ‖A‖ * ‖x‖ := by
      rfl

/-- The continuous linear map induced by a matrix on Euclidean space has operator norm bounded by
its Frobenius norm. -/
theorem toEuclideanLin_opNorm_le_frobenius_norm {𝕜 : Type*} [RCLike 𝕜]
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound
      A.toEuclideanLin.toContinuousLinearMap (norm_nonneg A) fun x ↦ ?_
  simpa using toEuclideanLin_apply_le_frobenius_norm A x

end

end Matrix

/-- The induced `(a,b)`-norm of a real matrix bounds the `b`-norm of its image by the
`a`-norm of the input vector, for exponents `a` and `b` at least one. -/
alias norm_mulVec_le_opNorm_toLpLin_mul_norm := Matrix.norm_mulVec_le_opNorm_toLpLin_mul_norm
