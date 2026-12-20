/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import ReasLib.Analysis.InnerProductSpace.Euclidean.DotProduct
public import ReasLib.Analysis.Normed.Lp.CoordinateNorm
public import ReasLib.Analysis.Matrix.FrobeniusTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Operator norms of matrices

The operator norm between finite coordinate ℓᵖ spaces is attained on the
closed unit ball of the domain. The ℓ¹ and ℓ∞ operator norms are the
maximum absolute column and row sums, respectively. Bounds involving the
matrix dimensions compare these norms with the Euclidean operator norm.

The Euclidean operator norm is the square root of the supremum of the
real spectrum of the Gram matrix. It is bounded above by the Frobenius
norm and controls entries, column lengths, and weighted averages of
squared column lengths. Unitary conjugation preserves it.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 1.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 2.
-/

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

/-- The continuous linear map induced by a matrix on Euclidean space has operator norm bounded by
its Frobenius norm. -/
theorem toEuclideanLin_opNorm_le_frobenius_norm {𝕜 : Type*} [RCLike 𝕜]
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq_eq_re_hilbertSchmidtInner]
  exact A.toEuclideanLin.toContinuousLinearMap.opNorm_sq_le_hilbertSchmidtInner

/-- The Euclidean norm of a matrix applied to a vector is bounded by the product of the
matrix's Frobenius norm and the vector's Euclidean norm. -/
lemma toEuclideanLin_apply_le_frobenius_norm {𝕜 : Type*} [RCLike 𝕜]
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin.toContinuousLinearMap x‖ ≤ ‖A‖ * ‖x‖ := by
  exact (A.toEuclideanLin.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right A.toEuclideanLin_opNorm_le_frobenius_norm (norm_nonneg _))

end

section

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- A nonnegative real square matrix of positive dimension contains its Euclidean operator
norm in its real spectrum. -/
private lemma norm_mem_real_spectrum_of_nonneg
    {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hG : 0 ≤ G) :
    ‖G‖ ∈ spectrum ℝ G := by
  let T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ) G
  have hG_selfAdjoint : IsSelfAdjoint G := IsSelfAdjoint.of_nonneg hG
  have hT_selfAdjoint : IsSelfAdjoint T := by
    -- Convert matrix nonnegativity to self-adjointness of the Euclidean operator representing `G`.
    have hT_symm : (Matrix.toEuclideanLin G).IsSymmetric :=
      (Matrix.isSymmetric_toEuclideanLin_iff (A := G)).2 hG_selfAdjoint.isHermitian
    have hT_linear : IsSelfAdjoint (Matrix.toEuclideanLin G) :=
      (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp hT_symm
    have hT_eq : (Matrix.toEuclideanLin G).toContinuousLinearMap = T := by
      ext x
      rfl
    rw [← hT_eq]
    exact (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff
      (T := Matrix.toEuclideanLin G)).2 hT_linear
  have hrad_eq : spectralRadius ℝ G = ‖G‖₊ := by
    -- Compare the matrix spectral radius with the Euclidean operator spectral radius, then use the
    -- self-adjoint operator formula on `T`.
    calc
      spectralRadius ℝ G = spectralRadius ℝ T := by
        unfold spectralRadius
        simp only [quasispectrum_eq_spectrum_union_zero, ContinuousLinearMap.spectrum_eq]
        simp only [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin,
          Matrix.spectrum_toLpLin]
      _ = ‖T‖₊ := ContinuousLinearMap.spectralRadius_eq_nnnorm (T := T) hT_selfAdjoint
      _ = ‖G‖₊ := by
        simpa [T] using (Matrix.cstar_nnnorm_def G).symm
  have hspec_nonempty : (spectrum ℝ G).Nonempty := by
    refine ⟨hG_selfAdjoint.isHermitian.eigenvalues 0, ?_⟩
    exact hG_selfAdjoint.isHermitian.eigenvalues_mem_spectrum_real 0
  have hspec :
      (spectralRadius ℝ G).toReal ∈ spectrum ℝ G :=
    Real.spectralRadius_mem_spectrum (a := G) hspec_nonempty
      (SpectrumRestricts.nnreal_of_nonneg hG)
  -- The nonnegative spectral-radius point is exactly the matrix norm after the previous rewrite.
  simpa [hrad_eq] using hspec

/-- The Euclidean operator norm of a real matrix is the square root of the supremum of
the real spectrum of its Gram matrix, including a zero-dimensional domain. -/
theorem l2_opNorm_eq_sqrt_sSup_spectrum_transpose_mul_self
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (sSup (spectrum ℝ (Aᵀ * A))) := by
  cases n with
  | zero =>
      have hA0 : A = 0 := Subsingleton.elim _ _
      subst hA0
      simp
  | succ n =>
      let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Aᵀ * A
      have hG : 0 ≤ G := by
        rw [Matrix.nonneg_iff_posSemidef]
        simpa [G] using Matrix.posSemidef_conjTranspose_mul_self A
      have hgreatest : IsGreatest (spectrum ℝ G) ‖G‖ := by
        refine ⟨norm_mem_real_spectrum_of_nonneg G hG, ?_⟩
        intro x hx
        exact (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)
      have hGnorm : ‖G‖ = ‖A‖ ^ (2 : ℕ) := by
        simpa [G, pow_two] using Matrix.l2_opNorm_conjTranspose_mul_self A
      calc
        ‖A‖ = Real.sqrt (‖A‖ ^ (2 : ℕ)) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg A)]
        _ = Real.sqrt ‖G‖ := by rw [hGnorm]
        _ = Real.sqrt (sSup (spectrum ℝ G)) := by rw [hgreatest.csSup_eq]

end

end Matrix

/-- The induced `(a,b)`-norm of a real matrix bounds the `b`-norm of its image by the
`a`-norm of the input vector, for exponents `a` and `b` at least one. -/
alias norm_mulVec_le_opNorm_toLpLin_mul_norm := Matrix.norm_mulVec_le_opNorm_toLpLin_mul_norm

namespace Matrix

section L2Operator

open scoped Matrix.Norms.L2Operator

section

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Evaluate on the unit vector supported at the column index. -/
lemma norm_col_le_l2_opNorm (A : Matrix m n 𝕜) (j : n) :
    ‖toLp 2 (A.col j)‖ ≤ ‖A‖ := by
  simpa using A.l2_opNorm_mulVec (toLp 2 (Pi.single j 1))

/-- The Euclidean operator norm controls every coefficient. -/
lemma norm_entry_le_l2_opNorm (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ ‖A‖ :=
  (PiLp.norm_apply_le (toLp 2 (A.col j)) i).trans (A.norm_col_le_l2_opNorm j)

/-- The Frobenius and operator norm bounds agree for a matrix unit. -/
lemma l2_opNorm_single_eq [DecidableEq m] (i : m) (j : n) (c : 𝕜) :
    ‖single i j c‖ = ‖c‖ := by
  refine le_antisymm ((toEuclideanLin_opNorm_le_frobenius_norm _).trans_eq
    (frobenius_norm_single i j c)) ?_
  simpa using (single i j c).norm_entry_le_l2_opNorm i j

/-- Bound the operator norm by the root of the number of entries times a uniform bound. -/
lemma l2_opNorm_le_sqrt_card_mul_of_apply {A : Matrix m n 𝕜} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m * (Fintype.card n : ℝ)) * M :=
  (toEuclideanLin_opNorm_le_frobenius_norm A).trans
    (frobenius_norm_le_sqrt_card_mul_of_apply hM h)

/-- The estimate by a sum of entry bounds works even for empty matrices,
where the hypothesis need not imply nonnegativity. -/
lemma l2_opNorm_le_card_mul_of_apply {A : Matrix m n 𝕜} {M : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ Fintype.card m * (Fintype.card n : ℝ) * M := by
  rcases isEmpty_or_nonempty m with h₀ | hi
  · simp [Subsingleton.elim A 0]
  rcases isEmpty_or_nonempty n with h₀ | hj
  · simp [Subsingleton.elim A 0]
  obtain ⟨i⟩ := hi
  obtain ⟨j⟩ := hj
  have hM := (norm_nonneg _).trans (h i j)
  refine (l2_opNorm_le_sqrt_card_mul_of_apply hM h).trans (mul_le_mul_of_nonneg_right ?_ hM)
  have hm : 1 ≤ (Fintype.card m : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hn : 1 ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  exact Real.sqrt_le_self_iff.mpr (.inr <| one_le_mul_of_one_le_of_one_le hm hn)

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm is at most the Euclidean operator norm times the
square root of the dimension of the domain. -/
lemma frobenius_norm_le_sqrt_card_mul_opNorm (A : Matrix m n 𝕜) :
    ‖A‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_re_hilbertSchmidtInner, mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [finrank_euclideanSpace] using
    A.toEuclideanLin.toContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq

open scoped Matrix.Norms.Frobenius in
/-- Left multiplication acts on the Hilbert–Schmidt space by postcomposition. -/
lemma frobenius_norm_mul_le_opNorm_left {l : Type*} [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    ‖A * B‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hcomp : (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
    ext x i
    exact congrFun (mulVec_mulVec x.ofLp A B).symm i
  rw [frobenius_norm_sq_eq_re_hilbertSchmidtInner, mul_pow,
    frobenius_norm_sq_eq_re_hilbertSchmidtInner, hcomp]
  exact A.toEuclideanLin.toContinuousLinearMap.hilbertSchmidtInner_comp_le _

end

/-- The squared Euclidean norm of each column is bounded by the
squared ambient Euclidean operator norm. -/
theorem sum_sq_col_le_l2_opNorm_sq
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (i : κ) :
    ∑ j : ι, (K j i) ^ (2 : ℕ) ≤ ‖K‖ ^ (2 : ℕ) := by
  simpa only [EuclideanSpace.real_norm_sq_eq, ofLp_toLp, col_apply] using
    pow_le_pow_left₀ (norm_nonneg _) (K.norm_col_le_l2_opNorm i) 2

/-- For nonnegative weights summing to one, the weighted average of squared column norms
is bounded by the squared Euclidean operator norm. -/
theorem sum_weighted_sq_col_le_l2_opNorm_sq
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) (K : Matrix ι κ ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : κ, p i = 1) :
    ∑ i : κ, p i * ∑ j : ι, (K j i) ^ (2 : ℕ) ≤ ‖K‖ ^ (2 : ℕ) := by
  simpa only [← Finset.sum_mul, hp_sum, one_mul] using Finset.sum_le_sum
    (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left
      (sum_sq_col_le_l2_opNorm_sq K i) (hp_nonneg i)

/-- Unitary conjugation preserves the ambient Euclidean operator
norm. -/
theorem l2_opNorm_star_mul_mul_unitary
    {n : ℕ} [Nonempty (Fin n)]
    (U : Matrix.unitaryGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ)‖ = ‖A‖ := by
  calc
    ‖star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ)‖
        = ‖star (U : Matrix (Fin n) (Fin n) ℝ) * A‖ := by
            simpa [Matrix.mul_assoc] using
              (CStarRing.norm_mul_coe_unitary
                (A := star (U : Matrix (Fin n) (Fin n) ℝ) * A) (U := U))
    _ = ‖A‖ := by
          simpa using
            (CStarRing.norm_coe_unitary_mul
              (U := star U) (A := A))

open scoped ComplexOrder

/-- The defect of a contraction is positive semidefinite, also for rectangular
matrices over a real inner product space. -/
lemma posSemidef_one_sub_mul_conjTranspose {𝕜 ι n : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {E : Matrix ι n 𝕜} (h : ‖E‖ ≤ 1) : (1 - E * Eᴴ).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨isHermitian_one.sub E.posSemidef_self_mul_conjTranspose.isHermitian, fun x => ?_⟩
  have hn : ‖toLp 2 (Eᴴ *ᵥ x)‖ ≤ ‖toLp 2 x‖ := by
    refine (l2_opNorm_mulVec Eᴴ (toLp 2 x)).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have he : star x ⬝ᵥ (E * Eᴴ) *ᵥ x = star (Eᴴ *ᵥ x) ⬝ᵥ (Eᴴ *ᵥ x) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec]
  rw [sub_mulVec, one_mulVec, dotProduct_sub, he, sub_nonneg,
    EuclideanSpace.star_dot_self_eq_norm_sq, EuclideanSpace.star_dot_self_eq_norm_sq,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_le_ofReal]
  exact pow_le_pow_left₀ (norm_nonneg _) hn _

/-- Matrix Bessel inequality for a contraction followed by any linear map. -/
lemma posSemidef_bessel {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype m] [Fintype n] [DecidableEq n] {E : Matrix ι n 𝕜} (h : ‖E‖ ≤ 1)
    (X : Matrix m ι 𝕜) : (X * (1 - E * Eᴴ) * Xᴴ).PosSemidef :=
  (posSemidef_one_sub_mul_conjTranspose h).mul_mul_conjTranspose_same X

end L2Operator

end Matrix

open Matrix
open scoped BigOperators Matrix

section

open scoped Matrix.Norms.L2Operator

/-- The matrix `ℓ₂` operator norm induced by the Euclidean norms on `ℝ^n` and `ℝ^m`. -/
noncomputable abbrev matrixL2OperatorNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A‖

end

section

open scoped Matrix.Norms.Elementwise

/-- The largest absolute value of an entry of a real matrix, recorded using mathlib's elementwise
matrix norm. -/
abbrev matrixMaxEntryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A‖

end

section

open scoped Matrix.Norms.Operator

/-- The matrix `ℓ∞` norm, given by the largest absolute row sum. -/
noncomputable abbrev Matrix.linftyOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A‖

/-- The matrix `ℓ₁` norm, obtained from the `ℓ∞` operator norm of the transpose. -/
noncomputable abbrev Matrix.l1OpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.linftyOpNorm Aᵀ

end

/-- The column-sum operator norm equals the row-sum operator norm of the transpose. -/
@[simp] theorem matrixOneNorm_eq_matrixInfinityNorm_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.l1OpNorm A) = (Matrix.linftyOpNorm Aᵀ) :=
  rfl

section

open scoped Matrix.Norms.L2Operator

/-- The absolute sum of each row is bounded by the Euclidean operator norm times
the square root of the number of columns. -/
private lemma Matrix.row_l1Norm_le_sqrt_cols_mul_l2OpNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (l1Norm (fun j : Fin n => A i j)) ≤ Real.sqrt (n : ℝ) * (matrixL2OperatorNorm A) := by
  have hRowTwo : (l2Norm (A.row i)) ≤ (matrixL2OperatorNorm A) := by
    -- Rewrite the row as a transpose column so the existing column estimate applies directly.
    have hTranspose : matrixL2OperatorNorm Aᵀ = matrixL2OperatorNorm A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose A
    simpa only [Matrix.col_transpose, l2Norm, lpNorm] using
      (Aᵀ.norm_col_le_l2_opNorm i).trans_eq hTranspose
  -- Compare the row `ℓ₁` norm to its `ℓ₂` norm, then transport the `ℓ₂` bound from the
  -- transpose column estimate.
  calc
    (l1Norm (fun j : Fin n => A i j)) = (l1Norm (A.row i)) := rfl
    _ ≤ Real.sqrt (n : ℝ) * (l2Norm (A.row i)) := vectorOneNorm_le_sqrt_mul_vectorTwoNorm (A.row i)
    _ ≤ Real.sqrt (n : ℝ) * (matrixL2OperatorNorm A) := by gcongr

/-- A nonnegative common bound on the absolute row sums bounds the row-sum operator norm. -/
lemma matrixInfinityNorm_le_of_rowVectorOneNorm_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i, (l1Norm (A.row i)) ≤ C) :
    (Matrix.linftyOpNorm A) ≤ C := by
  unfold Matrix.linftyOpNorm
  rw [Matrix.linfty_opNorm_def]
  have hnn : (Finset.univ.sup fun i : Fin m => ∑ j : Fin n, ‖A i j‖₊) ≤ ⟨C, hC⟩ := by
    refine Finset.sup_le ?_
    intro i _
    -- Convert the row `ℓ₁` hypothesis to the `ℝ≥0` row-sum presentation used by the owner API.
    have hi : (((∑ j : Fin n, ‖A i j‖₊) : NNReal) : ℝ) ≤ C := by
      simpa [l1Norm_eq_sum_abs, Matrix.row_apply] using hrow i
    exact_mod_cast hi
  exact_mod_cast hnn

/-- The maximum absolute entry is bounded by the Euclidean operator norm. -/
theorem matrixMaxEntryNorm_le_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixMaxEntryNorm A ≤ (matrixL2OperatorNorm A) := by
  exact (Matrix.norm_le_iff (norm_nonneg A)).mpr A.norm_entry_le_l2_opNorm

/-- The row-sum operator norm divided by the square root of the number of columns
is bounded by the Euclidean operator norm. -/
theorem Matrix.one_div_sqrt_cols_mul_linftyOpNorm_le_l2OpNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / Real.sqrt (n : ℝ)) * (Matrix.linftyOpNorm A) ≤ (matrixL2OperatorNorm A) := by
  have hOpnonneg : 0 ≤ (matrixL2OperatorNorm A) := by
    exact norm_nonneg A
  have hrows : ∀ i : Fin m, (l1Norm (A.row i)) ≤ Real.sqrt (n : ℝ) * (matrixL2OperatorNorm A) := by
    intro i
    exact Matrix.row_l1Norm_le_sqrt_cols_mul_l2OpNorm A i
  have hinf : (Matrix.linftyOpNorm A) ≤ Real.sqrt (n : ℝ) * (matrixL2OperatorNorm A) := by
    -- First prove the stronger undivided row-sum bound on `(Matrix.linftyOpNorm A)`.
    exact matrixInfinityNorm_le_of_rowVectorOneNorm_le A _
      (mul_nonneg (Real.sqrt_nonneg _) hOpnonneg) hrows
  by_cases hn : n = 0
  · -- In the zero-column case the left side vanishes.
    subst hn
    simpa only [CharP.cast_eq_zero, Real.sqrt_zero, div_zero, zero_mul, ge_iff_le] using hOpnonneg
  · have hs : Real.sqrt (n : ℝ) ≠ 0 := by
      exact Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_iff_ne_zero.mpr hn))
    calc
      (1 / Real.sqrt (n : ℝ)) * (Matrix.linftyOpNorm A) ≤
          (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * (matrixL2OperatorNorm A)) := by
            gcongr
      _ = (matrixL2OperatorNorm A) := by
        field_simp [hs]

/-- The Euclidean operator norm is bounded by the row-sum operator norm times the
square root of the number of rows. -/
theorem Matrix.l2OpNorm_le_sqrt_rows_mul_linftyOpNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrixL2OperatorNorm A) ≤ Real.sqrt (m : ℝ) * (Matrix.linftyOpNorm A) := by
  have hInftyNonneg : 0 ≤ (Matrix.linftyOpNorm A) := by
    unfold Matrix.linftyOpNorm
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast
      (show (0 : NNReal) ≤ Finset.univ.sup fun i : Fin m => ∑ j : Fin n, ‖A i j‖₊ by
        exact bot_le)
  unfold matrixL2OperatorNorm
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hInftyNonneg) ?_
  intro x
  change ‖A.toEuclideanLin x‖ ≤ Real.sqrt (m : ℝ) * (Matrix.linftyOpNorm A) * ‖x‖
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ Real.sqrt (m : ℝ) * (Matrix.linftyOpNorm A) * ‖x‖
  calc
    (l2Norm (A *ᵥ x.ofLp)) ≤ Real.sqrt (m : ℝ) * (linftyNorm (A *ᵥ x.ofLp)) := by
      -- Compare the image vector's Euclidean norm to its sup norm.
      exact vectorTwoNorm_le_sqrt_mul_vectorInfNorm (A *ᵥ x.ofLp)
    _ ≤ Real.sqrt (m : ℝ) * ((Matrix.linftyOpNorm A) * (linftyNorm x.ofLp)) := by
      -- Then bound the image sup norm by the matrix `ℓ∞` norm times the input sup norm.
      gcongr
      simpa [Matrix.linftyOpNorm, linftyNorm, lpNorm] using (Matrix.linfty_opNorm_mulVec A x.ofLp)
    _ ≤ Real.sqrt (m : ℝ) * ((Matrix.linftyOpNorm A) * (l2Norm x.ofLp)) := by
      -- Finally compare the input sup norm to its Euclidean norm.
      gcongr
      exact vectorInfNorm_le_vectorTwoNorm x.ofLp
    _ = Real.sqrt (m : ℝ) * (Matrix.linftyOpNorm A) * ‖x‖ := by
      simp [l2Norm, lpNorm, mul_assoc]

/-- The column-sum operator norm divided by the square root of the number of rows
is bounded by the Euclidean operator norm. -/
theorem Matrix.one_div_sqrt_rows_mul_l1OpNorm_le_l2OpNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / Real.sqrt (m : ℝ)) * (Matrix.l1OpNorm A) ≤ (matrixL2OperatorNorm A) := by
  have hTranspose :
      (1 / Real.sqrt (m : ℝ)) * (Matrix.linftyOpNorm Aᵀ) ≤ (matrixL2OperatorNorm Aᵀ) :=
    Matrix.one_div_sqrt_cols_mul_linftyOpNorm_le_l2OpNorm Aᵀ
  have hOpTranspose : (matrixL2OperatorNorm Aᵀ) = (matrixL2OperatorNorm A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose A
  -- Reduce the `ℓ₁` statement to the transpose `ℓ∞` statement.
  simpa [matrixOneNorm_eq_matrixInfinityNorm_transpose, hOpTranspose] using hTranspose

/-- The Euclidean operator norm is bounded by the column-sum operator norm times
the square root of the number of columns. -/
theorem Matrix.l2OpNorm_le_sqrt_cols_mul_l1OpNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrixL2OperatorNorm A) ≤ Real.sqrt (n : ℝ) * (Matrix.l1OpNorm A) := by
  have hTranspose : (matrixL2OperatorNorm Aᵀ) ≤ Real.sqrt (n : ℝ) * (Matrix.linftyOpNorm Aᵀ) :=
    Matrix.l2OpNorm_le_sqrt_rows_mul_linftyOpNorm Aᵀ
  have hOpTranspose : (matrixL2OperatorNorm Aᵀ) = (matrixL2OperatorNorm A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose A
  -- Reduce the `ℓ₁` statement to the transpose `ℓ∞` statement.
  simpa [matrixOneNorm_eq_matrixInfinityNorm_transpose, hOpTranspose] using hTranspose

end
