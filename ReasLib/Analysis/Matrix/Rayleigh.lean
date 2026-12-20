/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.OrderedSpectrum
import ReasLib.LinearAlgebra.Matrix.Conjugation
public import ReasLib.Analysis.InnerProductSpace.EigenvalueComparison
public import ReasLib.Analysis.InnerProductSpace.Rayleigh
public import ReasLib.Analysis.InnerProductSpace.Euclidean.DotProduct
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Rayleigh quotients of real and complex matrices

The Rayleigh quotient at a vector `u` is the ratio `uᴴ A u / uᴴ u`. For a
Hermitian matrix this ratio is real, and on nonzero vectors its minimum and
maximum are the smallest and largest eigenvalues. The same extrema are
attained on the unit sphere.

The residual formed by subtracting the Rayleigh quotient times `u` from
`A u` is orthogonal to `u` and has the smallest Euclidean norm among
residuals formed using a real scalar shift.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

namespace Matrix

section RayleighInf

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι 𝕜}

/-- The best real lower bound for the numerical range of a square matrix.
This also makes sense when the matrix is not Hermitian. -/
@[expose] noncomputable def rayleighInf (A : Matrix ι ι 𝕜) : ℝ :=
  A.toEuclideanLin.toContinuousLinearMap.rayleighInf

/-- Orthogonal or unitary coordinates preserve the optimal quadratic-form bound. -/
theorem rayleighInf_toMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : OrthonormalBasis ι 𝕜 E) (T : E →L[𝕜] E) :
    (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).rayleighInf = T.rayleighInf := by
  apply ContinuousLinearMap.rayleighInf_eq_of_intertwines b.repr
  intro x
  apply WithLp.ofLp_injective
  exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap x

theorem continuous_rayleighInf :
    Continuous (rayleighInf : Matrix ι ι 𝕜 → ℝ) :=
  by
    let L : Matrix ι ι 𝕜 →ₗ[𝕜] (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
      (toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact ContinuousLinearMap.continuous_rayleighInf.comp
      L.continuous_of_finiteDimensional

theorem concaveOn_rayleighInf [Nonempty ι] :
    ConcaveOn ℝ Set.univ (rayleighInf : Matrix ι ι ℝ → ℝ) :=
  by
    let L : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      (toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact (ContinuousLinearMap.concaveOn_rayleighInf (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)).comp_linearMap L


theorem convexOn_neg_part_rayleighInf [Nonempty ι] :
    ConvexOn ℝ Set.univ (fun A : Matrix ι ι ℝ => max (-A.rayleighInf) 0) :=
  concaveOn_rayleighInf.neg.sup (convexOn_const (0 : ℝ) convex_univ)

@[simp] theorem rayleighInf_zero [Nonempty ι] :
    rayleighInf (0 : Matrix ι ι 𝕜) = 0 := by
  rw [rayleighInf, map_zero, map_zero, ContinuousLinearMap.rayleighInf_zero]

theorem reApplyInnerSelf_toLp (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    A.toEuclideanLin.toContinuousLinearMap.reApplyInnerSelf (WithLp.toLp 2 x) =
      RCLike.re (star x ⬝ᵥ A *ᵥ x) := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm,
    EuclideanSpace.star_dot_mulVec_eq_inner]
  rfl

/-- Every diagonal entry belongs to the numerical range. -/
theorem rayleighInf_le_diagonal (A : Matrix ι ι 𝕜) (j : ι) :
    A.rayleighInf ≤ RCLike.re (A j j) := by
  have h := A.toEuclideanLin.toContinuousLinearMap.rayleighInf_mul_norm_sq_le_reApplyInnerSelf
    (WithLp.toLp 2 (Pi.single j (1 : 𝕜)))
  rw [reApplyInnerSelf_toLp] at h
  simpa [EuclideanSpace.norm_sq_eq, rayleighInf, Pi.single_apply, dotProduct, mulVec] using h

/-- Ordered eigenvalues and Rayleigh quotients give the same lower bounds. -/
theorem IsHermitian.le_rayleighInf_iff [Nonempty ι] (h : A.IsHermitian) {c : ℝ} :
    c ≤ A.rayleighInf ↔ ∀ i, c ≤ h.eigenvalues₀ i := by
  exact (isSymmetric_toEuclideanLin_iff.mpr h).le_rayleighInf_iff
    (T := A.toEuclideanLin.toContinuousLinearMap) finrank_euclideanSpace

theorem IsHermitian.rayleighInf_eq_of_charpoly_eq [Nonempty ι] {B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (he : A.charpoly = B.charpoly) :
    A.rayleighInf = B.rayleighInf := by
  apply eq_of_forall_le_iff
  intro c
  rw [hA.le_rayleighInf_iff, hB.le_rayleighInf_iff,
    hA.eigenvalues₀_eq_of_charpoly_eq hB he]

theorem IsHermitian.rayleighInf_eq_of_isLeast [Nonempty ι] (h : A.IsHermitian)
    {i : Fin (Fintype.card ι)} (hi : ∀ j, h.eigenvalues₀ i ≤ h.eigenvalues₀ j) :
    A.rayleighInf = h.eigenvalues₀ i :=
  le_antisymm (h.le_rayleighInf_iff.mp le_rfl i) (h.le_rayleighInf_iff.mpr hi)

theorem IsHermitian.rayleighInf_eq_last {n : ℕ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (h : B.IsHermitian) :
    B.rayleighInf = h.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm (Fin.last n)) := by
  apply h.rayleighInf_eq_of_isLeast
  intro j
  apply h.eigenvalues₀_antitone
  simpa only [Fin.le_def, Fin.val_cast, Fin.val_last] using
    Nat.le_of_lt_succ (show j.val < n + 1 by simpa using j.isLt)

theorem IsHermitian.posSemidef_shift_iff [Nonempty ι] {B : Matrix ι ι ℝ}
    (h : B.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ) + B).PosSemidef ↔ 0 ≤ c + B.rayleighInf := by
  rw [← neg_le_iff_add_nonneg', rayleighInf, ContinuousLinearMap.le_rayleighInf_iff]
  have he (x : ι → ℝ) :
      star x ⬝ᵥ (c • (1 : Matrix ι ι ℝ) + B) *ᵥ x =
        c * ‖WithLp.toLp 2 x‖ ^ 2 + star x ⬝ᵥ B *ᵥ x := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      EuclideanSpace.star_dot_self_eq_norm_sq]
    rfl
  constructor
  · intro hp x
    have hx := hp.dotProduct_mulVec_nonneg x.ofLp
    rw [he, ← neg_le_iff_add_nonneg', ← neg_mul] at hx
    exact hx.trans_eq (reApplyInnerSelf_toLp B x.ofLp).symm
  · intro hb
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_one.smul (show IsSelfAdjoint c from by simp [IsSelfAdjoint])).add h) ?_
    intro x
    rw [he, ← neg_le_iff_add_nonneg', ← neg_mul]
    exact (hb (WithLp.toLp 2 x)).trans_eq (reApplyInnerSelf_toLp B x)

/-- The best lower bound on a diagonal form can be tested entry by entry. -/
theorem le_rayleighInf_diagonal_iff [Nonempty ι] (d : ι → ℝ) {c : ℝ} :
    c ≤ (diagonal d).rayleighInf ↔ ∀ i, c ≤ d i := by
  constructor
  · exact fun hc i => hc.trans (by simpa using (diagonal d).rayleighInf_le_diagonal i)
  · intro h
    rw [rayleighInf, ContinuousLinearMap.le_rayleighInf_iff]
    intro x
    rw [← WithLp.toLp_ofLp 2 x, reApplyInnerSelf_toLp, EuclideanSpace.norm_sq_eq,
      dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, Pi.star_apply, star_trivial,
      Matrix.mulVec_diagonal, RCLike.re_to_real]
    nlinarith [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x i))]

theorem rayleighInf_diagonal_eq_of_min (d : ι → ℝ) (i : ι) (hi : ∀ j, d i ≤ d j) :
    (diagonal d).rayleighInf = d i := by
  let : Nonempty ι := ⟨i⟩
  exact le_antisymm ((le_rayleighInf_diagonal_iff d).mp le_rfl i)
    ((le_rayleighInf_diagonal_iff d).mpr hi)

theorem card_mul_rayleighInf_le_trace (B : Matrix ι ι ℝ) :
    Fintype.card ι * B.rayleighInf ≤ B.trace := by
  simpa [trace, diag] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => B.rayleighInf_le_diagonal i)

theorem neg_card_mul_neg_part_rayleighInf_le_trace (B : Matrix ι ι ℝ) :
    -(Fintype.card ι : ℝ) * max (-B.rayleighInf) 0 ≤ B.trace := by
  refine le_trans ?_ B.card_mul_rayleighInf_le_trace
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le.mp (le_max_left _ _)) (by positivity)

/-- Positive scaling of a matrix rescales its numerical range. -/
theorem rayleighInf_smul_of_nonneg [Nonempty ι] (B : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (c • B).rayleighInf = c * B.rayleighInf := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  apply eq_of_forall_le_iff
  intro b
  rw [← div_le_iff₀' hc, rayleighInf, rayleighInf, ContinuousLinearMap.le_rayleighInf_iff,
    ContinuousLinearMap.le_rayleighInf_iff]
  apply forall_congr'
  intro x
  rw [div_mul_eq_mul_div, div_le_iff₀' hc]
  simp [ContinuousLinearMap.reApplyInnerSelf_apply, inner_smul_left]

/-- A bound on a diagonal pairing in terms of the trace and a lower bound
for the numerical range. No symmetry hypothesis on the matrix is required. -/
theorem sum_mul_diag_le_trace (B : Matrix ι ι ℝ) {d : ι → ℝ} {c b : ℝ}
    (hc : ∀ i, d i ≤ c) (hb : b ≤ B.rayleighInf) :
    ∑ i, d i * B i i ≤ c * B.trace - (∑ i, (c - d i)) * b := by
  rw [trace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : b ≤ B i i := hb.trans (B.rayleighInf_le_diagonal i)
  simp only [diag]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hc i))]

/-- In dimension at least two a symmetric matrix admits a trace-one positive
perturbation that leaves its least eigenvalue fixed along the entire ray.
Increase one eigenvalue while keeping a different minimizing direction. -/
theorem IsHermitian.exists_posSemidef_trace_one_rayleighInf_add_smul [Nontrivial ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ P.trace = 1 ∧
      ∀ c : ℝ, 0 ≤ c → (S + c • P).rayleighInf = S.rayleighInf := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hS.eigenvalues Finset.univ_nonempty
  obtain ⟨j, hj⟩ := exists_ne i
  let d : ι → ℝ := Pi.single j 1
  have hdi : d i = 0 := Pi.single_eq_of_ne hj.symm _
  have hd (k) : 0 ≤ d k := by simp [d, Pi.single_apply]; split <;> norm_num
  let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have he : S = U * diagonal hS.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U] using hS.spectral_theorem
  have hmin (v : ι → ℝ) (hv : ∀ k, v i ≤ v k) :
      (U * diagonal v * Uᴴ).rayleighInf = v i := by
    have hv' := isHermitian_diagonal v
    rw [(isHermitian_mul_mul_conjTranspose U hv').rayleighInf_eq_of_charpoly_eq hv'
      (charpoly_conj_of_mul_eq_one hu), rayleighInf_diagonal_eq_of_min v i hv]
  refine ⟨U * diagonal d * Uᴴ, (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [trace_conj_of_mul_eq_one hu, trace_diagonal]
    simp [d, Pi.single_apply]
  intro c hc
  rw [he, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add,
    ← diagonal_smul, diagonal_add, hmin hS.eigenvalues (fun k => hi k (Finset.mem_univ _))]
  have hval : (hS.eigenvalues + c • d) i = hS.eigenvalues i := by simp [hdi]
  refine (hmin (hS.eigenvalues + c • d) ?_).trans hval
  intro k
  rw [hval]
  exact (hi k (Finset.mem_univ _)).trans (le_add_of_nonneg_right (mul_nonneg hc (hd k)))

end RayleighInf

/-- The complex Rayleigh quotient of a square matrix `A` at a coordinate vector `u` is
`uᴴ A u / uᴴ u`, written as `dotProduct (star u) (A.mulVec u) / dotProduct (star u) u`.
It is defined for every complex matrix and every vector, including the zero vector. -/
@[expose] noncomputable def rayleighQuotient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) : ℂ :=
  dotProduct (star u) (A.mulVec u) / dotProduct (star u) u

/-- Expands the matrix Rayleigh quotient as the quotient `uᴴ A u / uᴴ u`. -/
@[simp] theorem rayleighQuotient_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    rayleighQuotient A u =
      dotProduct (star u) (A.mulVec u) / dotProduct (star u) u := rfl

/-- For a Hermitian matrix, the matrix Rayleigh quotient has zero imaginary part. -/
theorem rayleighQuotient_im_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (u : Fin n → ℂ) :
    RCLike.im (rayleighQuotient A u) = 0 := by
  change Complex.im (dotProduct (star u) (A.mulVec u) / dotProduct (star u) u) = 0
  rw [Complex.div_im]
  have hnum_im : Complex.im (dotProduct (star u) (A.mulVec u)) = 0 := by
    simpa using hA.im_star_dotProduct_mulVec_self u
  have hden_im : Complex.im (dotProduct (star u) u) = 0 := by
    apply Complex.conj_eq_iff_im.mp
    simpa using (Matrix.star_dotProduct u u).symm
  rw [hnum_im, hden_im]
  simp

/-- For a Hermitian matrix, the matrix-side complex quotient is the complex coercion of the
real part of that quotient. -/
theorem rayleighQuotient_eq_ofReal_re {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (u : Fin n → ℂ) :
    rayleighQuotient A u = (Complex.re (rayleighQuotient A u) : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using rayleighQuotient_im_eq_zero A hA u

/-- For a Hermitian matrix, the symmetric Euclidean quadratic form of `A.toEuclideanLin`
agrees with the matrix quadratic form `uᴴ A u`. -/
lemma toEuclideanLin_reApplyInnerSelf_eq_dotProduct_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)) :
    (((A.toEuclideanLin.toContinuousLinearMap).reApplyInnerSelf u : ℂ)) =
      dotProduct (star u.ofLp) (A.mulVec u.ofLp) := by
  have ht := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  refine Eq.trans (ht.coe_reApplyInnerSelf_apply u) ?_
  rw [EuclideanSpace.star_dot_mulVec_eq_inner]
  exact ht u u

/-- For a Hermitian matrix, the complex matrix Rayleigh quotient is the complex coercion
of the real-valued Rayleigh quotient of its continuous Euclidean operator. -/
theorem rayleighQuotient_eq_ofReal_toEuclideanLin_rayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)) :
    let T := A.toEuclideanLin.toContinuousLinearMap
    Matrix.rayleighQuotient A u = (T.rayleighQuotient u : ℂ) :=
  by
  rw [Matrix.rayleighQuotient_def,
    ← toEuclideanLin_reApplyInnerSelf_eq_dotProduct_mulVec A hA u,
    EuclideanSpace.star_dot_self_eq_norm_sq]
  simp [ContinuousLinearMap.rayleighQuotient]

/-- The matrix Rayleigh quotient is homogeneous under multiplication by a nonzero complex scalar. -/
theorem rayleighQuotient_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) {α : ℂ} (hα : α ≠ 0) :
    Matrix.rayleighQuotient A (α • u) = Matrix.rayleighQuotient A u := by
  have hα' : star α * α ≠ 0 := mul_ne_zero (star_ne_zero.mpr hα) hα
  have hnum :
      dotProduct (star (α • u.ofLp)) (A.mulVec (α • u.ofLp)) =
        (star α * α) * dotProduct (star u.ofLp) (A.mulVec u.ofLp) := by
    -- Both the vector and the matrix action contribute one factor of `α`.
    simp [Matrix.mulVec_smul, mul_comm, mul_assoc]
  have hden :
      dotProduct (star (α • u.ofLp)) (α • u.ofLp) =
        (star α * α) * dotProduct (star u.ofLp) u.ofLp := by
    -- The denominator scales by the same quadratic scalar.
    simp [mul_comm, mul_assoc]
  -- Cancel the common nonzero scalar factor.
  rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, hnum, hden,
    mul_div_mul_left _ _ hα']

/-- The real part of the Rayleigh quotient at a Hermitian eigenbasis vector equals the
corresponding eigenvalue. -/
lemma rayleighQuotient_re_eigenvectorBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (i : Fin n) :
    Complex.re (Matrix.rayleighQuotient A (hA.eigenvectorBasis i)) = hA.eigenvalues i := by
  -- The orthonormal eigenvector basis has unit norm, so the denominator is `1`.
  have hnorm : dotProduct (star ⇑(hA.eigenvectorBasis i)) ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    simp [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i]
  rw [Matrix.rayleighQuotient_def, hnorm, div_one]
  exact (hA.eigenvalues_eq i).symm

/-- The greatest eigenvalue of a Hermitian matrix bounds the real part of its Rayleigh
quotient from above at every nonzero vector. -/
lemma rayleighQuotient_le_of_isGreatest_eigenvalue {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax) :
    ∀ u : EuclideanSpace ℂ (Fin n), u ≠ 0 → Complex.re (Matrix.rayleighQuotient A u) ≤ lambdaMax := by
  intro u hu
  rw [rayleighQuotient_eq_ofReal_toEuclideanLin_rayleighQuotient A hA, Complex.ofReal_re,
    ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    inner_re_symm, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  apply (isSymmetric_toEuclideanLin_iff.mpr hA).re_inner_apply_le_mul_norm_sq finrank_euclideanSpace
  intro i
  exact hLambdaMax.2 ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) i, by
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]; rfl⟩

/-- The least eigenvalue of a Hermitian matrix bounds the real part of its Rayleigh
quotient from below at every nonzero vector. -/
lemma isLeast_eigenvalue_le_rayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin) :
    ∀ u : EuclideanSpace ℂ (Fin n), u ≠ 0 → lambdaMin ≤ Complex.re (Matrix.rayleighQuotient A u) := by
  intro u hu
  rw [rayleighQuotient_eq_ofReal_toEuclideanLin_rayleighQuotient A hA, Complex.ofReal_re,
    ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    inner_re_symm, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  apply (isSymmetric_toEuclideanLin_iff.mpr hA).mul_norm_sq_le_re_inner_apply finrank_euclideanSpace
  intro i
  exact hLambdaMin.2 ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) i, by
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]; rfl⟩

/-- The greatest eigenvalue of a Hermitian matrix is the greatest value of the real part
of its Rayleigh quotient on the Euclidean unit sphere. -/
theorem isGreatest_unitSphere_rayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax) :
    IsGreatest ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) lambdaMax := by
  refine ⟨?_, ?_⟩
  · rcases hLambdaMax.1 with ⟨i, rfl⟩
    -- A unit eigenvector attains the greatest eigenvalue.
    refine ⟨hA.eigenvectorBasis i, ?_, ?_⟩
    · simp [hA.eigenvectorBasis.orthonormal.1 i]
    · simpa using rayleighQuotient_re_eigenvectorBasis A hA i
  · rintro _ ⟨u, hu, rfl⟩
    -- Every unit vector is nonzero, so the one-sided bound helper applies directly.
    exact rayleighQuotient_le_of_isGreatest_eigenvalue A hA lambdaMax hLambdaMax u
      (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩)

/-- The greatest eigenvalue of a Hermitian matrix is the greatest value of the real part
of its Rayleigh quotient over all nonzero vectors. -/
theorem isGreatest_nonzero_rayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax) :
    IsGreatest ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
      ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n)))) lambdaMax := by
  refine ⟨?_, ?_⟩
  · rcases hLambdaMax.1 with ⟨i, rfl⟩
    -- The same eigenvector witness also lies in the nonzero set because it has norm `1`.
    refine ⟨hA.eigenvectorBasis i, ?_, ?_⟩
    · simpa [Set.mem_compl_iff] using hA.eigenvectorBasis.orthonormal.ne_zero i
    · simpa using rayleighQuotient_re_eigenvectorBasis A hA i
  · rintro _ ⟨u, hu, rfl⟩
    -- The helper already gives the global nonzero upper bound.
    exact rayleighQuotient_le_of_isGreatest_eigenvalue A hA lambdaMax hLambdaMax u hu

/-- The least eigenvalue of a Hermitian matrix is the least value of the real part
of its Rayleigh quotient on the Euclidean unit sphere. -/
theorem isLeast_unitSphere_rayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin) :
    IsLeast ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) lambdaMin := by
  refine ⟨?_, ?_⟩
  · rcases hLambdaMin.1 with ⟨i, rfl⟩
    -- A unit eigenvector attains the least eigenvalue.
    refine ⟨hA.eigenvectorBasis i, ?_, ?_⟩
    · simp [hA.eigenvectorBasis.orthonormal.1 i]
    · simpa using rayleighQuotient_re_eigenvectorBasis A hA i
  · rintro _ ⟨u, hu, rfl⟩
    -- Unit vectors are nonzero, so the lower-bound helper closes the order comparison.
    exact isLeast_eigenvalue_le_rayleighQuotient A hA lambdaMin hLambdaMin u
      (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩)

/-- The least eigenvalue of a Hermitian matrix is the least value of the real part
of its Rayleigh quotient over all nonzero vectors. -/
theorem isLeast_nonzero_rayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin) :
    IsLeast ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
      ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n)))) lambdaMin := by
  refine ⟨?_, ?_⟩
  · rcases hLambdaMin.1 with ⟨i, rfl⟩
    -- The unit eigenvector witness remains valid on the nonzero domain.
    refine ⟨hA.eigenvectorBasis i, ?_, ?_⟩
    · simpa [Set.mem_compl_iff] using hA.eigenvectorBasis.orthonormal.ne_zero i
    · simpa using rayleighQuotient_re_eigenvectorBasis A hA i
  · rintro _ ⟨u, hu, rfl⟩
    -- The lower-bound helper already gives the needed comparison on `{0}ᶜ`.
    exact isLeast_eigenvalue_le_rayleighQuotient A hA lambdaMin hLambdaMin u hu

/-- For every nonzero vector, the real part of the Rayleigh quotient of a Hermitian matrix
lies in the closed interval between its least and greatest eigenvalues. -/
theorem rayleighQuotient_mem_Icc_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin lambdaMax : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax)
    (u : EuclideanSpace ℂ (Fin n)) (hu : u ≠ 0) :
    Complex.re (Matrix.rayleighQuotient A u) ∈ Set.Icc lambdaMin lambdaMax :=
  by
    -- The final interval statement is exactly the conjunction of the two one-sided bounds.
    constructor
    · exact isLeast_eigenvalue_le_rayleighQuotient A hA lambdaMin hLambdaMin u hu
    · exact rayleighQuotient_le_of_isGreatest_eigenvalue A hA lambdaMax hLambdaMax u hu

/-- For a Hermitian matrix, the residual obtained by shifting the Euclidean matrix action
by the real part of its Rayleigh quotient is orthogonal to the generating vector. -/
lemma rayleighResidual_inner_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)) :
    let rq := Complex.re (Matrix.rayleighQuotient A u)
    inner ℂ (A.toEuclideanLin u - (rq : ℂ) • u) u = 0 := by
  change inner ℂ (A.toEuclideanLin u - (Complex.re (Matrix.rayleighQuotient A u) : ℂ) • u) u = 0
  by_cases hu : u = 0
  · simp [hu]
  · have hAu :
        inner ℂ (A.toEuclideanLin u) u = dotProduct (star u.ofLp) (A.mulVec u.ofLp) := by
      have hSymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
      have hself :
          inner ℂ (A.toEuclideanLin u) u =
            (((A.toEuclideanLin.toContinuousLinearMap).reApplyInnerSelf u : ℂ)) := by
        change inner ℂ ((LinearMap.toContinuousLinearMap A.toEuclideanLin) u) u =
          (((A.toEuclideanLin.toContinuousLinearMap).reApplyInnerSelf u : ℂ))
        symm
        exact hSymm.coe_reApplyInnerSelf_apply u
      calc
        inner ℂ (A.toEuclideanLin u) u
            = (((A.toEuclideanLin.toContinuousLinearMap).reApplyInnerSelf u : ℂ)) := hself
        _ = dotProduct (star u.ofLp) (A.mulVec u.ofLp) := by
              simpa using toEuclideanLin_reApplyInnerSelf_eq_dotProduct_mulVec A hA u
    have huu : inner ℂ u u = dotProduct (star u.ofLp) u.ofLp := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have hden : dotProduct (star u.ofLp) u.ofLp ≠ 0 := by
      rw [← huu]
      exact inner_self_ne_zero.mpr hu
    have hshift :
        inner ℂ ((Complex.re (Matrix.rayleighQuotient A u) : ℂ) • u) u =
          (Complex.re (Matrix.rayleighQuotient A u) : ℂ) * dotProduct (star u.ofLp) u.ofLp := by
      rw [inner_smul_left, Complex.conj_ofReal, huu]
    -- Rewrite the residual orthogonality identity to the scalar equality
    -- `uᴴ A u - (uᴴ A u / uᴴ u) * (uᴴ u) = 0`.
    rw [inner_sub_left, hAu, hshift]
    rw [← Matrix.rayleighQuotient_eq_ofReal_re A hA u, Matrix.rayleighQuotient_def]
    rw [div_mul_cancel₀ _ hden, sub_self]

/-- Among real scalar shifts `μ • u` of a Hermitian matrix acting on `u`, the real part
of the Rayleigh quotient gives the smallest Euclidean residual norm. -/
theorem rayleighResidual_le_shiftResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)) (μ : ℝ) :
    let rq := Complex.re (Matrix.rayleighQuotient A u)
    ‖A.toEuclideanLin u - (rq : ℂ) • u‖ ≤ ‖A.toEuclideanLin u - (μ : ℂ) • u‖ := by
  change ‖A.toEuclideanLin u - (Complex.re (Matrix.rayleighQuotient A u) : ℂ) • u‖ ≤
    ‖A.toEuclideanLin u - (μ : ℂ) • u‖
  let r : EuclideanSpace ℂ (Fin n) :=
    A.toEuclideanLin u - (Complex.re (Matrix.rayleighQuotient A u) : ℂ) • u
  let s : EuclideanSpace ℂ (Fin n) := ((Complex.re (Matrix.rayleighQuotient A u) - μ : ℝ) : ℂ) • u
  have horth : inner ℂ r s = 0 := by
    -- The second summand is a scalar multiple of `u`, so orthogonality follows from the residual
    -- being orthogonal to `u`.
    rw [show s = ((Complex.re (Matrix.rayleighQuotient A u) - μ : ℝ) : ℂ) • u by rfl]
    rw [inner_smul_right, rayleighResidual_inner_eq_zero A hA u]
    simp
  have hdecomp : A.toEuclideanLin u - (μ : ℂ) • u = r + s := by
    -- The shifted residual splits into the Rayleigh residual plus a multiple of `u`.
    unfold r s
    have hcast :
        (((Complex.re (Matrix.rayleighQuotient A u) - μ : ℝ) : ℂ) • u) =
          (((Complex.re (Matrix.rayleighQuotient A u) : ℂ) - (μ : ℂ)) • u) := by
      simp
    rw [hcast]
    rw [sub_smul]
    abel
  have hsq : ‖r + s‖ * ‖r + s‖ = ‖r‖ * ‖r‖ + ‖s‖ * ‖s‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r s horth
  have hsq_le :
      ‖r‖ * ‖r‖ ≤ ‖A.toEuclideanLin u - (μ : ℂ) • u‖ * ‖A.toEuclideanLin u - (μ : ℂ) • u‖ := by
    have hs_nonneg : 0 ≤ ‖s‖ * ‖s‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ‖r‖ * ‖r‖ ≤ ‖r‖ * ‖r‖ + ‖s‖ * ‖s‖ := by linarith
      _ = ‖r + s‖ * ‖r + s‖ := by rw [hsq]
      _ = ‖A.toEuclideanLin u - (μ : ℂ) • u‖ * ‖A.toEuclideanLin u - (μ : ℂ) • u‖ := by
            rw [← hdecomp]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [r] using hsq_le)

end Matrix
