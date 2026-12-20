/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Broyden.SelfScaling
public import ReasLib.Analysis.Matrix.Spectrum.Complexification
import ReasLib.Analysis.Matrix.SpectralBounds
import ReasLib.LinearAlgebra.Matrix.DotProduct.Projection
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral bounds for self-scaling Broyden updates

With the same vector in both secant slots, the unit-scale update of a
real Hermitian matrix preserves an eigenvalue interval with positive
lower endpoint containing one, under the stated nonzero denominator
conditions and for an interpolation parameter in the unit interval.
The proof bounds the update between the DFP and BFGS endpoint matrices
in the positive semidefinite order. An explicit similarity transfers
the interval bound to the complex spectrum of an inverse Broyden
update multiplied by a matrix.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-- If `R` is Hermitian, then the self-scaling self-update
`Broyden.selfScalingInverseUpdate R r r φ γ` remains Hermitian for every `φ` and `γ`. -/
theorem ssvmInverseUpdate_self_isHermitian
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) :
    (Broyden.selfScalingInverseUpdate R r r φ γ).IsHermitian := by
  have hRsymm := Matrix.isHermitian_iff_isSymm.mp hR
  have hDfp : (dfpInverseUpdate R r r).IsHermitian := by
    rw [dfpInverseUpdate_eq_of_isSymm hRsymm]
    exact Matrix.inverseDFPUpdate_isHermitian hR _ _
  have hCorrection : (Matrix.vecMulVec (Broyden.selfScalingCorrection R r r)
      (Broyden.selfScalingCorrection R r r)).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hTail : (Matrix.vecMulVec r r).IsHermitian := by
    simp [Matrix.IsHermitian]
  unfold Broyden.selfScalingInverseUpdate
  exact ((hDfp.add (hCorrection.smul (IsSelfAdjoint.all _))).smul
    (IsSelfAdjoint.all _)).add (hTail.smul (IsSelfAdjoint.all _))

/-- The unit-scale self-update of a real Hermitian matrix is Hermitian. -/
theorem ssvmInverseUpdate_self_one_isHermitian
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    (Broyden.selfScalingInverseUpdate R r r φ 1).IsHermitian := by
  simpa using ssvmInverseUpdate_self_isHermitian hR r φ 1

namespace Broyden

/-- With positive metric curvature, the unit-scale self-update for `φ ∈ [0, 1]`
lies between the DFP and full rank-one correction endpoints in semidefinite order. -/
lemma selfScalingSelfOne_semidefiniteSegment
    {R : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n))
    {φ : ℝ}
    (hrRr_pos : 0 < dotProduct r (R.mulVec r)) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    ((selfScalingInverseUpdate R r r φ 1 - dfpInverseUpdate R r r).PosSemidef ∧
      (selfScalingInverseUpdate R r r 1 1 - selfScalingInverseUpdate R r r φ 1).PosSemidef) := by
  let C :=
    (dotProduct r (R.mulVec r)) •
      Matrix.vecMulVec (selfScalingCorrection R r r) (selfScalingCorrection R r r)
  have hC : C.PosSemidef := by
    -- The common SSVM direction correction is a nonnegative scalar multiple of a self outer
    -- product.
    dsimp [C]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul hrRr_pos.le
  constructor
  · -- The lower endpoint-to-`φ` difference is `φ • C`.
    have hEq :
        selfScalingInverseUpdate R r r φ 1 - dfpInverseUpdate R r r = φ • C := by
      simp only [selfScalingInverseUpdate, sub_self, zero_mul, zero_smul, add_zero, one_smul]
      ext i j
      simp [C, Matrix.vecMulVec_apply, sub_eq_add_neg]
      ring
    rw [hEq]
    exact hC.smul hφ.1
  · -- The `φ`-to-upper-endpoint difference is `(1 - φ) • C`.
    have hEq :
        selfScalingInverseUpdate R r r 1 1 - selfScalingInverseUpdate R r r φ 1 = (1 - φ) • C := by
      simp only [selfScalingInverseUpdate, sub_self, zero_mul, zero_smul, add_zero, one_smul]
      ext i j
      simp [C, Matrix.vecMulVec_apply, sub_eq_add_neg]
      ring
    rw [hEq]
    exact hC.smul (sub_nonneg.mpr hφ.2)

/-- The quadratic form of a scalar identity is the scalar times the squared
length of its argument. -/
private lemma scalarIdentity_dotProduct_mulVec
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dotProduct x (((c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x) = c * dotProduct x x := by
  -- Normalize the scalar-identity action to scalar multiplication on the vector itself.
  simp [Matrix.smul_mulVec, dotProduct_smul]

/-- For a Hermitian base matrix and nonzero metric curvature, the self-scaling
self-update at `φ = γ = 1` agrees with the compact BFGS inverse update. -/
lemma selfScalingSelfOne_eq_bfgs
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrRr : dotProduct r (R.mulVec r) ≠ 0) :
    selfScalingInverseUpdate R r r 1 1 = bfgsInverseUpdate R r r := by
  simpa [inverseUpdate] using
    selfScalingInverseUpdate_one (Matrix.isHermitian_iff_isSymm.mp hR) r r 1 hrRr

/-- The DFP self-update preserves the lower scalar bound on a real Hermitian
base matrix when the squared length is nonzero, metric curvature is positive,
and the lower scalar lies between zero and one. -/
lemma dfpSelf_lowerScalarBound
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    {lambdaMin lambdaMax : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr_pos : 0 < dotProduct r (R.mulVec r))
    (hLambdaMin_nonneg : 0 ≤ lambdaMin) (hLower : (R - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax) :
    ((dfpInverseUpdate R r r) - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hRsymm : R.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hR
  have hDfpEq := dfpInverseUpdate_eq_of_isSymm hRsymm r r
  have hDfpHerm : (dfpInverseUpdate R r r).IsHermitian := by
    rw [hDfpEq]
    exact Matrix.inverseDFPUpdate_isHermitian hR _ _
  have hScalarHerm : (lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    -- Scalar multiples of the identity are Hermitian over `ℝ`.
    simp [Matrix.isSymm_one.smul lambdaMin]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hDfpHerm.sub hScalarHerm) ?_
  intro x
  let xPt : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  let α : ℝ := dotProduct xPt (R.mulVec r) / dotProduct r (R.mulVec r)
  let z : EuclideanSpace ℝ (Fin n) := xPt - α • r
  let β : ℝ := (dotProduct r xPt)^2 / dotProduct r r
  have hLower_eval : lambdaMin * dotProduct z z ≤ dotProduct z (R.mulVec z) := by
    -- Evaluate the lower scalar bound on the completed-square residual.
    have hz :
        0 ≤ dotProduct z (((R - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec z)) := hLower.dotProduct_mulVec_nonneg z
    have hz' : 0 ≤ dotProduct z (R.mulVec z) - lambdaMin * dotProduct z z := by
      simpa [Matrix.sub_mulVec, dotProduct_sub, scalarIdentity_dotProduct_mulVec] using hz
    exact sub_nonneg.mp hz'
  have hProjection :
      dotProduct xPt xPt - β ≤ dotProduct z z := by
    -- The residual norm dominates the orthogonal-projection remainder.
    simpa [xPt, α, z, β] using
      dotProduct_sub_smul_self_ge_projection (r := r) (x := xPt) hrr α
  have hScaleProjection :
      lambdaMin * (dotProduct xPt xPt - β) ≤ lambdaMin * dotProduct z z := by
    -- `lambdaMin ≥ 0` lets the projection bound pass through scalar multiplication.
    exact mul_le_mul_of_nonneg_left hProjection hLambdaMin_nonneg
  have hβ_nonneg : 0 ≤ β := by
    -- The projection-energy term is nonnegative because `dotProduct r r > 0`.
    have hrr_nonneg : 0 ≤ dotProduct r r := dotProduct_self_nonneg r.ofLp
    exact div_nonneg (sq_nonneg _) hrr_nonneg
  have hβ_scale : lambdaMin * β ≤ β := by
    -- The source hypothesis `lambdaMin ≤ 1` upgrades the secant term from `lambdaMin β` to `β`.
    simpa using mul_le_mul_of_nonneg_right hOne.1 hβ_nonneg
  have hMain :
      lambdaMin * dotProduct xPt xPt ≤ dotProduct z (R.mulVec z) + β := by
    -- Combine the lower scalar bound on `R` with the projection estimate and the secant term.
    nlinarith [hLower_eval, hScaleProjection, hβ_scale]
  have hCompleted :
      dotProduct xPt ((dfpInverseUpdate R r r).mulVec xPt) = dotProduct z (R.mulVec z) + β := by
    rw [hDfpEq]
    exact Matrix.inverseDFPUpdate_quadraticForm_eq_completedSquare hR
      r.ofLp r.ofLp xPt.ofLp hrr hrRr_pos.ne'
  have hx :
      0 ≤ dotProduct xPt ((((dfpInverseUpdate R r r) - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ))).mulVec xPt) := by
    -- Rewrite the target quadratic form to the completed-square normal form and compare it with
    -- `lambdaMin * ‖x‖²`.
    rw [Matrix.sub_mulVec, dotProduct_sub, scalarIdentity_dotProduct_mulVec, hCompleted]
    nlinarith [hMain]
  simpa [xPt] using hx

/-- The upper scalar gap at the full unit-scale self-update splits into the base
upper gap on the orthogonal residual and the projection energy scaled by
`lambdaMax - 1`. -/
private lemma bfgsSelfUpperPointwise_gap
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r x : EuclideanSpace ℝ (Fin n)) {lambdaMax : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0) :
    let z := x - (dotProduct r x / dotProduct r r) • r
    let β := (dotProduct r x)^2 / dotProduct r r
    dotProduct x (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - selfScalingInverseUpdate R r r 1 1).mulVec x)) =
      dotProduct z (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - R).mulVec z)) + (lambdaMax - 1) * β := by
  let z : EuclideanSpace ℝ (Fin n) := x - (dotProduct r x / dotProduct r r) • r
  let β : ℝ := (dotProduct r x)^2 / dotProduct r r
  have hProjection : dotProduct z z + β = dotProduct x x := by
    -- Rewrite the Euclidean norm of `x` into the orthogonal residual plus the projection energy.
    simpa [z, β] using dotProduct_projection_split (r := r) (x := x) hrr
  have hCompleted :
      dotProduct x ((selfScalingInverseUpdate R r r 1 1).mulVec x) =
        dotProduct z (R.mulVec z) + β := by
    rw [selfScalingSelfOne_eq_bfgs hR r hrRr]
    simpa [z, β] using BFGS.inverseUpdate_self_quadraticForm hR r x hrr
  calc
    dotProduct x (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - selfScalingInverseUpdate R r r 1 1).mulVec x))
        = lambdaMax * dotProduct x x - dotProduct x ((selfScalingInverseUpdate R r r 1 1).mulVec x) := by
            rw [Matrix.sub_mulVec, dotProduct_sub, scalarIdentity_dotProduct_mulVec]
    _ = lambdaMax * (dotProduct z z + β) - (dotProduct z (R.mulVec z) + β) := by
          rw [← hProjection, hCompleted]
    _ = (lambdaMax * dotProduct z z - dotProduct z (R.mulVec z)) + (lambdaMax - 1) * β := by
          ring
    _ = dotProduct z (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - R).mulVec z)) + (lambdaMax - 1) * β := by
          rw [Matrix.sub_mulVec, dotProduct_sub, scalarIdentity_dotProduct_mulVec]

/-- The upper-gap quadratic form of the full unit-scale self-update is nonnegative
when the base matrix satisfies the upper scalar bound and the upper scalar is
at least one. -/
private lemma bfgsSelfUpperPointwise_nonneg
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    {lambdaMin lambdaMax : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0)
    (hUpper : (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - R).PosSemidef)
    (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dotProduct x (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - selfScalingInverseUpdate R r r 1 1).mulVec x)) := by
  let z : EuclideanSpace ℝ (Fin n) := x - (dotProduct r x / dotProduct r r) • r
  let β : ℝ := (dotProduct r x)^2 / dotProduct r r
  have hz :
      0 ≤ dotProduct z (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - R).mulVec z)) := by
    -- Evaluate the upper scalar bound on the orthogonal residual from the projection split.
    simpa [z] using hUpper.dotProduct_mulVec_nonneg z
  have hrr_nonneg : 0 ≤ dotProduct r r := dotProduct_self_nonneg r.ofLp
  have hβ_nonneg : 0 ≤ β := by
    -- The projection-energy term is nonnegative because its numerator and denominator are.
    exact div_nonneg (sq_nonneg (dotProduct r x)) hrr_nonneg
  have hScale_nonneg : 0 ≤ (lambdaMax - 1) * β := by
    -- The interval hypothesis supplies `1 ≤ lambdaMax`, so the extra projection term is
    -- nonnegative.
    exact mul_nonneg (sub_nonneg.mpr hOne.2) hβ_nonneg
  rw [bfgsSelfUpperPointwise_gap hR r x hrr hrRr]
  nlinarith [hz, hScale_nonneg]

/-- The full unit-scale self-update preserves the upper scalar bound of a real
Hermitian base matrix when both denominators are nonzero and the upper scalar
is at least one. -/
lemma bfgsSelf_upperScalarBound
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    {lambdaMin lambdaMax : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0)
    (hUpper : (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - R).PosSemidef)
    (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax) :
    (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - selfScalingInverseUpdate R r r 1 1).PosSemidef := by
  have hScalarHerm : (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    -- Scalar multiples of the identity are Hermitian over `ℝ`.
    simp [Matrix.isSymm_one.smul lambdaMax]
  have hEndpointHerm : (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - selfScalingInverseUpdate R r r 1 1).IsHermitian := by
    exact hScalarHerm.sub (ssvmInverseUpdate_self_one_isHermitian hR r 1)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hEndpointHerm ?_
  intro x
  let xPt : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  -- Apply the pointwise inequality to the Euclidean vector with coordinates `x`.
  simpa [xPt] using bfgsSelfUpperPointwise_nonneg hR r hrr hrRr hUpper hOne xPt

/-- If every indexed eigenvalue of a Hermitian representative `R_k` lies in
`Set.Icc lambdaMin lambdaMax`, `0 < lambdaMin`, `1 ∈ Set.Icc lambdaMin lambdaMax`, and
`φ ∈ Set.Icc (0 : ℝ) 1`, then every indexed eigenvalue of
`R_(k+1)^φ = selfScalingInverseUpdate R_k r r φ 1` remains in `Set.Icc lambdaMin lambdaMax`. -/
theorem selfScalingSelfOne_eigenvalues_mem_Icc
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    {φ lambdaMin lambdaMax : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0)
    (hLambdaMin_pos : 0 < lambdaMin) (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax)
    (hBounds : ∀ i : Fin n, hR.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    let Rφ := selfScalingInverseUpdate R r r φ 1
    let hRφ : Rφ.IsHermitian := ssvmInverseUpdate_self_isHermitian hR r φ 1
    hRφ.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax := by
  let Rφ : Matrix (Fin n) (Fin n) ℝ := selfScalingInverseUpdate R r r φ 1
  let hRφ : Rφ.IsHermitian := ssvmInverseUpdate_self_isHermitian hR r φ 1
  have hRpos : R.PosDef := by
    -- A positive spectral lower bound makes `R` positive definite.
    rw [hR.posDef_iff_eigenvalues_pos]
    intro j
    exact lt_of_lt_of_le hLambdaMin_pos (hBounds j).1
  have hr_ne : r ≠ 0 := by
    -- A nonzero Euclidean norm denominator forces the secant vector to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  have hrRr_pos : 0 < dotProduct r (R.mulVec r) := by
    -- Positive definiteness of `R` upgrades the curvature denominator to strict positivity.
    simpa using hRpos.dotProduct_mulVec_pos (by simpa using hr_ne)
  obtain ⟨hLowerR, hUpperR⟩ := Matrix.IsHermitian.scalarBounds_of_eigenvalues_mem_Icc hR hBounds
  have hLower0 :
      ((dfpInverseUpdate R r r) - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    dfpSelf_lowerScalarBound
      hR r hrr hrRr_pos hLambdaMin_pos.le hLowerR hOne
  have hUpper1 :
      (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - selfScalingInverseUpdate R r r 1 1).PosSemidef :=
    bfgsSelf_upperScalarBound hR r hrr hrRr hUpperR hOne
  obtain ⟨hMonLower, hMonUpper⟩ :=
    selfScalingSelfOne_semidefiniteSegment (R := R) r hrRr_pos hφ
  have hLowerφ : (Rφ - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    -- Convert the endpoint and segment bounds to matrix order and use transitivity.
    have hLower0Order : lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ dfpInverseUpdate R r r := by
      simpa [Matrix.le_iff] using hLower0
    have hMonLowerOrder : dfpInverseUpdate R r r ≤ Rφ := by
      simpa [Rφ, Matrix.le_iff] using hMonLower
    simpa [Matrix.le_iff] using le_trans hLower0Order hMonLowerOrder
  have hUpperφ : (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - Rφ).PosSemidef := by
    -- Convert the endpoint and segment bounds to matrix order and use transitivity.
    have hUpper1Order : selfScalingInverseUpdate R r r 1 1 ≤ lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa [Matrix.le_iff] using hUpper1
    have hMonUpperOrder : Rφ ≤ selfScalingInverseUpdate R r r 1 1 := by
      simpa [Rφ, Matrix.le_iff] using hMonUpper
    simpa [Matrix.le_iff] using le_trans hMonUpperOrder hUpper1Order
  -- Apply the generic Hermitian scalar-bound closing lemma to the updated representative.
  simpa [Rφ, hRφ] using Matrix.IsHermitian.eigenvalue_mem_Icc_of_scalarBounds hRφ hLowerφ hUpperφ i

/-- If all eigenvalues of a Hermitian representative `R_k` lie in
`Set.Icc lambdaMin lambdaMax`, `0 < lambdaMin`, `1 ∈ Set.Icc lambdaMin lambdaMax`, and the SSVM
denominators `dotProduct r r` and `dotProduct r (R.mulVec r)` are nonzero, then for
`φ ∈ Set.Icc (0 : ℝ) 1` every real eigenvalue of `R_(k+1)^φ = selfScalingInverseUpdate R_k r r φ 1` stays in the same interval. -/
theorem selfScalingSelfOne_hasEigenvalue_mem_Icc
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    {φ lambdaMin lambdaMax : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0)
    (hLambdaMin_pos : 0 < lambdaMin) (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax)
    (hBounds : ∀ i : Fin n, hR.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue ((selfScalingInverseUpdate R r r φ 1).toLin') μ) :
    μ ∈ Set.Icc lambdaMin lambdaMax := by
  let Rφ := selfScalingInverseUpdate R r r φ 1
  let hRφ : Rφ.IsHermitian := ssvmInverseUpdate_self_isHermitian hR r φ 1
  have hμSpec : μ ∈ spectrum ℝ Rφ := by
    -- Move the real eigenvalue of the linear map back to the matrix spectrum.
    simpa [Rφ] using
      (show μ ∈ spectrum ℝ ((selfScalingInverseUpdate R r r φ 1).toLin') from
        Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ)
  have hμRange : μ ∈ Set.range hRφ.eigenvalues := by
    -- Hermitian real spectra are exactly the range of indexed eigenvalues.
    simpa [Rφ, hRφ.spectrum_real_eq_range_eigenvalues] using hμSpec
  rcases hμRange with ⟨i, hi⟩
  -- Reduce the real-eigenvalue statement to the indexed eigenvalue statement.
  simpa [Rφ, hRφ, hi] using
    selfScalingSelfOne_eigenvalues_mem_Icc
      hR r hrr hrRr hLambdaMin_pos hOne hBounds hφ i

section ProductSpectrum

variable {Hk G R : Matrix (Fin n) (Fin n) ℝ} {Q : (Matrix (Fin n) (Fin n) ℝ)ˣ} (s y r : EuclideanSpace ℝ (Fin n)) {φ lambdaMin lambdaMax : ℝ}

/-- Suppose a real Hermitian matrix has all eigenvalues in a positive closed
interval containing one. If both self-update denominators are nonzero and
`φ ∈ [0, 1]`, a Broyden inverse update times `G` that is similar to the
unit-scale self-update has complexified spectrum in the real image of the interval. -/
theorem inverseUpdate_mul_spectrum_subset_Icc
    (hR : R.IsHermitian)
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0)
    (hSimilarity :
      selfScalingInverseUpdate R r r φ 1 =
        Q * (inverseUpdate Hk s y φ * G) * Q⁻¹)
    (hLambdaMin_pos : 0 < lambdaMin) (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax)
    (hBounds : ∀ i : Fin n, hR.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    spectrum ℂ
        (((inverseUpdate Hk s y φ) * G).map (algebraMap ℝ ℂ)) ⊆
      (Complex.ofReal '' Set.Icc lambdaMin lambdaMax : Set ℂ) := by
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  let Rφ : Matrix (Fin n) (Fin n) ℝ := selfScalingInverseUpdate R r r φ 1
  let A : Matrix (Fin n) (Fin n) ℝ := (inverseUpdate Hk s y φ) * G
  let hRφ : Rφ.IsHermitian := ssvmInverseUpdate_self_isHermitian hR r φ 1
  let QC : (Matrix (Fin n) (Fin n) ℂ)ˣ := Units.map (RingHom.mapMatrix f).toMonoidHom Q
  have hSimilarityC :
      Rφ.map f = (QC : Matrix (Fin n) (Fin n) ℂ) * A.map f * QC⁻¹ := by
    -- Complexify the explicit similarity witness so `spectrum.units_conjugate` applies.
    change f.mapMatrix Rφ = f.mapMatrix (↑Q) * f.mapMatrix A * f.mapMatrix (↑(Q⁻¹))
    rw [← map_mul, ← map_mul]
    exact congrArg f.mapMatrix hSimilarity
  have hConj :
      spectrum ℂ ((QC : Matrix (Fin n) (Fin n) ℂ) * A.map f * QC⁻¹) = spectrum ℂ (A.map f) := by
    -- Conjugation by the mapped unit preserves the complex spectrum.
    simpa [QC] using (spectrum.units_conjugate (R := ℂ) (a := A.map f) (u := QC))
  intro z hz
  have hzRφ : z ∈ spectrum ℂ (Rφ.map f) := by
    -- Rewrite the updated product matrix spectrum through the explicit similarity.
    rw [hSimilarityC, hConj]
    exact hz
  have hRφC : (Rφ.map f).IsHermitian := by
    -- Mapping a real Hermitian matrix to `ℂ` preserves Hermitian symmetry.
    exact hRφ.map f (fun x => by simp [f])
  rw [hRφC.spectrum_eq_image_range] at hzRφ
  rcases hzRφ with ⟨x, hxRange, rfl⟩
  rcases hxRange with ⟨i, rfl⟩
  refine ⟨hRφC.eigenvalues i, ?_, rfl⟩
  have hiSpecMap : hRφC.eigenvalues i ∈ spectrum ℝ (Rφ.map f) :=
    hRφC.eigenvalues_mem_spectrum_real i
  have hiSpec : hRφC.eigenvalues i ∈ spectrum ℝ Rφ := by
    -- Real spectral points of the mapped matrix come from real spectral points of the source.
    exact AlgHom.spectrum_apply_subset (Algebra.ofId ℝ ℂ).mapMatrix Rφ hiSpecMap
  have hiRange : hRφC.eigenvalues i ∈ Set.range hRφ.eigenvalues := by
    -- Move back to indexed eigenvalues of the real Hermitian representative.
    simpa [Rφ, hRφ.spectrum_real_eq_range_eigenvalues] using hiSpec
  rcases hiRange with ⟨j, hj⟩
  -- Apply the core representative interval theorem at the matching real indexed eigenvalue.
  simpa [hj] using
    selfScalingSelfOne_eigenvalues_mem_Icc
      hR r hrr hrRr hLambdaMin_pos hOne hBounds hφ j

/-- Under the same Hermitian spectral, curvature, interpolation, and similarity
hypotheses, each real eigenvalue of the Broyden inverse update times `G` belongs
to the original interval. -/
theorem inverseUpdate_mul_hasEigenvalue_mem_Icc
    (hR : R.IsHermitian)
    (hrr : dotProduct r r ≠ 0) (hrRr : dotProduct r (R.mulVec r) ≠ 0)
    (hSimilarity :
      selfScalingInverseUpdate R r r φ 1 =
        Q * (inverseUpdate Hk s y φ * G) * Q⁻¹)
    (hLambdaMin_pos : 0 < lambdaMin) (hOne : 1 ∈ Set.Icc lambdaMin lambdaMax)
    (hBounds : ∀ i : Fin n, hR.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (((inverseUpdate Hk s y φ) * G).toLin') μ) :
    μ ∈ Set.Icc lambdaMin lambdaMax := by
  let A : Matrix (Fin n) (Fin n) ℝ := (inverseUpdate Hk s y φ) * G
  have hSpectrum :
      spectrum ℂ (A.map (algebraMap ℝ ℂ)) ⊆
        (Complex.ofReal '' Set.Icc lambdaMin lambdaMax : Set ℂ) :=
    inverseUpdate_mul_spectrum_subset_Icc
      (s := s) (y := y) (r := r)
      hR hrr hrRr hSimilarity hLambdaMin_pos hOne hBounds hφ
  exact Matrix.hasEigenvalue_mem_Icc_of_complexSpectrum_subset hSpectrum hμ

end ProductSpectrum

end Broyden
