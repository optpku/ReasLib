/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawObservable
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ProjectionDomain
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientGermTransport
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CanonicalFrameSlope
import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.SecondGradientCoordinates
import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ObservableGermTransport
import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusJetCertificates
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusTransport
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.LinearAlgebra.Matrix.OrientedEigenframe
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.Optimization.DFP.TwoPhaseControls
import all ReasLib.Geometry.Euclidean.Plane.SignedAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical amplitude and frame-angle germs

The physical projections along the mixed independent-radius path agree
locally with scalar formulas obtained from the raw gradient and frame.
The amplitude ratio has constant term one, zero linear term, and an
explicit quadratic coefficient. The signed frame angle has leading term
`-3 * r`. On the prescribed mixed parameter sets these expansions have
uniform cubic and quadratic remainders, respectively.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- The displayed amplitude coefficient array evaluates to its constant plus
    quadratic polynomial. -/
private lemma mixedAmplitudeCoefficientPolynomial (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    ∑ n : Fin 3,
        (![1, 0,
          (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n * r ^ (n : ℕ) =
      1 + ((θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18) * r ^ 2 := by
  simp [Fin.sum_univ_succ]

/-- The displayed frame-angle coefficient array evaluates to the linear polynomial
    `-3 * r`. -/
private lemma mixedFrameAngleCoefficientPolynomial (r : ℝ) :
    ∑ n : Fin 2, (![0, -3] : Fin 2 → ℝ) n * r ^ (n : ℕ) = -3 * r := by
  simp [Fin.sum_univ_succ]

/-- Simultaneous negation preserves a positive fixed-frame low coordinate. -/
private lemma orientedLowCoordinate_eq_of_fixedFrameCoordinates_neg
    (a b d q u : ℝ) (v : Fin 2 → ℝ)
    (hcoords :
      (EuclideanPlane.frame (RealSymmetric2.lowVector a b d)).transpose.mulVec v =
        ![q, u]) (hq : 0 < q) :
    (OrientedEigenframe.frame a b d (WithLp.toLp 2 (-v))).transpose.mulVec (-v) 0 = q := by
  -- Negating the input flips the oriented frame and the updated coordinates together.
  have hinner : inner ℝ (RealSymmetric2.lowVector a b d)
      (WithLp.toLp 2 v) = q := by
    have hzero := congrArg (fun w : Fin 2 → ℝ ↦ w 0) hcoords
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      EuclideanPlane.frame, PiLp.inner_apply, mul_comm] using hzero
  have hinnerNe : inner ℝ (RealSymmetric2.lowVector a b d)
      (WithLp.toLp 2 v) ≠ 0 := by
    rw [hinner]
    exact ne_of_gt hq
  rw [WithLp.toLp_neg,
    orientedEigenframe_frame_negate_gradient_of_inner_ne_zero a b d
      (WithLp.toLp 2 v) hinnerNe]
  simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  exact orientedEigenframe_lowCoordinate_eq_of_positive_coordinate a b d q u v hcoords hq

/-- The independent raw amplitude has its unit removable value at radius zero. -/
private lemma mixedIndependentRawAmplitude_zeroRadius (b : ℝ) :
    mixedIndependentRawAmplitude b 0 2 1 = 1 := by
  have hprojection := observableMap_projections_zeroRadius b
  have hamp : (observableMap b (0, 2, 1)).amplitudeRatio = 1 := by
    exact congrArg Prod.fst hprojection
  have hraw := mixedObservable_amplitude_eq_independentRaw b 0 2 1
  calc
    mixedIndependentRawAmplitude b 0 2 1 =
        (observableMap b (0, 2, 1)).amplitudeRatio := hraw.symm
    _ = 1 := hamp

/-- The tangent quotient of two fixed low-vector frames is expressed by their
    off-diagonal entries and low-frame gaps. -/
private lemma mixedCanonicalFrameSlope_eq_lowVectorQuotient
    (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ)
    (h₁ : RealSymmetric2.lowDenom a₁ b₁ d₁ ≠ 0)
    (h₂ : RealSymmetric2.lowDenom a₂ b₂ d₂ ≠ 0) :
    (EuclideanPlane.frame (RealSymmetric2.lowVector a₁ b₁ d₁) *
        EuclideanPlane.frame (RealSymmetric2.lowVector a₂ b₂ d₂)) 1 0 /
      (EuclideanPlane.frame (RealSymmetric2.lowVector a₁ b₁ d₁) *
        EuclideanPlane.frame (RealSymmetric2.lowVector a₂ b₂ d₂)) 0 0 =
      (-(b₁ * (d₂ - RealSymmetric2.low a₂ b₂ d₂) +
          (d₁ - RealSymmetric2.low a₁ b₁ d₁) * b₂) /
        ((d₁ - RealSymmetric2.low a₁ b₁ d₁) *
            (d₂ - RealSymmetric2.low a₂ b₂ d₂) - b₁ * b₂)) := by
  -- Expand the two low-vector frames only at this small algebraic interface.
  have hmul := Matrix.two_mul_expl
    (EuclideanPlane.frame (RealSymmetric2.lowVector a₁ b₁ d₁))
    (EuclideanPlane.frame (RealSymmetric2.lowVector a₂ b₂ d₂))
  rw [hmul.2.2.1, hmul.1]
  simp only [EuclideanPlane.frame, EuclideanPlane.perp_apply,
    RealSymmetric2.lowVector, RealSymmetric2.lowRaw, PiLp.smul_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  calc
    _ = (-(b₁ * (d₂ - RealSymmetric2.low a₂ b₂ d₂) +
            (d₁ - RealSymmetric2.low a₁ b₁ d₁) * b₂) *
          ((RealSymmetric2.lowDenom a₁ b₁ d₁)⁻¹ * (RealSymmetric2.lowDenom a₂ b₂ d₂)⁻¹)) /
        (((d₁ - RealSymmetric2.low a₁ b₁ d₁) *
            (d₂ - RealSymmetric2.low a₂ b₂ d₂) - b₁ * b₂) *
          ((RealSymmetric2.lowDenom a₁ b₁ d₁)⁻¹ * (RealSymmetric2.lowDenom a₂ b₂ d₂)⁻¹)) := by
      congr 1 <;> ring
    _ = _ := mul_div_mul_right _ _ (mul_ne_zero (inv_ne_zero h₁) (inv_ne_zero h₂))

/-- The lower-left/upper-left slope is unchanged by a nonzero global scalar sign. -/
private lemma mixedFrameSlope_smul_invariant
    (σ : ℝ) (hσ : σ ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M 0 0 ≠ 0) :
    (σ • M) 1 0 / (σ • M) 0 0 = M 1 0 / M 0 0 := by
  -- Cancel the common nonzero scalar after exposing matrix scalar application.
  simp only [smul_eq_mul, Matrix.smul_apply]
  field_simp [hσ, hM]

/-- An analytic independent-radius path restricts to a twice continuously differentiable
    radius slice at each fixed parameter. -/
private theorem mixedRadiusSlice_contDiffAt_of_analyticAt
    {F : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (θ : ℝ × ℝ × ℝ) (hF : AnalyticAt ℝ F (θ, 0)) :
    ContDiffAt ℝ 2 (fun r : ℝ ↦ F (θ, r)) 0 := by
  have hpath : AnalyticAt ℝ
      (fun r : ℝ ↦ (θ, r)) 0 := by
    fun_prop
  exact (hF.comp hpath).contDiffAt (n := 2)

/-- The raw relative-frame slope agrees with the normalized fixed-frame quotient
    on the punctured projection domain. -/
private lemma mixedRawFrameAngleSlope_eq_canonical_of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ) (hdomain : mixedRawProjectionDomain θ r)
    (hGlo : 0 < (independentRadiusSecondGradient (θ, r)).1) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ r = canonicalFrameSlope θ r := by
  -- The domain certificate supplies the nonzero radius, positive input metric,
  -- first-step spectral data, and the first low-gradient denominator.
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  let p : ℝ := (input θ r).2.1
  let h : ℝ := (input θ r).2.2
  have hrSq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hinitial : (Matrix.diagonal ![h * p * r ^ 2, h] :
      Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (mul_pos hh hp) hrSq
    · exact hh
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  have htauFirst : 0 < (TwoPhaseControls.first θ.1).tau :=
    TwoPhaseControls.tau_pos θ.1 0
  have hgradientFirst : (![(1 : ℝ), p * r] : Fin 2 → ℝ) ≠ 0 := by
    intro hzero
    have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
    norm_num at hzeroFirst
  have hfirstRaw := independentRawStep_first_eq θ.1 r p h hinitial hcontrols.1
    htauFirst hgradientFirst hr
  let t₁ := independentFirstResiduals θ.1 r p h
  let M₁ := independentFirstMetric θ.1 r p h
  let v₁ := independentFirstGradient θ.1 r p
  let F₁ := EuclideanPlane.frame
    (RealSymmetric2.lowVector (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  have hspectralFirst : independentRadiusFirstSpectral (θ, r) =
      independentFirstSpectralFactors θ.1 r p h := by
    rfl
  have hgradientFactorsFirst : independentRadiusFirstGradient (θ, r) =
      independentFirstGradientFactors θ.1 r p h := by
    rfl
  have hdenomFirst : RealSymmetric2.lowDenom
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    intro hzero
    apply hQ
    rw [hgradientFactorsFirst]
    unfold independentFirstGradientFactors
    dsimp only
    rw [hzero]
    simp
  have hhighFirst : RealSymmetric2.high
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    have hpositive : 0 < RealSymmetric2.high
        (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 := by
      simpa [H, hspectralFirst, independentFirstSpectralFactors, t₁] using hH
    exact ne_of_gt hpositive
  have hlowFirst : RealSymmetric2.low
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 = r ^ 2 * L := by
    rw [low_eq_radiusSq_mul_detFactor r t₁.1 t₁.2.1 t₁.2.2 hhighFirst]
    simp [L, hspectralFirst, independentFirstSpectralFactors, t₁]
  have hdiagFixedFirst : F₁.transpose * M₁ * F₁ =
      Matrix.diagonal ![r ^ 2 * L, H] := by
    have hmetricFirst : M₁ = RealSymmetric2.matrix
        (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hdiag := RealSymmetric2.frame_diagonalizes_of_lowDenom_ne_zero
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 hdenomFirst
    rw [hmetricFirst, hdiag]
    simp [L, H, hspectralFirst, independentFirstSpectralFactors, t₁, hlowFirst]
  have hgradFixedFirst : F₁.transpose.mulVec v₁ = ![Q, r * U] := by
    have hcoords := lowFrame_transpose_mulVec
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2
      (independentFirstGradientResiduals θ.1 r p).1
      (r * (independentFirstGradientResiduals θ.1 r p).2)
    rw [show F₁.transpose.mulVec v₁ =
        (EuclideanPlane.frame (RealSymmetric2.lowVector
          (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)).transpose.mulVec
          ![(independentFirstGradientResiduals θ.1 r p).1,
            r * (independentFirstGradientResiduals θ.1 r p).2] by rfl]
    rw [hcoords]
    ext i
    fin_cases i <;>
      simp [Q, U, hgradientFactorsFirst, independentFirstGradientFactors, t₁] <;>
      ring
  have hframeFirst :
      OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) (WithLp.toLp 2 v₁) = F₁ ∨
        OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) (WithLp.toLp 2 v₁) = -F₁ := by
    rcases orientedEigenframe_eq_fixed_or_neg (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
      (WithLp.toLp 2 v₁) with hframe | hframe
    · left
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
    · right
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
  -- The second raw step is canonical after the first-frame sign is accounted for.
  let t₂ := independentSecondResiduals θ.1 r L H Q U
  let M₂ := independentSecondMetric θ.1 r L H Q U
  let v₂ := independentSecondGradient θ.1 r L H Q U
  let S := (independentRadiusSecondSpectral (θ, r)).1
  let T := (independentRadiusSecondSpectral (θ, r)).2
  let Glo := (independentRadiusSecondGradient (θ, r)).1
  let Ghi := (independentRadiusSecondGradient (θ, r)).2
  have hdiagSecond : (Matrix.diagonal ![r ^ 2 * L, H] :
      Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos hrSq hL
    · exact hH
  have hgradientSecond : (![(1 : ℝ) • Q, (1 : ℝ) • (r * U)] : Fin 2 → ℝ) ≠ 0 := by
    intro hzero
    have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
    apply hQ
    simpa [Q] using hzeroFirst
  have hsecondRawPos := independentRawStep_second_eq θ.1 r L H Q U 1
    hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
    (by simpa using hgradientSecond) hr
  have hsecondRawCanonical :
      independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
          (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) = (M₂, v₂) := by
    simpa [M₂, v₂] using hsecondRawPos
  have hmetricSecond : M₂ = RealSymmetric2.matrix
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgradFixedSecond :
      (EuclideanPlane.frame (RealSymmetric2.lowVector
        (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec v₂ =
          ![Glo, r * Ghi] := by
    have hcoords := lowFrame_transpose_mulVec
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2
      (independentSecondGradientResiduals θ.1 r L H Q U).1
      (r * (independentSecondGradientResiduals θ.1 r L H Q U).2)
    rw [show (EuclideanPlane.frame (RealSymmetric2.lowVector
        (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec v₂ =
        (EuclideanPlane.frame (RealSymmetric2.lowVector
        (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec
          ![(independentSecondGradientResiduals θ.1 r L H Q U).1,
            r * (independentSecondGradientResiduals θ.1 r L H Q U).2] by rfl]
    rw [hcoords]
    ext i
    fin_cases i <;>
      simp [Glo, Ghi, independentRadiusSecondGradient,
        independentSecondGradientFactors, t₂] <;> ring
  have hgradientFactorsSecond : independentRadiusSecondGradient (θ, r) =
      independentSecondGradientFactors θ.1 r L H Q U := by
    rfl
  have hdenomSecond : RealSymmetric2.lowDenom
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 ≠ 0 := by
    intro hzero
    have hGloEq : Glo = 0 := by
      change (independentRadiusSecondGradient (θ, r)).1 = 0
      rw [hgradientFactorsSecond]
      unfold independentSecondGradientFactors
      dsimp only
      rw [hzero]
      simp
    exact (ne_of_gt hGlo) hGloEq
  have hM₂pos : M₂.PosDef := by
    have hrawPos := independentRawStep_metric_posDef
      (Matrix.diagonal ![r ^ 2 * L, H]) (![Q, r * U] : Fin 2 → ℝ)
      (TwoPhaseControls.second θ.1) hdiagSecond hcontrols.2
      (TwoPhaseControls.tau_pos θ.1 1) (by simpa using hgradientSecond)
    have hmetricRaw :
        (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
          (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1)).1 = M₂ := by
      simpa using congrArg Prod.fst hsecondRawCanonical
    rw [← hmetricRaw]
    exact hrawPos
  have hhighSecondPos : 0 < RealSymmetric2.high
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 := by
    have hmatrixSecond : M₂ = RealSymmetric2.matrix
        (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 := by
      exact hmetricSecond
    apply realSymmetric2_high_pos_of_posDef
    rw [← hmatrixSecond]
    simpa [M₂, independentSecondMetric, t₂]
  have hhighSecond : RealSymmetric2.high
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 ≠ 0 := ne_of_gt hhighSecondPos
  have hspectralSecond : independentRadiusSecondSpectral (θ, r) =
      independentSecondSpectralFactors θ.1 r L H Q U := by
    rfl
  have hlowSecond : RealSymmetric2.low
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 = r ^ 2 * S := by
    rw [low_eq_radiusSq_mul_detFactor r t₂.1 t₂.2.1 t₂.2.2 hhighSecond]
    simp [S, hspectralSecond, independentSecondSpectralFactors, t₂]
  let F₂ := EuclideanPlane.frame (RealSymmetric2.lowVector
    (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)
  have hframeSecond :
      OrientedEigenframe.frame (M₂ 0 0) (M₂ 0 1) (M₂ 1 1) (WithLp.toLp 2 v₂) =
          F₂ ∨
      OrientedEigenframe.frame (M₂ 0 0) (M₂ 0 1) (M₂ 1 1) (WithLp.toLp 2 v₂) =
          -F₂ := by
    rcases orientedEigenframe_eq_fixed_or_neg (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
      (WithLp.toLp 2 v₂) with hframe | hframe
    · left
      simpa [F₂, M₂, independentSecondMetric, t₂] using hframe
    · right
      simpa [F₂, M₂, independentSecondMetric, t₂] using hframe
  have hframeSecondNeg :
      OrientedEigenframe.frame (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
          (WithLp.toLp 2 (-v₂)) = F₂ ∨
      OrientedEigenframe.frame (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
          (WithLp.toLp 2 (-v₂)) = -F₂ := by
    rcases orientedEigenframe_eq_fixed_or_neg (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
      (WithLp.toLp 2 (-v₂)) with hframe | hframe
    · left
      simpa [F₂, M₂, independentSecondMetric, t₂] using hframe
    · right
      simpa [F₂, M₂, independentSecondMetric, t₂] using hframe
  have hfixed := mixedCanonicalFrameSlope_eq_lowVectorQuotient
    (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2
    (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 hdenomFirst hdenomSecond
  have hfixed' :
      (F₁ * F₂) 1 0 / (F₁ * F₂) 0 0 = canonicalFrameSlope θ r := by
    have hm1 : independentRadiusFirstMetricTriple (θ, r) =
        (r ^ 2 * t₁.1, r * t₁.2.1, t₁.2.2) := by
      rfl
    dsimp only [canonicalFrameSlope, canonicalFrameSlopeFirstE, canonicalFrameSlopeFirstX,
      canonicalFrameSlopeSecondE, canonicalFrameSlopeSecondX]
    rw [hm1]
    rw [independentRadiusSecondMetricTriple_eq]
    rw [hlowFirst, hlowSecond] at hfixed
    simpa [F₁, F₂, t₁, t₂, L, H, Q, U, S, T, Glo, Ghi] using hfixed
  change mixedRawFrameAngleSlope θ.1 r p h = canonicalFrameSlope θ r
  unfold mixedRawFrameAngleSlope mixedRawFrameAngleMatrix
  dsimp only
  rw [hfirstRaw]
  rcases hframeFirst with hfirst | hfirst
  · rw [hfirst, hdiagFixedFirst, hgradFixedFirst, hsecondRawCanonical]
    rcases hframeSecond with hsecond | hsecond
    · rw [hsecond]
      exact hfixed'
    · rw [hsecond]
      have hsign :
          (F₁ * -F₂) =
            (-1 : ℝ) •
              (F₁ * F₂) := by
        ext i j
        simp [Matrix.smul_apply]
      rw [hsign]
      by_cases h00 :
          (F₁ * F₂) 0 0 = 0
      · simpa [h00] using hfixed'
      · exact mixedFrameSlope_smul_invariant (-1) (by norm_num) _ h00 |>.trans hfixed'
  · have hdiagNeg :
        (-F₁).transpose * M₁ * (-F₁) = Matrix.diagonal ![r ^ 2 * L, H] := by
      simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
        hdiagFixedFirst
    have hgradNeg : (-F₁).transpose.mulVec v₁ = -![Q, r * U] := by
      rw [Matrix.transpose_neg, Matrix.neg_mulVec, hgradFixedFirst]
    have hgradientSecondNeg :
        ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
      intro hzero
      have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
      apply hQ
      simpa [Q] using hzeroFirst
    have hsecondRawNeg := independentRawStep_second_eq θ.1 r L H Q U (-1)
      hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
      hgradientSecondNeg hr
    have hsecondRawNeg' :
        independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            (-![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) =
          (M₂, -v₂) := by
      simpa [M₂, v₂] using hsecondRawNeg
    rw [hfirst, hdiagNeg, hgradNeg, hsecondRawNeg']
    rcases hframeSecondNeg with hsecond | hsecond
    · rw [hsecond]
      have hsign :
          ((-F₁) * F₂) =
            (-1 : ℝ) • (F₁ * F₂) := by
        ext i j
        simp
      rw [hsign]
      by_cases h00 :
          (F₁ * F₂) 0 0 = 0
      · simpa [h00] using hfixed'
      · exact mixedFrameSlope_smul_invariant (-1) (by norm_num) _ h00 |>.trans hfixed'
    · rw [hsecond]
      have hsign : (-F₁ * -F₂) = F₁ * F₂ := by
        ext i j
        simp
      rw [hsign]
      exact hfixed'

/-- The raw relative-frame slope is twice continuously differentiable at the
    removable base and has radius derivative `-3`. -/
private lemma mixedRawFrameAngleSlopeJet
    (β B : ℝ) (hβ_small : β < 1 / 4) :
    ∀ θ, θ ∈ parameterSet β B →
      ContDiffAt ℝ 2
          (Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput) (θ, 0) ∧
        deriv (mixedIndependentRawFrameAngleSlopeAlongInput θ) 0 = -3 := by
  intro θ hθ
  -- Build the joint analytic quotient before restricting to a radius slice.
  have hfirstMetric := independentRadiusFirstMetricTriple_analyticAt θ
  have hfirstMetricE : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusFirstMetricTriple z).2.1) (θ, 0) :=
    analyticAt_fst.comp (analyticAt_snd.comp hfirstMetric)
  have hfirstMetricD : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusFirstMetricTriple z).2.2) (θ, 0) :=
    analyticAt_snd.comp (analyticAt_snd.comp hfirstMetric)
  have hfirstSpectral := independentRadiusFirstSpectral_analyticAt θ
  have hfirstSpectralLow : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusFirstSpectral z).1) (θ, 0) :=
    analyticAt_fst.comp hfirstSpectral
  have hsecondMetric := independentRadiusSecondMetricTriple_analyticAt θ
  have hsecondMetricE : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusSecondMetricTriple z).2.1) (θ, 0) :=
    analyticAt_fst.comp (analyticAt_snd.comp hsecondMetric)
  have hsecondMetricD : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusSecondMetricTriple z).2.2) (θ, 0) :=
    analyticAt_snd.comp (analyticAt_snd.comp hsecondMetric)
  have hsecondSpectral := independentRadiusSecondSpectral_analyticAt θ
  have hsecondSpectralLow : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusSecondSpectral z).1) (θ, 0) :=
    analyticAt_fst.comp hsecondSpectral
  have hradius : AnalyticAt ℝ
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦ z.2) (θ, 0) := analyticAt_snd
  have hfirstX : AnalyticAt ℝ
      (fun z ↦ (independentRadiusFirstMetricTriple z).2.2 -
        z.2 ^ 2 * (independentRadiusFirstSpectral z).1) (θ, 0) := by
    exact hfirstMetricD.sub ((hradius.pow 2).mul hfirstSpectralLow)
  have hsecondX : AnalyticAt ℝ
      (fun z ↦ (independentRadiusSecondMetricTriple z).2.2 -
        z.2 ^ 2 * (independentRadiusSecondSpectral z).1) (θ, 0) := by
    exact hsecondMetricD.sub ((hradius.pow 2).mul hsecondSpectralLow)
  have hnum : AnalyticAt ℝ (fun z ↦ -(
      (independentRadiusFirstMetricTriple z).2.1 *
          ((independentRadiusSecondMetricTriple z).2.2 -
            z.2 ^ 2 * (independentRadiusSecondSpectral z).1) +
        ((independentRadiusFirstMetricTriple z).2.2 -
          z.2 ^ 2 * (independentRadiusFirstSpectral z).1) *
          (independentRadiusSecondMetricTriple z).2.1)) (θ, 0) := by
    exact (hfirstMetricE.mul hsecondX).add (hfirstX.mul hsecondMetricE) |>.neg
  have hden : AnalyticAt ℝ (fun z ↦
      ((independentRadiusFirstMetricTriple z).2.2 -
          z.2 ^ 2 * (independentRadiusFirstSpectral z).1) *
        ((independentRadiusSecondMetricTriple z).2.2 -
          z.2 ^ 2 * (independentRadiusSecondSpectral z).1) -
      (independentRadiusFirstMetricTriple z).2.1 *
        (independentRadiusSecondMetricTriple z).2.1) (θ, 0) := by
    exact (hfirstX.mul hsecondX).sub (hfirstMetricE.mul hsecondMetricE)
  have hden0 :
      (((independentRadiusFirstMetricTriple (θ, 0)).2.2 -
          (0 : ℝ) ^ 2 * (independentRadiusFirstSpectral (θ, 0)).1) *
        ((independentRadiusSecondMetricTriple (θ, 0)).2.2 -
          (0 : ℝ) ^ 2 * (independentRadiusSecondSpectral (θ, 0)).1) -
      (independentRadiusFirstMetricTriple (θ, 0)).2.1 *
        (independentRadiusSecondMetricTriple (θ, 0)).2.1) ≠ 0 := by
    simp [independentRadiusFirstMetricTriple_zero,
      independentRadiusSecondMetricTriple_zero]
  have hcanonicalRegular : ContDiffAt ℝ 2
      (Function.uncurry canonicalFrameSlope) (θ, 0) := by
    rw [canonicalFrameSlope_uncurry_eq_entryQuotient]
    dsimp only [canonicalFrameSlopeFirstE, canonicalFrameSlopeFirstX,
      canonicalFrameSlopeSecondE, canonicalFrameSlopeSecondX]
    apply AnalyticAt.contDiffAt
    exact hnum.div hden hden0
  -- The canonical quotient has the required first radius coefficient.
  have hcanonicalDerivative : deriv (canonicalFrameSlope θ) 0 = -3 := by
    let E₁ : ℝ → ℝ := fun r ↦
      (independentRadiusFirstMetricTriple (θ, r)).2.1
    let X₁ : ℝ → ℝ := fun r ↦
      (independentRadiusFirstMetricTriple (θ, r)).2.2 -
        r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1
    let E₂ : ℝ → ℝ := fun r ↦
      (independentRadiusSecondMetricTriple (θ, r)).2.1
    let X₂ : ℝ → ℝ := fun r ↦
      (independentRadiusSecondMetricTriple (θ, r)).2.2 -
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1
    obtain ⟨_, hC₁, hD₁, _, _⟩ :=
      independentFirstResidualQuadraticGerms θ.1 θ.2.1 θ.2.2
    obtain ⟨hL₂, _, _, _⟩ := independentRadiusSecondFactorQuadraticGerms θ
    obtain ⟨_, hC₂, hD₂, _, _⟩ := independentRadiusSecondComponentQuadraticGerms θ
    obtain ⟨hL₁, _, _, _⟩ := independentRadiusFirstFactorQuadraticGerms θ
    have hR : HasQuadraticGerm (fun r : ℝ ↦ r) 0 1 0 := by
      apply (HasQuadraticGerm.model 0 1 0).congrFunction
      intro r
      simp [quadraticModel]
    have hE₁' : HasQuadraticGerm E₁ 0 1 (-4 * θ.1) := by
      have hraw := hR.mul hC₁
      have hcoeff : HasQuadraticGerm
          (fun r ↦ r *
            (independentFirstResiduals θ.1 r (2 + θ.2.1 * θ.1 * r)
              (1 + θ.2.2 * θ.1 * r)).2.1) 0 1 (-4 * θ.1) := by
        exact hraw.congrCoefficients (by ring) (by ring) (by ring)
      apply hcoeff.congrFunction
      intro r
      rfl
    have hR2 : HasQuadraticGerm (fun r : ℝ ↦ r ^ 2) 0 0 1 := by
      have hraw := hR.mul hR
      have hcoeff : HasQuadraticGerm (fun r : ℝ ↦ r * r) 0 0 1 := by
        exact hraw.congrCoefficients (by ring) (by ring) (by ring)
      apply hcoeff.congrFunction
      intro r
      simp [pow_two]
    have hX₁' : HasQuadraticGerm X₁ 1 (-2 * θ.1)
        (6 * θ.1 ^ 2 - 3) := by
      have hraw := hD₁.sub (hR2.mul hL₁)
      have hcoeff : HasQuadraticGerm
          (fun r ↦
            (independentFirstResiduals θ.1 r (2 + θ.2.1 * θ.1 * r)
              (1 + θ.2.2 * θ.1 * r)).2.2 -
              r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1)
            1 (-2 * θ.1) (6 * θ.1 ^ 2 - 3) := by
        exact hraw.congrCoefficients (by ring) (by ring) (by ring)
      apply hcoeff.congrFunction
      intro r
      rfl
    have hE₂' : HasQuadraticGerm E₂ 0 2
        (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3) := by
      have hraw := hR.mul hC₂
      have hcoeff : HasQuadraticGerm
          (fun r ↦ r *
            (independentSecondResiduals θ.1 r
              (independentRadiusFirstSpectral (θ, r)).1
              (independentRadiusFirstSpectral (θ, r)).2
              (independentRadiusFirstGradient (θ, r)).1
              (independentRadiusFirstGradient (θ, r)).2).2.1)
            0 2 (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3) := by
        exact hraw.congrCoefficients (by ring) (by ring) (by ring)
      apply hcoeff.congrFunction
      intro r
      dsimp only [E₂]
      rw [independentRadiusSecondMetricTriple_eq]
    have hX₂' : HasQuadraticGerm X₂ 1 (8 * θ.1)
        (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
          78 * θ.1 ^ 2 - 3) / 3 - 2) := by
      have hraw := hD₂.sub (hR2.mul hL₂)
      have hcoeff : HasQuadraticGerm
          (fun r ↦
            (independentSecondResiduals θ.1 r
              (independentRadiusFirstSpectral (θ, r)).1
              (independentRadiusFirstSpectral (θ, r)).2
              (independentRadiusFirstGradient (θ, r)).1
              (independentRadiusFirstGradient (θ, r)).2).2.2 -
              r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1)
            1 (8 * θ.1)
              (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
                78 * θ.1 ^ 2 - 3) / 3 - 2) := by
        exact hraw.congrCoefficients (by ring) (by ring) (by ring)
      apply hcoeff.congrFunction
      intro r
      dsimp only [X₂]
      rw [independentRadiusSecondMetricTriple_eq]
    have hE₁Regular : ContDiffAt ℝ 2 E₁ 0 := by
      simpa [E₁] using mixedRadiusSlice_contDiffAt_of_analyticAt θ hfirstMetricE
    have hX₁Regular : ContDiffAt ℝ 2 X₁ 0 := by
      simpa [X₁] using mixedRadiusSlice_contDiffAt_of_analyticAt θ hfirstX
    have hE₂Regular : ContDiffAt ℝ 2 E₂ 0 := by
      simpa [E₂] using mixedRadiusSlice_contDiffAt_of_analyticAt θ hsecondMetricE
    have hX₂Regular : ContDiffAt ℝ 2 X₂ 0 := by
      simpa [X₂] using mixedRadiusSlice_contDiffAt_of_analyticAt θ hsecondX
    have hdenEntries : X₁ 0 * X₂ 0 - E₁ 0 * E₂ 0 ≠ 0 := by
      simp [E₁, X₁, E₂, X₂, independentRadiusFirstMetricTriple_zero,
        independentRadiusSecondMetricTriple_zero]
    have hresult := rawFrameSlope_contDiffAt_and_deriv
      hE₁Regular hX₁Regular hE₂Regular hX₂Regular
      hE₁' hX₁' hE₂' hX₂' hdenEntries (by norm_num : (1 : ℝ) + 2 = 3)
    have hformula :
        (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r) /
          (X₁ r * X₂ r - E₁ r * E₂ r)) = canonicalFrameSlope θ := by
      funext r
      simp [E₁, X₁, E₂, X₂, canonicalFrameSlope,
        canonicalFrameSlopeFirstE, canonicalFrameSlopeFirstX,
      canonicalFrameSlopeSecondE, canonicalFrameSlopeSecondX,
        independentRadiusSecondMetricTriple_eq]
    rw [hformula] at hresult
    exact hresult.2
  -- The positive second low coordinate makes the raw orientation bridge valid
  -- throughout a neighborhood of the removable base.
  have hdomain := mixedRawProjectionDomain_eventually β B hβ_small hθ
  have hGloCont : ContinuousAt
      (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
        (independentRadiusSecondGradient z).1) (θ, 0) :=
    continuousAt_fst.comp (independentRadiusSecondGradient_analyticAt θ).continuousAt
  have hGlo : ∀ᶠ z : ((ℝ × ℝ × ℝ) × ℝ) in 𝓝 (θ, 0),
      0 < (independentRadiusSecondGradient z).1 := by
    apply hGloCont.eventually
    have hbase :
        (fun z : ((ℝ × ℝ × ℝ) × ℝ) ↦
          (independentRadiusSecondGradient z).1) (θ, 0) = 1 := by
      exact congrArg Prod.fst (independentRadiusSecondGradient_zero θ)
    rw [hbase]
    exact Ioi_mem_nhds (by norm_num)
  have hrawCanonical :
      Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput =ᶠ[𝓝 (θ, 0)]
        Function.uncurry canonicalFrameSlope := by
    filter_upwards [hdomain, hGlo] with z hz hGloz
    change mixedIndependentRawFrameAngleSlopeAlongInput z.1 z.2 =
      canonicalFrameSlope z.1 z.2
    by_cases hz0 : z.2 = 0
    · rw [hz0, mixedIndependentRawFrameAngleSlopeAlongInput_zero]
      simp [canonicalFrameSlope, canonicalFrameSlopeFirstE, canonicalFrameSlopeFirstX,
      canonicalFrameSlopeSecondE, canonicalFrameSlopeSecondX,
        independentRadiusFirstMetricTriple_zero,
        independentRadiusSecondMetricTriple_zero]
    · rcases hz with hz | hz
      · exact False.elim (hz0 hz)
      · exact mixedRawFrameAngleSlope_eq_canonical_of_projectionDomain
          z.1 z.2 hz hGloz
  have hregular := hcanonicalRegular.congr_of_eventuallyEq hrawCanonical
  have hpath : Tendsto (fun r : ℝ ↦ (θ, r)) (𝓝 0) (𝓝 (θ, 0)) := by
    exact continuousAt_const.prodMk continuousAt_id
  have hsliceEq :
      mixedIndependentRawFrameAngleSlopeAlongInput θ =ᶠ[𝓝 0] canonicalFrameSlope θ := by
    have hcomp := hrawCanonical.comp_tendsto hpath
    filter_upwards [hcomp] with r hr
    exact hr
  have hderiv : deriv (mixedIndependentRawFrameAngleSlopeAlongInput θ) 0 = -3 := by
    rw [hsliceEq.deriv_eq, hcanonicalDerivative]
  exact ⟨hregular, hderiv⟩

/-- On the punctured raw chart, the physical second-leg low coordinate equals the
    canonical second-gradient low factor. -/
private lemma mixedIndependentRawAmplitude_eq_secondGradientLow_of_signedFrame
    (θ : ℝ × ℝ × ℝ) (r : ℝ) (hr : r ≠ 0)
    (hθ : |θ.1| < (1 / 4 : ℝ))
    (hp : 0 < (input θ r).2.1) (hh : 0 < (input θ r).2.2)
    (hL : 0 < (independentRadiusFirstSpectral (θ, r)).1)
    (hH : 0 < (independentRadiusFirstSpectral (θ, r)).2)
    (hQ : (independentRadiusFirstGradient (θ, r)).1 ≠ 0)
    (hGlo : 0 < (independentRadiusSecondGradient (θ, r)).1) :
    mixedIndependentRawAmplitude θ.1 r (input θ r).2.1 (input θ r).2.2 =
      (independentRadiusSecondGradient (θ, r)).1 := by
  let p : ℝ := (input θ r).2.1
  let h : ℝ := (input θ r).2.2
  have hrSq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hinitial : (Matrix.diagonal ![h * p * r ^ 2, h] :
      Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (mul_pos hh hp) hrSq
    · exact hh
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  have htauFirst : 0 < (TwoPhaseControls.first θ.1).tau :=
    TwoPhaseControls.tau_pos θ.1 0
  have hgradientFirst : (![(1 : ℝ), p * r] : Fin 2 → ℝ) ≠ 0 := by
    intro hzero
    have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
    norm_num at hzeroFirst
  have hfirstRaw := independentRawStep_first_eq θ.1 r p h hinitial hcontrols.1
    htauFirst hgradientFirst hr
  let t₁ := independentFirstResiduals θ.1 r p h
  let M₁ := independentFirstMetric θ.1 r p h
  let v₁ := independentFirstGradient θ.1 r p
  let F₁ := EuclideanPlane.frame
    (RealSymmetric2.lowVector (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  have hspectralFirst : independentRadiusFirstSpectral (θ, r) =
      independentFirstSpectralFactors θ.1 r p h := by
    rfl
  have hgradientFactorsFirst : independentRadiusFirstGradient (θ, r) =
      independentFirstGradientFactors θ.1 r p h := by
    rfl
  have hdenomFirst : RealSymmetric2.lowDenom
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    intro hzero
    apply hQ
    rw [hgradientFactorsFirst]
    unfold independentFirstGradientFactors
    dsimp only
    rw [hzero]
    simp
  have hhighFirst : RealSymmetric2.high
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    have hpositive : 0 < RealSymmetric2.high
        (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 := by
      simpa [H, hspectralFirst, independentFirstSpectralFactors, t₁] using hH
    exact ne_of_gt hpositive
  have hlowFirst : RealSymmetric2.low
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 = r ^ 2 * L := by
    rw [low_eq_radiusSq_mul_detFactor r t₁.1 t₁.2.1 t₁.2.2 hhighFirst]
    simp [L, hspectralFirst, independentFirstSpectralFactors, t₁]
  have hdiagFixedFirst : F₁.transpose * M₁ * F₁ =
      Matrix.diagonal ![r ^ 2 * L, H] := by
    have hmetricFirst : M₁ = RealSymmetric2.matrix
        (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hdiag := RealSymmetric2.frame_diagonalizes_of_lowDenom_ne_zero
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 hdenomFirst
    rw [hmetricFirst, hdiag]
    simp [L, H, hspectralFirst, independentFirstSpectralFactors, t₁, hlowFirst]
  have hgradFixedFirst : F₁.transpose.mulVec v₁ = ![Q, r * U] := by
    have hcoords := lowFrame_transpose_mulVec
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2
      (independentFirstGradientResiduals θ.1 r p).1
      (r * (independentFirstGradientResiduals θ.1 r p).2)
    rw [show F₁.transpose.mulVec v₁ =
        (EuclideanPlane.frame (RealSymmetric2.lowVector
          (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)).transpose.mulVec
          ![(independentFirstGradientResiduals θ.1 r p).1,
            r * (independentFirstGradientResiduals θ.1 r p).2] by rfl]
    rw [hcoords]
    ext i
    fin_cases i <;>
      simp [Q, U, hgradientFactorsFirst, independentFirstGradientFactors, t₁] <;>
      ring
  have hframeFirst :
      OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) (WithLp.toLp 2 v₁) = F₁ ∨
        OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) (WithLp.toLp 2 v₁) = -F₁ := by
    rcases orientedEigenframe_eq_fixed_or_neg (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
      (WithLp.toLp 2 v₁) with hframe | hframe
    · left
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
    · right
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
  let t₂ := independentSecondResiduals θ.1 r L H Q U
  let M₂ := independentSecondMetric θ.1 r L H Q U
  let v₂ := independentSecondGradient θ.1 r L H Q U
  let S := (independentRadiusSecondSpectral (θ, r)).1
  let T := (independentRadiusSecondSpectral (θ, r)).2
  let Glo := (independentRadiusSecondGradient (θ, r)).1
  let Ghi := (independentRadiusSecondGradient (θ, r)).2
  have hdiagSecond : (Matrix.diagonal ![r ^ 2 * L, H] :
      Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (sq_pos_of_ne_zero hr) hL
    · exact hH
  have hgradientSecond : (![(1 : ℝ) • Q, (1 : ℝ) • (r * U)] : Fin 2 → ℝ) ≠ 0 := by
    intro hzero
    have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
    apply hQ
    simpa [Q] using hzeroFirst
  have hsecondRawPos := independentRawStep_second_eq θ.1 r L H Q U 1
    hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
    (by simpa using hgradientSecond) hr
  have hsecondRawCanonical :
      independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
          (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) =
        (M₂, v₂) := by
    simpa [M₂, v₂] using hsecondRawPos
  have hmetricSecond : M₂ = RealSymmetric2.matrix
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgradFixedSecond :
      (EuclideanPlane.frame (RealSymmetric2.lowVector
        (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec v₂ =
          ![Glo, r * Ghi] := by
    have hcoords := lowFrame_transpose_mulVec
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2
      (independentSecondGradientResiduals θ.1 r L H Q U).1
      (r * (independentSecondGradientResiduals θ.1 r L H Q U).2)
    rw [show (EuclideanPlane.frame (RealSymmetric2.lowVector
        (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec v₂ =
        (EuclideanPlane.frame (RealSymmetric2.lowVector
          (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec
          ![(independentSecondGradientResiduals θ.1 r L H Q U).1,
            r * (independentSecondGradientResiduals θ.1 r L H Q U).2] by rfl]
    rw [hcoords]
    ext i
    fin_cases i <;>
      simp [Glo, Ghi, independentRadiusSecondGradient, independentSecondGradientFactors, t₂] <;>
      ring
  unfold mixedIndependentRawAmplitude
  dsimp only
  rw [hfirstRaw]
  rcases hframeFirst with hframeFirst | hframeFirst
  · rw [hframeFirst, hdiagFixedFirst, hgradFixedFirst, hsecondRawCanonical]
    have hcoord := orientedEigenframe_lowCoordinate_eq_of_positive_coordinate
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 Glo (r * Ghi) v₂ hgradFixedSecond hGlo
    simpa [hmetricSecond, M₂, t₂, v₂, Glo, Ghi, RealSymmetric2.matrix] using hcoord
  · have hdiagNeg :
        (-F₁).transpose * M₁ * (-F₁) = Matrix.diagonal ![r ^ 2 * L, H] := by
      simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
        hdiagFixedFirst
    have hgradNeg : (-F₁).transpose.mulVec v₁ = -![Q, r * U] := by
      rw [Matrix.transpose_neg, Matrix.neg_mulVec, hgradFixedFirst]
    have hgradientSecondNeg :
        ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
      intro hzero
      have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
      apply hQ
      simpa [Q] using hzeroFirst
    have hsecondRawNeg := independentRawStep_second_eq θ.1 r L H Q U (-1)
      hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
      hgradientSecondNeg hr
    have hsecondRawNeg' :
        independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            (-![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) =
          (M₂, -v₂) := by
      simpa [M₂, v₂] using hsecondRawNeg
    rw [hframeFirst, hdiagNeg, hgradNeg, hsecondRawNeg']
    have hgradFixedSecondNeg :
        (EuclideanPlane.frame (RealSymmetric2.lowVector
          (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2)).transpose.mulVec (-v₂) =
            ![-Glo, r * (-Ghi)] := by
      rw [Matrix.mulVec_neg, hgradFixedSecond]
      ext i
      fin_cases i <;> simp
    have hcoord := orientedLowCoordinate_eq_of_fixedFrameCoordinates_neg
      (r ^ 2 * t₂.1) (r * t₂.2.1) t₂.2.2 Glo (r * Ghi) v₂
      hgradFixedSecond hGlo
    simpa [hmetricSecond, M₂, t₂, v₂, Glo, Ghi, RealSymmetric2.matrix] using hcoord

/-- The physical amplitude and frame-angle projections inherit their canonical
    independent-radius coefficient germs. -/
lemma mixedObservableTruncatedGerms (β B : ℝ) (_hβ : 0 < β) (hβ_small : β < 1 / 4)
    (_hB : 0 ≤ B) :
    IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) :=
  by
    -- Route correction: pointwise raw-domain facts alone do not identify the final
    -- oriented coordinates.  Separate the physical/raw equality, the raw/canonical
    -- bridge, and the canonical germ before assembling the two observables.
    let amplitudeNormalForm : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun θ r ↦
      mixedIndependentRawAmplitude θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)
    let angleNormalForm : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun θ r ↦
      mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)
    -- The physical evaluator agrees pointwise with the raw scalar projections.
    have hphysicalAmplitudeRaw : ∀ θ, θ ∈ parameterSet β B →
        Function.uncurry
            (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
          (Function.uncurry amplitudeNormalForm) := by
      intro θ hθ
      filter_upwards [] with z
      exact mixedObservable_amplitude_eq_independentRaw z.1.1 z.2
        (2 + z.1.2.1 * z.1.1 * z.2) (1 + z.1.2.2 * z.1.1 * z.2)
    -- The raw evaluator is transported to the canonical second-gradient coordinate
    -- by separating the removable radius branch from the punctured normal form.
    have hrawAmplitudeCanonical : ∀ θ, θ ∈ parameterSet β B →
        Function.uncurry amplitudeNormalForm =ᶠ[𝓝 (θ, 0)]
          (Function.uncurry
            (fun η r ↦ (independentRadiusSecondGradient (η, r)).1)) := by
      intro θ hθ
      -- The common certificate separates the removable radius branch from the
      -- punctured raw calculation, so the remaining gap is a single coordinate
      -- identity rather than repeated denominator bookkeeping.
      have hdomain := mixedRawProjectionDomain_eventually β B hβ_small hθ
      have hGloCont : ContinuousAt
          (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
            (independentRadiusSecondGradient z).1) (θ, 0) :=
        continuousAt_fst.comp (independentRadiusSecondGradient_analyticAt θ).continuousAt
      have hGlo : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
          0 < (independentRadiusSecondGradient z).1 := by
        apply hGloCont.eventually
        have hbase :
            (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
              (independentRadiusSecondGradient z).1) (θ, 0) = 1 := by
          exact congrArg Prod.fst (independentRadiusSecondGradient_zero θ)
        rw [hbase]
        exact Ioi_mem_nhds (by norm_num)
      filter_upwards [hdomain, hGlo] with z hz hGloz
      change amplitudeNormalForm z.1 z.2 =
        (independentRadiusSecondGradient z).1
      by_cases hz0 : z.2 = 0
      · rw [hz0]
        -- At zero radius both raw steps are stationary and both oriented frames
        -- reduce to the identity, so the final low coordinate is exactly one.
        dsimp [amplitudeNormalForm]
        norm_num
        rw [mixedIndependentRawAmplitude_zeroRadius]
        have hzpair : z = (z.1, 0) := by
          ext <;> simp [hz0]
        rw [hzpair]
        exact (congrArg Prod.fst (independentRadiusSecondGradient_zero z.1)).symm
      · rcases hz with hz | hz
        · exact False.elim (hz0 hz)
        · rcases hz with ⟨hz_ne, hz_small, hp, hh, hL, hH, hQ⟩
          exact mixedIndependentRawAmplitude_eq_secondGradientLow_of_signedFrame
            z.1 z.2 hz_ne hz_small hp hh hL hH hQ hGloz
    have hphysicalAmplitude : ∀ θ, θ ∈ parameterSet β B →
        Function.uncurry
            (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
          (Function.uncurry
            (fun η r ↦ (independentRadiusSecondGradient (η, r)).1)) := by
      intro θ hθ
      exact (hphysicalAmplitudeRaw θ hθ).trans (hrawAmplitudeCanonical θ hθ)
    -- The frame-angle projection is likewise reduced pointwise to the raw relative frame.
    have hphysicalAngleRaw : ∀ θ, θ ∈ parameterSet β B →
        Function.uncurry
            (fun η r ↦ (observableMap η.1 (input η r)).frameAngleIncrement) =ᶠ[𝓝 (θ, 0)]
          (Function.uncurry angleNormalForm) := by
      intro θ hθ
      filter_upwards [] with z
      exact mixedObservable_frameAngle_eq_independentRaw z.1.1 z.2
        (2 + z.1.2.1 * z.1.1 * z.2) (1 + z.1.2.2 * z.1.1 * z.2)
    -- The raw relative-frame coordinate is regular at the removable base; its
    -- value and first radius derivative give the required `[0, -3]` germ.
    have hangleGerm : IndependentRadiusTruncatedGerm angleNormalForm
        (parameterSet β B) 2 (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
      have hslopeJet := mixedRawFrameAngleSlopeJet β B hβ_small
      -- Compose the scalar slope with the arctangent chart without reopening the
      -- nested raw evaluator in the coefficient calculation.
      have hregular : ∀ θ, θ ∈ parameterSet β B →
          ContDiffAt ℝ 2 (Function.uncurry angleNormalForm) (θ, 0) := by
        intro θ hθ
        have hcomp := Real.contDiff_arctan.contDiffAt.comp (θ, 0) (hslopeJet θ hθ).1
        have hfun :
            (Real.arctan ∘ Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput) =
              Function.uncurry angleNormalForm := by
          funext z
          exact (mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope z.1 z.2).symm
        rw [hfun] at hcomp
        exact hcomp
      have hzero : ∀ θ, θ ∈ parameterSet β B → angleNormalForm θ 0 = 0 := by
        intro θ hθ
        dsimp only [angleNormalForm]
        norm_num
        exact mixedRawFrameAngle_zero θ.1
      have hlinear : ∀ θ, θ ∈ parameterSet β B →
          iteratedDeriv 1 (angleNormalForm θ) 0 = -3 := by
        intro θ hθ
        have htwo_ne_zero : (2 : WithTop ENat) ≠ 0 := by
          norm_num
        have hsliceMap : ContDiffAt ℝ 2 (fun r : ℝ ↦ (θ, r)) 0 := by
          fun_prop
        have hslopeRegular : ContDiffAt ℝ 2
            (mixedIndependentRawFrameAngleSlopeAlongInput θ) 0 := by
          have hcomp := (hslopeJet θ hθ).1.comp 0 hsliceMap
          have hfun :
              Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput ∘ Prod.mk θ =
                mixedIndependentRawFrameAngleSlopeAlongInput θ := by
            funext r
            rfl
          rw [hfun] at hcomp
          exact hcomp
        have hslopeDeriv : HasDerivAt (mixedIndependentRawFrameAngleSlopeAlongInput θ)
            (deriv (mixedIndependentRawFrameAngleSlopeAlongInput θ) 0) 0 :=
          (hslopeRegular.differentiableAt htwo_ne_zero).hasDerivAt
        have hatan :=
          (Real.hasDerivAt_arctan (mixedIndependentRawFrameAngleSlopeAlongInput θ 0)).comp
            0 hslopeDeriv
        have hangleFun : angleNormalForm θ =
            Real.arctan ∘ mixedIndependentRawFrameAngleSlopeAlongInput θ := by
          funext r
          exact mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope θ r
        rw [hangleFun]
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]
        rw [hatan.deriv, mixedIndependentRawFrameAngleSlopeAlongInput_zero,
          (hslopeJet θ hθ).2]
        norm_num
      exact independentRadiusTruncatedGerm_of_twoDerivativeData
        hregular hzero hlinear
    have hcanonicalAmplitude := independentRadiusSecondGradientLow_truncatedGerm_generic
      (K := parameterSet β B)
    exact pairedObservableGerms_of_uncurry_eventuallyEq
      hphysicalAmplitude hphysicalAngleRaw hcanonicalAmplitude hangleGerm

/-- Uniformly
    on `parameterSet β B` with `0 < β < 1/4` and `0 ≤ B`, the amplitude ratio has its specified
    quadratic term with an order-three remainder in the independent radius. -/
theorem amplitudeExpansion (β B : ℝ) (hβ : 0 < β) (hβ_small : β < 1 / 4)
    (hB : 0 ≤ B) :
    ∃ C > 0, Asymptotics.IsUniformRemainderOn
      (fun θ r ↦
        let observable := observableMap θ.1 (input θ r)
        observable.amplitudeRatio - 1 -
          ((θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18) * r ^ 2)
      (parameterSet β B) C 3 := by
  -- Consume the transported coefficient germ, then normalize its finite sum.
  have hthree : 0 < (3 : ℕ) := by norm_num
  have hK : IsCompact (parameterSet β B) := parameterSet_isCompact β B
  have hGerms := mixedObservableTruncatedGerms β B hβ hβ_small hB
  obtain ⟨C, hC, hraw⟩ :=
    uniformRemainderOn_of_independentRadiusTruncatedGerm hthree hK hGerms.1
  refine ⟨C, hC, ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := Asymptotics.IsUniformRemainderOn.exists_bound hraw
  refine Asymptotics.IsUniformRemainderOn.of_bound hδ ?_
  intro θ hθ r hr
  have hbound' := hbound θ hθ r hr
  dsimp only at hbound' ⊢
  rw [mixedAmplitudeCoefficientPolynomial] at hbound'
  calc
    ‖(observableMap θ.1 (input θ r)).amplitudeRatio - 1 -
        ((θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18) * r ^ 2‖ =
        ‖(observableMap θ.1 (input θ r)).amplitudeRatio -
          (1 + ((θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18) * r ^ 2)‖ := by
      congr 1
      ring
    _ ≤ C * |r| ^ (3 : ℝ) := by
      convert hbound' using 1

/-- Uniformly
    on `parameterSet β B` with `0 < β < 1/4` and `0 ≤ B`, the real signed frame-angle increment
    is `-3 * r` up to an order-two remainder. -/
theorem frameAngleExpansion (β B : ℝ) (hβ : 0 < β) (hβ_small : β < 1 / 4)
    (hB : 0 ≤ B) :
    ∃ C > 0, Asymptotics.IsUniformRemainderOn
      (fun θ r ↦
        let observable := observableMap θ.1 (input θ r)
        observable.frameAngleIncrement - (-3 * r))
      (parameterSet β B) C 2 := by
  -- The transported angle germ supplies the compact uniform radius bound.
  have htwo : 0 < (2 : ℕ) := by norm_num
  have hK : IsCompact (parameterSet β B) := parameterSet_isCompact β B
  have hGerms := mixedObservableTruncatedGerms β B hβ hβ_small hB
  obtain ⟨C, hC, hraw⟩ :=
    uniformRemainderOn_of_independentRadiusTruncatedGerm htwo hK hGerms.2
  refine ⟨C, hC, ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := Asymptotics.IsUniformRemainderOn.exists_bound hraw
  refine Asymptotics.IsUniformRemainderOn.of_bound hδ ?_
  intro θ hθ r hr
  have hbound' := hbound θ hθ r hr
  dsimp only at hbound' ⊢
  rw [mixedFrameAngleCoefficientPolynomial] at hbound'
  convert hbound' using 1

/-- If the raw frame-angle slope is jointly `C²` at every `(θ, 0)` with `θ ∈ K`
and its radius derivative there is `-3`, the raw frame angle has an order-two
independent-radius germ on `K` with coefficients `[0, -3]`. -/
theorem mixedRawFrameAngleTruncatedGerm_of_slope
    {K : Set (ℝ × ℝ × ℝ)}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 2
        (Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput) (θ, 0))
    (hlinear : ∀ θ, θ ∈ K →
      deriv (mixedIndependentRawFrameAngleSlopeAlongInput θ) 0 = -3) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) K 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hzero : ∀ θ, θ ∈ K →
      mixedIndependentRawFrameAngleSlopeAlongInput θ 0 = 0 := by
    intro θ hθ
    exact mixedIndependentRawFrameAngleSlopeAlongInput_zero θ
  have hslope := independentRadiusTruncatedGerm_of_arctan_zero_slope
    (f := mixedIndependentRawFrameAngleSlopeAlongInput)
    (K := K) (a := fun _θ ↦ (-3 : ℝ)) hregular hzero hlinear
  have hfun :
      (fun θ r ↦ mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) =
        (fun θ r ↦ Real.arctan (mixedIndependentRawFrameAngleSlopeAlongInput θ r)) := by
    funext θ r
    exact mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope θ r
  rw [hfun]
  simpa using hslope

/-- A radial factorization of the raw relative-frame tangent near each `(θ, 0)`
for `θ ∈ K`. After removing one radius factor, the remaining coefficient is jointly
`C²` at `(θ, 0)` and takes the value `-3` there. -/
structure RawFrameAngleSlopeFactorCertificate
    (K : Set (ℝ × ℝ × ℝ)) where
  factor : (ℝ × ℝ × ℝ) → ℝ → ℝ
  factor_regular : ∀ θ, θ ∈ K →
    ContDiffAt ℝ 2 (Function.uncurry factor) (θ, 0)
  factor_zero : ∀ θ, θ ∈ K → factor θ 0 = -3
  factorization : ∀ θ, θ ∈ K →
    Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput =ᶠ[𝓝 (θ, 0)]
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.2 * factor z.1 z.2)

/-- Reconstruct the local angle-slope model from its certified radial factor. -/
@[expose] def RawFrameAngleSlopeFactorCertificate.slopeModel
    {K : Set (ℝ × ℝ × ℝ)} (certificate : RawFrameAngleSlopeFactorCertificate K)
    (z : (ℝ × ℝ × ℝ) × ℝ) : ℝ :=
  z.2 * certificate.factor z.1 z.2

/-- The certified radial factorization gives joint `C²` regularity of the raw
angle slope at `(θ, 0)` for each `θ ∈ K`. -/
theorem RawFrameAngleSlopeFactorCertificate.slope_regular
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : RawFrameAngleSlopeFactorCertificate K)
    (θ : ℝ × ℝ × ℝ) (hθ : θ ∈ K) :
    ContDiffAt ℝ 2
      (Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput) (θ, 0) := by
  have hradius : ContDiffAt ℝ 2
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.2) (θ, 0) := by
    fun_prop
  have hproduct : ContDiffAt ℝ 2
      certificate.slopeModel (θ, 0) := by
    have hraw := hradius.mul (certificate.factor_regular θ hθ)
    exact hraw
  exact hproduct.congr_of_eventuallyEq (certificate.factorization θ hθ)

/-- At each parameter `θ ∈ K`, the radius derivative of the raw angle slope at
zero equals the certified factor value `-3`. -/
theorem RawFrameAngleSlopeFactorCertificate.slope_derivative
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : RawFrameAngleSlopeFactorCertificate K)
    (θ : ℝ × ℝ × ℝ) (hθ : θ ∈ K) :
    deriv (mixedIndependentRawFrameAngleSlopeAlongInput θ) 0 = -3 := by
  have htwo_ne_zero : (2 : WithTop ENat) ≠ 0 := by
    norm_num
  have hsliceMap : ContDiffAt ℝ 2
      (fun r : ℝ ↦ (θ, r)) 0 := by
    fun_prop
  have hfactorSlice : ContDiffAt ℝ 2 (certificate.factor θ) 0 := by
    have hcomp := (certificate.factor_regular θ hθ).comp 0 hsliceMap
    have hfun : (Function.uncurry certificate.factor ∘ Prod.mk θ) = certificate.factor θ := by
      funext r
      rfl
    rw [hfun] at hcomp
    exact hcomp
  have hfactorDerivative : HasDerivAt (certificate.factor θ)
      (deriv (certificate.factor θ) 0) 0 :=
    (hfactorSlice.differentiableAt htwo_ne_zero).hasDerivAt
  have hproductDerivative : HasDerivAt
      (fun r : ℝ ↦ r * certificate.factor θ r)
      (certificate.factor θ 0) 0 := by
    have hraw := (hasDerivAt_id 0).mul hfactorDerivative
    have hfun : id * certificate.factor θ =
        (fun r : ℝ ↦ r * certificate.factor θ r) := by
      funext r
      rfl
    rw [hfun] at hraw
    simpa using hraw
  have hpath : Tendsto (fun r : ℝ ↦ (θ, r)) (𝓝 (0 : ℝ)) (𝓝 (θ, 0)) := by
    simpa [id, nhds_prod_eq] using tendsto_const_nhds.prodMk tendsto_id
  have hscalar : mixedIndependentRawFrameAngleSlopeAlongInput θ =ᶠ[𝓝 (0 : ℝ)]
      (fun r : ℝ ↦ r * certificate.factor θ r) := by
    have hcomposed := (certificate.factorization θ hθ).comp_tendsto hpath
    simpa only [Function.comp_def, Function.uncurry] using hcomposed
  rw [hscalar.deriv_eq, hproductDerivative.deriv, certificate.factor_zero θ hθ]

/-- The radial factorization gives the order-two independent-radius germ of the
canonical mixed raw frame angle, with constant and linear coefficients `0` and
`-3` at every parameter in `K`. -/
theorem RawFrameAngleSlopeFactorCertificate.truncatedGerm
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : RawFrameAngleSlopeFactorCertificate K) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) K 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  apply mixedRawFrameAngleTruncatedGerm_of_slope
  · intro θ hθ
    exact certificate.slope_regular θ hθ
  · intro θ hθ
    exact certificate.slope_derivative θ hθ

end DFP.TwoLeg.Mixed
