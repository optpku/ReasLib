/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawObservable
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ProjectionDomain
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ResidualBound
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.SignedFrameCertificate
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
import all ReasLib.Optimization.DFP.TwoPhaseControls
import all ReasLib.Optimization.DFP.AbstractSecantStep
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.LinearAlgebra.Matrix.OrientedEigenframe
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterFrame
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterControlScale
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.WeightedCenterBracketGerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic drift of the two-leg center displacement

The normalized center bracket combines the first eigenframe with the two
radius-normalized displacements. A signed-frame certificate identifies this
bracket with the raw low-coordinate displacement after scaling. The canonical
bracket germ then gives the quadratic drift of the physical displacement.

On a common neighborhood of radius zero in the bounded parameter set, the
remainder is at most a constant times `G * |b| * |r| ^ 3`, where `G` is the
positive displacement scale and `b` is the mixed control.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- The first oriented raw frame is orthogonal throughout the punctured normalized
    projection domain. -/
private lemma mixedRawFirstFrame_mul_transpose_of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ) (hdomain : mixedRawProjectionDomain θ r) :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![(input θ r).2.2 * (input θ r).2.1 * r ^ 2,
        (input θ r).2.2]
    let g₀ : Fin 2 → ℝ := ![(1 : ℝ), (input θ r).2.1 * r]
    let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first θ.1)
    let firstFrame := OrientedEigenframe.frame
      (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
      (WithLp.toLp 2 firstStep.2.1)
    firstFrame * firstFrame.transpose = 1 := by
  -- Identify the punctured physical step with its normalized first-step data.
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  let p : ℝ := (input θ r).2.1
  let h : ℝ := (input θ r).2.2
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * r]
  have hinitial : H₀.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (mul_pos hh hp) (sq_pos_of_ne_zero hr)
    · exact hh
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  have hgradient : g₀ ≠ 0 := by
    intro hzero
    have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
    norm_num [g₀] at hzeroFirst
  have hfirstRaw := independentRawStep_first_eq θ.1 r p h hinitial hcontrols.1
    (TwoPhaseControls.tau_pos θ.1 0) hgradient hr
  let t₁ := independentFirstResiduals θ.1 r p h
  let M₁ := independentFirstMetric θ.1 r p h
  let v₁ := independentFirstGradient θ.1 r p
  let F₁ := EuclideanPlane.frame
    (RealSymmetric2.lowVector (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)
  have hgradientFactors : independentRadiusFirstGradient (θ, r) =
      independentFirstGradientFactors θ.1 r p h := by
    rfl
  have hdenom : RealSymmetric2.lowDenom
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    intro hzero
    apply hQ
    rw [hgradientFactors]
    unfold independentFirstGradientFactors
    dsimp only
    rw [hzero]
    simp
  have hspecial : F₁ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    exact RealSymmetric2.frame_mem_specialOrthogonalGroup_of_lowDenom_ne_zero
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 hdenom
  have hfixedOrth : F₁ * F₁.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hspecial).1
  have hmetric : (rawObservableStep H₀ g₀ (TwoPhaseControls.first θ.1)).1 = M₁ := by
    calc
      (rawObservableStep H₀ g₀ (TwoPhaseControls.first θ.1)).1 =
          (independentRawStep H₀ g₀ (TwoPhaseControls.first θ.1)).1 :=
        mixedRawObservableStep_metric_eq H₀ g₀ (TwoPhaseControls.first θ.1)
      _ = M₁ := congrArg Prod.fst hfirstRaw
  have hupdatedGradient :
      (rawObservableStep H₀ g₀ (TwoPhaseControls.first θ.1)).2.1 = v₁ := by
    calc
      (rawObservableStep H₀ g₀ (TwoPhaseControls.first θ.1)).2.1 =
          (independentRawStep H₀ g₀ (TwoPhaseControls.first θ.1)).2 :=
        mixedRawObservableStep_gradient_eq H₀ g₀ (TwoPhaseControls.first θ.1)
      _ = v₁ := congrArg Prod.snd hfirstRaw
  -- Orientation changes the fixed unit frame by at most one global sign.
  have hframe :
      OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
          (WithLp.toLp 2 v₁) = F₁ ∨
        OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
          (WithLp.toLp 2 v₁) = -F₁ := by
    rcases orientedEigenframe_eq_fixed_or_neg (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
      (WithLp.toLp 2 v₁) with hframe | hframe
    · left
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
    · right
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
  dsimp only
  change
    let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first θ.1)
    let firstFrame := OrientedEigenframe.frame
      (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
      (WithLp.toLp 2 firstStep.2.1)
    firstFrame * firstFrame.transpose = 1
  dsimp only
  rw [hmetric, hupdatedGradient]
  rcases hframe with hframe | hframe
  · rwa [hframe]
  · rw [hframe]
    simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
      hfixedOrth

/-- The normalized mixed center bracket built from the canonical first frame and the
    two radius-normalized displacements. -/
@[expose]
def mixedCenterBracket (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  let b := θ.1
  let p := (input θ r).2.1
  let m := independentRadiusFirstMetricTriple (θ, r)
  let F := EuclideanPlane.frame (RealSymmetric2.lowVector m.1 m.2.1 m.2.2)
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  let β₂ := r * L * Q * (r * L * Q - 2 * b * H * U) +
    H * U * (H * U - 2 * b * r * L * Q)
  let u₀ : Fin 2 → ℝ :=
    (-(2 / 3 : ℝ) * (p + 1) / (1 + 2 * b * r + r ^ 2)) •
      (![r, 1] : Fin 2 → ℝ)
  let u₁ : Fin 2 → ℝ :=
    (-(1 / 3 : ℝ) * (L * Q ^ 2 + H * U ^ 2) / β₂) •
      (![r * L * Q, H * U] : Fin 2 → ℝ)
  (-(u₀ 1) + 2 * (F 0 0 * u₁ 1 + F 0 1 * u₁ 0))

/-- The normalized mixed center bracket vanishes at the removable zero-radius base. -/
lemma mixedCenterBracket_zero (θ : ℝ × ℝ × ℝ) :
    mixedCenterBracket θ 0 = 0 := by
  simp [mixedCenterBracket, independentRadiusFirstMetricTriple_zero,
    independentRadiusFirstSpectral_zero, independentRadiusFirstGradient_zero,
    input, EuclideanPlane.frame, RealSymmetric2.lowVector, RealSymmetric2.lowRaw,
    RealSymmetric2.low, RealSymmetric2.lowDenom, RealSymmetric2.lowRaw,
    RealSymmetric2.gap]
  ring

/-- The explicit second-leg denominator is positive on the punctured projection
    domain, by the abstract secant-step preconditioned energy. -/
private lemma mixedSecondDisplacement_denominator_pos
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hdomain : mixedRawProjectionDomain θ r) :
    0 < r * (independentRadiusFirstSpectral (θ, r)).1 *
          (independentRadiusFirstGradient (θ, r)).1 *
          (r * (independentRadiusFirstSpectral (θ, r)).1 *
              (independentRadiusFirstGradient (θ, r)).1 -
            2 * θ.1 * (independentRadiusFirstSpectral (θ, r)).2 *
              (independentRadiusFirstGradient (θ, r)).2) +
        (independentRadiusFirstSpectral (θ, r)).2 *
          (independentRadiusFirstGradient (θ, r)).2 *
          ((independentRadiusFirstSpectral (θ, r)).2 *
              (independentRadiusFirstGradient (θ, r)).2 -
            2 * θ.1 * r * (independentRadiusFirstSpectral (θ, r)).1 *
              (independentRadiusFirstGradient (θ, r)).1) := by
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  have hdiag : (Matrix.diagonal ![r ^ 2 * L, H] :
      Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (sq_pos_of_ne_zero hr) hL
    · exact hH
  have hg : (![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hz
    exact hQ (by simpa [Q] using hz0)
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  let z := DFP.AbstractSecantStep.ofMatrices
    (Matrix.diagonal ![r ^ 2 * L, H]) (![Q, r * U] : Fin 2 → ℝ)
    (TwoPhaseControls.second θ.1).matrix (TwoPhaseControls.second θ.1).tau
    hdiag hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1) hg
  have henergy := z.preconditionedEnergy_pos
  have hidentity :
      z.preconditionedGradient ⬝ᵥ
          (z.secantMatrix *ᵥ z.preconditionedGradient) =
        r ^ 2 * (r * L * Q * (r * L * Q - 2 * θ.1 * H * U) +
          H * U * (H * U - 2 * θ.1 * r * L * Q)) := by
    rw [z.preconditionedGradient_def]
    simp [z, DFP.AbstractSecantStep.ofMatrices, TwoPhaseControls.second_matrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hβ : 0 < r * L * Q * (r * L * Q - 2 * θ.1 * H * U) +
      H * U * (H * U - 2 * θ.1 * r * L * Q) := by
    rw [hidentity] at henergy
    exact pos_of_mul_pos_right henergy (sq_nonneg r)
  dsimp [L, H, Q, U] at hβ ⊢
  exact hβ

/-- The physical first raw step has the canonical diagonal representation, up to
    the global orientation sign selected by the updated gradient. -/
private lemma mixedRawFirstCanonicalFrameData
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r) :
    let L := (independentRadiusFirstSpectral (θ, r)).1
    let H := (independentRadiusFirstSpectral (θ, r)).2
    let Q := (independentRadiusFirstGradient (θ, r)).1
    let U := (independentRadiusFirstGradient (θ, r)).2
    let F := EuclideanPlane.frame
      (RealSymmetric2.lowVector
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2)
    (CenterRaw.firstFrame θ.1 (input θ r) = F ∧
        F.transpose * (CenterRaw.firstStep θ.1 (input θ r)).1 * F =
          Matrix.diagonal ![r ^ 2 * L, H] ∧
        F.transpose.mulVec (CenterRaw.firstStep θ.1 (input θ r)).2.1 =
          ![Q, r * U]) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F ∧
        (-F).transpose * (CenterRaw.firstStep θ.1 (input θ r)).1 * (-F) =
          Matrix.diagonal ![r ^ 2 * L, H] ∧
        (-F).transpose.mulVec (CenterRaw.firstStep θ.1 (input θ r)).2.1 =
          -![Q, r * U]) := by
  -- Normalize the physical first step once, then diagonalize its independent form.
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  let p : ℝ := (input θ r).2.1
  let h : ℝ := (input θ r).2.2
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * r]
  let t₁ := independentFirstResiduals θ.1 r p h
  let M₁ := independentFirstMetric θ.1 r p h
  let v₁ := independentFirstGradient θ.1 r p
  let F₁ := EuclideanPlane.frame
    (RealSymmetric2.lowVector (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)
  have hinitial : H₀.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (mul_pos hh hp) (sq_pos_of_ne_zero hr)
    · exact hh
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  have hgradient : g₀ ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hz
    norm_num [g₀] at hz0
  have hfirstRaw := independentRawStep_first_eq θ.1 r p h hinitial hcontrols.1
    (TwoPhaseControls.tau_pos θ.1 0) hgradient hr
  have hmetric : (CenterRaw.firstStep θ.1 (input θ r)).1 = M₁ := by
    calc
      (CenterRaw.firstStep θ.1 (input θ r)).1 =
          (independentRawStep H₀ g₀ (TwoPhaseControls.first θ.1)).1 := by
        rfl
      _ = M₁ := by simpa [M₁] using congrArg Prod.fst hfirstRaw
  have hupdatedGradient :
      (CenterRaw.firstStep θ.1 (input θ r)).2.1 = v₁ := by
    calc
      (CenterRaw.firstStep θ.1 (input θ r)).2.1 =
          (independentRawStep H₀ g₀ (TwoPhaseControls.first θ.1)).2 := by
        rfl
      _ = v₁ := by simpa [v₁] using congrArg Prod.snd hfirstRaw
  have hspectral : independentRadiusFirstSpectral (θ, r) =
      independentFirstSpectralFactors θ.1 r p h := by rfl
  have hgradientFactors : independentRadiusFirstGradient (θ, r) =
      independentFirstGradientFactors θ.1 r p h := by rfl
  have hdenom : RealSymmetric2.lowDenom
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    intro hz
    apply hQ
    rw [hgradientFactors]
    unfold independentFirstGradientFactors
    dsimp only
    rw [hz]
    simp
  have hhigh : RealSymmetric2.high
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 ≠ 0 := by
    have hpos : 0 < RealSymmetric2.high
        (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 := by
      simpa [hH, hspectral, independentFirstSpectralFactors, t₁] using hH
    exact ne_of_gt hpos
  have hlow : RealSymmetric2.low
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 =
      r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1 := by
    rw [low_eq_radiusSq_mul_detFactor r t₁.1 t₁.2.1 t₁.2.2 hhigh]
    simp [hspectral, independentFirstSpectralFactors, t₁]
  have hdiag : F₁.transpose * M₁ * F₁ =
      Matrix.diagonal ![r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1,
        (independentRadiusFirstSpectral (θ, r)).2] := by
    have hmetric' : M₁ = RealSymmetric2.matrix
        (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hmetric', RealSymmetric2.frame_diagonalizes_of_lowDenom_ne_zero
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2 hdenom]
    simp [hspectral, independentFirstSpectralFactors, t₁, hlow]
  have hcoords : F₁.transpose.mulVec v₁ =
      ![(independentRadiusFirstGradient (θ, r)).1,
        r * (independentRadiusFirstGradient (θ, r)).2] := by
    have hraw := lowFrame_transpose_mulVec
      (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2
      (independentFirstGradientResiduals θ.1 r p).1
      (r * (independentFirstGradientResiduals θ.1 r p).2)
    rw [show F₁.transpose.mulVec v₁ =
        (EuclideanPlane.frame (RealSymmetric2.lowVector
          (r ^ 2 * t₁.1) (r * t₁.2.1) t₁.2.2)).transpose.mulVec
          ![(independentFirstGradientResiduals θ.1 r p).1,
            r * (independentFirstGradientResiduals θ.1 r p).2] by rfl]
    rw [hraw]
    ext i
    fin_cases i <;>
      simp [hgradientFactors, independentFirstGradientFactors, t₁] <;> ring
  have hframe :
      OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) (WithLp.toLp 2 v₁) = F₁ ∨
      OrientedEigenframe.frame (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) (WithLp.toLp 2 v₁) = -F₁ := by
    rcases orientedEigenframe_eq_fixed_or_neg (M₁ 0 0) (M₁ 0 1) (M₁ 1 1)
      (WithLp.toLp 2 v₁) with hframe | hframe
    · left
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
    · right
      simpa [F₁, M₁, independentFirstMetric, t₁] using hframe
  dsimp only
  have hframe' := hframe
  rw [← hmetric, ← hupdatedGradient] at hframe'
  have hframe'' :
      CenterRaw.firstFrame θ.1 (input θ r) = F₁ ∨
        CenterRaw.firstFrame θ.1 (input θ r) = -F₁ := by
    simpa [CenterRaw.firstFrame, CenterRaw.firstStep] using hframe'
  have hdiag' : F₁.transpose *
      (CenterRaw.firstStep θ.1 (input θ r)).1 * F₁ =
      Matrix.diagonal ![r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1,
        (independentRadiusFirstSpectral (θ, r)).2] := by
    simpa [hmetric] using hdiag
  have hcoords' : F₁.transpose.mulVec
      (CenterRaw.firstStep θ.1 (input θ r)).2.1 =
      ![(independentRadiusFirstGradient (θ, r)).1,
        r * (independentRadiusFirstGradient (θ, r)).2] := by
    simpa [hupdatedGradient] using hcoords
  have hF₁ : F₁ = EuclideanPlane.frame
      (RealSymmetric2.lowVector
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2) := by
    rfl
  rcases hframe'' with hframe | hframe
  · left
    refine ⟨?_, ?_, ?_⟩
    · rw [← hF₁]
      exact hframe
    · rw [← hF₁]
      exact hdiag'
    · rw [← hF₁]
      exact hcoords'
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [← hF₁]
      exact hframe
    · rw [← hF₁]
      simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hdiag'
    · have hcoordsCanonical := hcoords'
      rw [hF₁] at hcoordsCanonical
      rw [Matrix.transpose_neg, Matrix.neg_mulVec, hcoordsCanonical]

/-- The physical second displacement follows the same canonical formula, with the
    first-frame orientation determining whether both signs are negated. -/
private lemma mixedRawSecondDisplacement_eq_signedCanonical
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r) :
    let L := (independentRadiusFirstSpectral (θ, r)).1
    let H := (independentRadiusFirstSpectral (θ, r)).2
    let Q := (independentRadiusFirstGradient (θ, r)).1
    let U := (independentRadiusFirstGradient (θ, r)).2
    let F := EuclideanPlane.frame
      (RealSymmetric2.lowVector
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2)
    (CenterRaw.firstFrame θ.1 (input θ r) = F ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • CenterRaw.secondNormalizedDisplacement θ.1 r L H Q U) ∨
      (CenterRaw.firstFrame θ.1 (input θ r) = -F ∧
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
          r • (-CenterRaw.secondNormalizedDisplacement θ.1 r L H Q U)) := by
  -- Consume the first-frame bridge and apply the raw second-step displacement API.
  have hfirst := mixedRawFirstCanonicalFrameData θ r hdomain
  dsimp only at hfirst ⊢
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  rcases hfirst with ⟨hframe, hdiag, hgrad⟩ | ⟨hframe, hdiag, hgrad⟩
  · have hβpos := mixedSecondDisplacement_denominator_pos
      (θ := θ) (r := r) ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
    have hβne :
        r * (independentRadiusFirstSpectral (θ, r)).1 *
              (independentRadiusFirstGradient (θ, r)).1 *
              (r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1 -
                2 * θ.1 * (independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2) +
            (independentRadiusFirstSpectral (θ, r)).2 *
              (independentRadiusFirstGradient (θ, r)).2 *
              ((independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2 -
                2 * θ.1 * r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1) ≠ 0 := ne_of_gt hβpos
    have hden : (1 : ℝ) ^ 2 * r ^ 2 *
        (r * (independentRadiusFirstSpectral (θ, r)).1 *
              (independentRadiusFirstGradient (θ, r)).1 *
              (r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1 -
                2 * θ.1 * (independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2) +
            (independentRadiusFirstSpectral (θ, r)).2 *
              (independentRadiusFirstGradient (θ, r)).2 *
              ((independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2 -
                2 * θ.1 * r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)) hβne
    have hmetricSecond : CenterRaw.secondMetric θ.1 (input θ r) =
        Matrix.diagonal ![r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1,
          (independentRadiusFirstSpectral (θ, r)).2] := by
      simpa [CenterRaw.secondMetric, hframe] using hdiag
    have hgradientSecond : CenterRaw.secondGradient θ.1 (input θ r) =
        (1 : ℝ) • ![(independentRadiusFirstGradient (θ, r)).1,
          r * (independentRadiusFirstGradient (θ, r)).2] := by
      simpa [CenterRaw.secondGradient, hframe] using hgrad
    have hdisp := CenterRaw.secondStep_displacement_eq_radius_smul
      θ.1 r (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2 1 (input θ r)
      hmetricSecond hgradientSecond hden
    exact Or.inl ⟨hframe, by simpa only [one_smul] using hdisp⟩
  · have hβpos := mixedSecondDisplacement_denominator_pos
      (θ := θ) (r := r) ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
    have hβne :
        r * (independentRadiusFirstSpectral (θ, r)).1 *
              (independentRadiusFirstGradient (θ, r)).1 *
              (r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1 -
                2 * θ.1 * (independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2) +
            (independentRadiusFirstSpectral (θ, r)).2 *
              (independentRadiusFirstGradient (θ, r)).2 *
              ((independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2 -
                2 * θ.1 * r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1) ≠ 0 := ne_of_gt hβpos
    have hden : (-1 : ℝ) ^ 2 * r ^ 2 *
        (r * (independentRadiusFirstSpectral (θ, r)).1 *
              (independentRadiusFirstGradient (θ, r)).1 *
              (r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1 -
                2 * θ.1 * (independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2) +
            (independentRadiusFirstSpectral (θ, r)).2 *
              (independentRadiusFirstGradient (θ, r)).2 *
              ((independentRadiusFirstSpectral (θ, r)).2 *
                  (independentRadiusFirstGradient (θ, r)).2 -
                2 * θ.1 * r * (independentRadiusFirstSpectral (θ, r)).1 *
                  (independentRadiusFirstGradient (θ, r)).1)) ≠ 0 := by
      simpa using mul_ne_zero (pow_ne_zero 2 hr) hβne
    have hmetricSecond : CenterRaw.secondMetric θ.1 (input θ r) =
        Matrix.diagonal ![r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1,
          (independentRadiusFirstSpectral (θ, r)).2] := by
      simpa [CenterRaw.secondMetric, hframe] using hdiag
    have hgradientSecond : CenterRaw.secondGradient θ.1 (input θ r) =
        (-1 : ℝ) • ![(independentRadiusFirstGradient (θ, r)).1,
          r * (independentRadiusFirstGradient (θ, r)).2] := by
      simpa [CenterRaw.secondGradient, hframe, neg_smul] using hgrad
    have hdisp := CenterRaw.secondStep_displacement_eq_radius_smul
      θ.1 r (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2 (-1) (input θ r)
      hmetricSecond hgradientSecond hden
    exact Or.inr ⟨hframe, by
      calc
        (CenterRaw.secondStep θ.1 (input θ r)).2.2 =
            (-1 : ℝ) • (r •
              CenterRaw.secondNormalizedDisplacement θ.1 r
                (independentRadiusFirstSpectral (θ, r)).1
                (independentRadiusFirstSpectral (θ, r)).2
                (independentRadiusFirstGradient (θ, r)).1
                (independentRadiusFirstGradient (θ, r)).2) := hdisp
        _ = r • (-CenterRaw.secondNormalizedDisplacement θ.1 r
                (independentRadiusFirstSpectral (θ, r)).1
                (independentRadiusFirstSpectral (θ, r)).2
                (independentRadiusFirstGradient (θ, r)).1
                (independentRadiusFirstGradient (θ, r)).2) := by
          rw [smul_smul]
          simp⟩

/-- A zero-radius or punctured projection point admits a raw-frame bracket
    certificate whose bracket is the canonical mixed center bracket. -/
private lemma mixedRawBracketCertificate_of_projectionTube
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hbranch : r = 0 ∨ mixedRawProjectionDomain θ r) :
    ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
      certificate.bracket 0 = mixedCenterBracket θ r := by
  -- The removable branch uses the stationary raw-step identities directly.
  rcases hbranch with rfl | hdomain
  · let u₀ : Fin 2 → ℝ := CenterRaw.firstNormalizedDisplacement θ.1 0 2
    let u₁ : Fin 2 → ℝ := CenterRaw.secondNormalizedDisplacement θ.1 0 2 1 1 1
    have hinput : input θ 0 = (0, 2, 1) := by simp [input]
    have hframe : CenterRaw.firstFrame θ.1 (input θ 0) = 1 := by
      simpa [CenterRaw.firstFrame, CenterRaw.firstStep,
        CenterRaw.initialMetric, CenterRaw.initialGradient, hinput] using
        (rawObservableStep_zeroRadius_frame (TwoPhaseControls.first θ.1))
    have horth : CenterRaw.firstFrame θ.1 (input θ 0) *
        (CenterRaw.firstFrame θ.1 (input θ 0)).transpose = 1 := by
      rw [hframe]
      simp
    have hfirst : (CenterRaw.firstStep θ.1 (input θ 0)).2.2 = (0 : ℝ) • u₀ := by
      simp [u₀, CenterRaw.firstStep, CenterRaw.initialMetric,
        CenterRaw.initialGradient, hinput, rawObservableStep_zeroRadius_base]
    have hsecond : (CenterRaw.secondStep θ.1 (input θ 0)).2.2 = (0 : ℝ) • u₁ := by
      have hstep₁ := rawObservableStep_zeroRadius_scaled (1 * 2) 1 2
        (TwoPhaseControls.first θ.1)
      have hframe₁ := rawObservableStep_zeroRadius_scaled_frame (1 * 2) 2
        (TwoPhaseControls.first θ.1)
      rw [hinput]
      simp only [CenterRaw.secondStep, CenterRaw.secondMetric,
        CenterRaw.secondGradient, CenterRaw.firstFrame, CenterRaw.firstStep,
        CenterRaw.initialMetric, CenterRaw.initialGradient]
      rw [hframe₁, hstep₁]
      simp [u₁, rawObservableStep_zeroRadius_base]
    let certificate : CenterRaw.BracketCertificate θ.1 0 (input θ 0) :=
      { firstNormalized := u₀
        secondNormalized := u₁
        frame_orthogonal := horth
        first_displacement := hfirst
        second_displacement := hsecond }
    refine ⟨certificate, ?_⟩
    have hbracket : certificate.bracket 0 = 0 := by
        simp [certificate, CenterRaw.BracketCertificate.bracket, hframe, u₀, u₁,
        weightedCenterBracket, CenterRaw.firstNormalizedDisplacement,
        CenterRaw.secondNormalizedDisplacement]
        norm_num [div_eq_mul_inv]
    rw [hbracket]
    exact (mixedCenterBracket_zero θ).symm
  · -- On the punctured branch, the frame sign and second displacement sign are paired.
    rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
    have hdomain' : mixedRawProjectionDomain θ r :=
      ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
    let p : ℝ := (input θ r).2.1
    let h : ℝ := (input θ r).2.2
    let u₀ : Fin 2 → ℝ := CenterRaw.firstNormalizedDisplacement θ.1 r p
    let u₁ : Fin 2 → ℝ := CenterRaw.secondNormalizedDisplacement θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2
    have hden : h ^ 2 * p ^ 2 * r ^ 2 *
        (1 + 2 * θ.1 * r + r ^ 2) ≠ 0 := by
      have hdenom : 0 < 1 + 2 * θ.1 * r + r ^ 2 :=
        mixedFirstDisplacement_denominator_pos hdomain'
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hh))
          (pow_ne_zero 2 (ne_of_gt hp))) (pow_ne_zero 2 hr))
        (ne_of_gt hdenom)
    have horth : CenterRaw.firstFrame θ.1 (input θ r) *
        (CenterRaw.firstFrame θ.1 (input θ r)).transpose = 1 :=
      mixedRawFirstFrame_mul_transpose_of_projectionDomain θ r hdomain'
    have hfirst : (CenterRaw.firstStep θ.1 (input θ r)).2.2 = r • u₀ := by
      simpa [u₀, p, h, input, CenterRaw.firstStep, CenterRaw.initialMetric,
        CenterRaw.initialGradient] using
        CenterRaw.firstStep_displacement_eq_radius_smul θ.1 r p h hden
    rcases mixedRawSecondDisplacement_eq_signedCanonical θ r hdomain' with
      hplus | hminus
    · let certificate : CenterRaw.BracketCertificate θ.1 r (input θ r) :=
        { firstNormalized := u₀
          secondNormalized := u₁
          frame_orthogonal := horth
          first_displacement := hfirst
          second_displacement := by simpa [u₁] using hplus.2 }
      refine ⟨certificate, ?_⟩
      have hbracket : certificate.bracket 0 = mixedCenterBracket θ r := by
        simp only [certificate, CenterRaw.BracketCertificate.bracket]
        rw [hplus.1]
        simp [u₀, u₁,
          p, mixedCenterBracket, CenterRaw.firstNormalizedDisplacement,
          CenterRaw.secondNormalizedDisplacement, weightedCenterBracket,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      exact hbracket
    · let certificate : CenterRaw.BracketCertificate θ.1 r (input θ r) :=
        { firstNormalized := u₀
          secondNormalized := -u₁
          frame_orthogonal := horth
          first_displacement := hfirst
          second_displacement := by simpa [u₁] using hminus.2 }
      refine ⟨certificate, ?_⟩
      have hbracket : certificate.bracket 0 = mixedCenterBracket θ r := by
        rw [CenterRaw.BracketCertificate.bracket, hminus.1]
        have hcanonical : weightedCenterBracket
            (EuclideanPlane.frame
              (RealSymmetric2.lowVector
                (independentRadiusFirstMetricTriple (θ, r)).1
                (independentRadiusFirstMetricTriple (θ, r)).2.1
                (independentRadiusFirstMetricTriple (θ, r)).2.2)) u₀ u₁ 0 =
            mixedCenterBracket θ r := by
          simp [u₀, u₁, p, mixedCenterBracket,
            CenterRaw.firstNormalizedDisplacement,
            CenterRaw.secondNormalizedDisplacement, weightedCenterBracket,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        rw [CenterRaw.weightedCenterBracket_neg_frame_neg_displacement]
        exact hcanonical
      exact hbracket

/-- The explicit mixed bracket is definitionally the canonical weighted bracket. -/
private lemma mixedCenterBracket_eq_canonicalCenterBracket
    (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    mixedCenterBracket θ r = canonicalCenterBracket θ r := by
  unfold mixedCenterBracket canonicalCenterBracket canonicalFirstFrame
    canonicalFirstNormalizedDisplacement canonicalSecondNormalizedDisplacement
    centerSecondDisplacementLow centerSecondDisplacementHigh
    centerSecondDisplacementGradientLow centerSecondDisplacementGradientHigh
  rw [WeightedCenterBracket.coord_zero_apply]
  simp [CenterRaw.firstNormalizedDisplacement,
    CenterRaw.secondNormalizedDisplacement,
    input]

/-- The zero-filled mixed cubic quotient of the physical center residual is uniformly
    bounded on a common parameter-radius tube. -/
private lemma mixedCenterResidual_zeroFilledQuotient_uniformBound
    (β B : ℝ) (_hβ : 0 < β) (hβ_small : β < 1 / 4) (hB : 0 ≤ B) :
    let Q : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun θ r ↦
      if θ.1 * r ^ (3 : ℕ) = 0 then 0 else
        ((observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2) / (θ.1 * r ^ (3 : ℕ))
    ∃ δ > 0, ∃ C > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖Q θ r‖ ≤ C := by
  dsimp only
  let K : Set (ℝ × ℝ × ℝ) := parameterSet β B
  have hK : IsCompact K := by
    exact parameterSet_isCompact β B
  have hWregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry mixedCenterBracket) (θ, 0) := by
    intro θ hθ
    have hm := independentRadiusFirstMetricTriple_analyticAt θ
    have hframe (i j : Fin 2) : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (EuclideanPlane.frame
            (RealSymmetric2.lowVector
              (independentRadiusFirstMetricTriple z).1
              (independentRadiusFirstMetricTriple z).2.1
              (independentRadiusFirstMetricTriple z).2.2)) i j) (θ, 0) := by
      have houter := RealSymmetric2.analyticOnNhd_frame i j
        ((0, 0, 1) : ℝ × ℝ × ℝ) RealSymmetric2.diag_mem_lowChart
      rw [← independentRadiusFirstMetricTriple_zero θ] at houter
      have hcomp := houter.comp hm
      apply hcomp.congr
      filter_upwards [] with z
      rfl
    have hF00 := hframe 0 0
    have hF01 := hframe 0 1
    have hb : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.1) (θ, 0) :=
      analyticAt_fst.comp analyticAt_fst
    have hr : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.2) (θ, 0) := analyticAt_snd
    have hp : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (input z.1 z.2).2.1) (θ, 0) := by
      change AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          2 + z.1.2.1 * z.1.1 * z.2) (θ, 0)
      have hp' : AnalyticAt ℝ
          (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.2.1) (θ, 0) :=
        analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
      have hb' : AnalyticAt ℝ
          (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.1) (θ, 0) :=
        analyticAt_fst.comp analyticAt_fst
      have hpoly : AnalyticAt ℝ
          (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
            2 + z.1.2.1 * z.1.1 * z.2) (θ, 0) := by
        have hconst : AnalyticAt ℝ
            (fun _ : (ℝ × ℝ × ℝ) × ℝ ↦ (2 : ℝ)) (θ, 0) := analyticAt_const
        have h := hconst.add ((hp'.mul hb').mul analyticAt_snd)
        apply h.congr
        filter_upwards [] with z
        rfl
      exact hpoly
    have hL : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstSpectral z).1) (θ, 0) :=
      analyticAt_fst.comp (independentRadiusFirstSpectral_analyticAt θ)
    have hH : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstSpectral z).2) (θ, 0) :=
      analyticAt_snd.comp (independentRadiusFirstSpectral_analyticAt θ)
    have hQ : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstGradient z).1) (θ, 0) :=
      analyticAt_fst.comp (independentRadiusFirstGradient_analyticAt θ)
    have hU : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstGradient z).2) (θ, 0) :=
      analyticAt_snd.comp (independentRadiusFirstGradient_analyticAt θ)
    let den : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun z ↦
      1 + 2 * z.1.1 * z.2 + z.2 ^ 2
    let beta' : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun z ↦
      z.2 * (independentRadiusFirstSpectral z).1 *
          (independentRadiusFirstGradient z).1 *
          (z.2 * (independentRadiusFirstSpectral z).1 *
              (independentRadiusFirstGradient z).1 -
            2 * z.1.1 * (independentRadiusFirstSpectral z).2 *
              (independentRadiusFirstGradient z).2) +
        (independentRadiusFirstSpectral z).2 *
          (independentRadiusFirstGradient z).2 *
          ((independentRadiusFirstSpectral z).2 *
              (independentRadiusFirstGradient z).2 -
            2 * z.1.1 * z.2 * (independentRadiusFirstSpectral z).1 *
              (independentRadiusFirstGradient z).1)
    have hden : AnalyticAt ℝ den (θ, 0) := by
      dsimp [den]
      fun_prop
    have hbeta : AnalyticAt ℝ beta' (θ, 0) := by
      dsimp [beta']
      fun_prop
    have hden0 : den (θ, 0) ≠ 0 := by
      simp [den]
    have hbeta0 : beta' (θ, 0) ≠ 0 := by
      simp [beta', independentRadiusFirstSpectral_zero θ,
        independentRadiusFirstGradient_zero θ]
    let alpha : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun z ↦
      (-(1 / 3 : ℝ)) *
        ((independentRadiusFirstSpectral z).1 *
            (independentRadiusFirstGradient z).1 ^ 2 +
          (independentRadiusFirstSpectral z).2 *
            (independentRadiusFirstGradient z).2 ^ 2) / beta' z
    have halpha : AnalyticAt ℝ alpha (θ, 0) := by
      dsimp [alpha]
      have hnum := (hL.mul (hQ.pow 2)).add (hH.mul (hU.pow 2))
      exact (analyticAt_const.mul hnum).div hbeta hbeta0
    let u0 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun z ↦
      (-(2 / 3 : ℝ) * ((input z.1 z.2).2.1 + 1)) / den z
    have hu0 : AnalyticAt ℝ u0 (θ, 0) := by
      dsimp [u0]
      have hplus : AnalyticAt ℝ
          (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (input z.1 z.2).2.1 + 1) (θ, 0) :=
        hp.add analyticAt_const
      have hscale : AnalyticAt ℝ
          (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
            (-(2 / 3 : ℝ)) * ((input z.1 z.2).2.1 + 1)) (θ, 0) := by
        have hconst : AnalyticAt ℝ
            (fun _ : (ℝ × ℝ × ℝ) × ℝ ↦ (-(2 / 3 : ℝ))) (θ, 0) :=
          analyticAt_const
        have h := hconst.mul hplus
        exact h
      exact hscale.div hden hden0
    let u10 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun z ↦
      alpha z * (z.2 * (independentRadiusFirstSpectral z).1 *
        (independentRadiusFirstGradient z).1)
    let u11 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun z ↦
      alpha z * ((independentRadiusFirstSpectral z).2 *
        (independentRadiusFirstGradient z).2)
    have hu10 : AnalyticAt ℝ u10 (θ, 0) := by
      dsimp [u10]
      exact halpha.mul (((hr.mul hL).mul hQ))
    have hu11 : AnalyticAt ℝ u11 (θ, 0) := by
      dsimp [u11]
      exact halpha.mul (hH.mul hU)
    have hsum := (hF00.mul hu11).add (hF01.mul hu10)
    have hscaled : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          2 * ((EuclideanPlane.frame
            (RealSymmetric2.lowVector
              (independentRadiusFirstMetricTriple z).1
              (independentRadiusFirstMetricTriple z).2.1
              (independentRadiusFirstMetricTriple z).2.2)) 0 0 * u11 z +
            (EuclideanPlane.frame
              (RealSymmetric2.lowVector
                (independentRadiusFirstMetricTriple z).1
                (independentRadiusFirstMetricTriple z).2.1
                (independentRadiusFirstMetricTriple z).2.2)) 0 1 * u10 z)) (θ, 0) := by
      exact analyticAt_const.mul hsum
    have hbracket := hu0.neg.add hscaled
    have hbracket' : AnalyticAt ℝ
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ mixedCenterBracket z.1 z.2) (θ, 0) := by
      apply hbracket.congr
      filter_upwards [] with z
      simp [u0, u10, u11, mixedCenterBracket, input]
      ring
    exact hbracket'.contDiffAt (n := 3)
  have hquadratic : ∀ θ, θ ∈ K →
      HasQuadraticGerm (mixedCenterBracket θ) 0
        (centerBracketCoefficient θ)
        (canonicalCenterBracketQuadraticCoeff θ
          (centerSecondDisplacementScaleLinearCoeff θ)
          (centerSecondDisplacementScaleQuadraticCoeff θ)) := by
    intro θ hθ
    have h := canonicalCenterBracket_quadraticGerm_of_centerScale θ
    have heq : mixedCenterBracket θ = canonicalCenterBracket θ := by
      funext r
      exact mixedCenterBracket_eq_canonicalCenterBracket θ r
    rw [heq]
    exact h
  have hW : IndependentRadiusTruncatedGerm mixedCenterBracket K 2
      (fun n θ ↦ (![0, centerBracketCoefficient θ] : Fin 2 → ℝ) n) := by
    exact WeightedCenterBracket.truncatedGerm_of_coordZero_quadraticGerm
      hWregular hquadratic
  obtain ⟨δ₀, hδ₀, htube⟩ :=
    mixedRawProjectionDomain_uniformTube β B hβ_small hB
  have hcertificate : ∀ θ, θ ∈ K → ∀ r : ℝ, |r| < δ₀ →
      ∃ certificate : CenterRaw.BracketCertificate θ.1 r (input θ r),
        certificate.bracket 0 = mixedCenterBracket θ r := by
    intro θ hθ r hr
    exact mixedRawBracketCertificate_of_projectionTube θ r (htube θ hθ r hr)
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    centerResidual_zeroFilledQuotient_uniformBound_of_bracketGerm
      hK hW δ₀ hδ₀ hcertificate
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro θ hθ r hr
  simpa [centerBracketZeroFilledQuotient, physicalCenterResidual] using
    hbound θ hθ r hr

/-- The unscaled physical center residual has the prescribed mixed-variable cubic
    bound. -/
lemma unscaledCenterResidual_uniformBound (β B : ℝ) (hβ : 0 < β)
    (hβ_small : β < 1 / 4) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        (-(2 * θ.1 ^ 2 * (6 * θ.2.2 - θ.2.1 + 96) / 9) * r ^ 2)‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) :=
  by
    -- Divide the center residual by its mixed cubic weight on the generic branch;
    -- the two zero branches are handled before invoking the factorization adapter.
    let Q : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun θ r ↦
      if θ.1 * r ^ (3 : ℕ) = 0 then 0 else
        ((observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2) / (θ.1 * r ^ (3 : ℕ))
    have hQ : ∃ δ > 0, ∃ C > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖Q θ r‖ ≤ C := by
      simpa only [Q] using
        mixedCenterResidual_zeroFilledQuotient_uniformBound β B hβ hβ_small hB
    -- Specialize the common projection domain at zero control scale.  Its radius
    -- tube is intersected with the quotient tube before the branch assembly.
    let θzero : ℝ × ℝ × ℝ := (0, 0, 0)
    have hθzero : θzero ∈ parameterSet β B := by
      unfold θzero parameterSet
      constructor
      · exact ⟨by linarith, by linarith⟩
      · simpa [Metric.mem_closedBall] using hB
    have hprojection := mixedRawProjectionDomain_eventually β B hβ_small hθzero
    have hpath : Tendsto (fun r : ℝ ↦ (θzero, r)) (𝓝 0) (𝓝 (θzero, 0)) := by
      have hpathRaw : Tendsto (fun r : ℝ ↦ (θzero, id r)) (𝓝 0)
          (𝓝 θzero ×ˢ 𝓝 0) := tendsto_const_nhds.prodMk tendsto_id
      have hfun : (fun r : ℝ ↦ (θzero, id r)) = (fun r : ℝ ↦ (θzero, r)) := by
        funext r
        rfl
      rw [hfun] at hpathRaw
      simpa only [nhds_prod_eq] using hpathRaw
    have hprojectionRadius : ∀ᶠ r : ℝ in 𝓝 0,
        r = 0 ∨ mixedRawProjectionDomain θzero r :=
      hpath.eventually hprojection
    obtain ⟨δframe, hδframe, hframeRule⟩ :=
      Metric.eventually_nhds_iff.mp hprojectionRadius
    obtain ⟨δQ, hδQ, C, hC, hQ⟩ := hQ
    let δ := min δQ δframe
    have hδ : 0 < δ := lt_min hδQ hδframe
    have hQsmall : ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C := by
      intro θ hθ r hr
      exact hQ θ hθ r (lt_of_lt_of_le hr (min_le_left δQ δframe))
    have hfactor : ∀ θ r, |r| < δ →
        (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
            centerDriftCoefficient θ * r ^ 2 =
          (θ.1 * r ^ (3 : ℕ)) • Q θ r := by
      have hscale : ∀ θ r, |r| < δ → θ.1 = 0 →
          (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
            centerDriftCoefficient θ * r ^ 2 = 0 := by
        -- The zero control matrices are identities, so the two gradient increments
        -- telescope after transport through the locally orthogonal first frame.
        intro θ r hr hθ
        have hcoefficient : centerDriftCoefficient θ = 0 := by
          simp [centerDriftCoefficient, hθ]
        rw [hcoefficient]
        simp only [zero_mul, sub_zero]
        have hinput : input θ r = input θzero r := by
          simp [input, θzero, hθ]
        rw [hθ, hinput]
        have hrframe : |r| < δframe :=
          lt_of_lt_of_le hr (min_le_right δQ δframe)
        have hbranch := hframeRule (by simpa [Real.dist_eq] using hrframe)
        rcases hbranch with hrzero | hdomain
        · subst r
          have hprojection := observableMap_projections_zeroRadius 0
          simpa [θzero, input] using congrArg
            (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ t.2.2 0) hprojection
        · let H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
            Matrix.diagonal ![(input θzero r).2.2 * (input θzero r).2.1 * r ^ 2,
              (input θzero r).2.2]
          let g₀ : Fin 2 → ℝ := ![(1 : ℝ), (input θzero r).2.1 * r]
          let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first 0)
          let firstFrame := OrientedEigenframe.frame
            (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
            (WithLp.toLp 2 firstStep.2.1)
          let H₁ := firstFrame.transpose * firstStep.1 * firstFrame
          let g₁ := firstFrame.transpose *ᵥ firstStep.2.1
          let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second 0)
          have horth : firstFrame * firstFrame.transpose = 1 := by
            simpa only [H₀, g₀, firstStep, firstFrame] using
              mixedRawFirstFrame_mul_transpose_of_projectionDomain θzero r hdomain
          have hfirstControl :
              TwoPhaseControls.first 0 = ⟨1, (2 / 3 : ℝ)⟩ := by
            unfold TwoPhaseControls.first
            congr 1
            ext i j
            fin_cases i <;> fin_cases j <;> simp [RealSymmetric2.matrix]
          have hsecondControl :
              TwoPhaseControls.second 0 = ⟨1, (1 / 3 : ℝ)⟩ := by
            unfold TwoPhaseControls.second
            congr 1
            ext i j
            fin_cases i <;> fin_cases j <;> simp [RealSymmetric2.matrix]
          have hfirst : firstStep.2.1 = g₀ + firstStep.2.2 := by
            simpa [firstStep, hfirstControl] using
              rawObservableStep_gradient_eq_add_displacement_of_identity H₀ g₀ (2 / 3)
          have hsecond : secondStep.2.1 = g₁ + secondStep.2.2 := by
            simpa [secondStep, hsecondControl] using
              rawObservableStep_gradient_eq_add_displacement_of_identity H₁ g₁ (1 / 3)
          have hcenter := centerDisplacement_zero_of_identityGradientIncrements
            firstFrame g₀ firstStep.2.1 secondStep.2.1 firstStep.2.2
            secondStep.2.2 horth hfirst hsecond
          have hcenterLow := congrArg
            (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcenter
          simpa [observableMap, input, θzero, H₀, g₀, firstStep, firstFrame,
            H₁, g₁, secondStep] using hcenterLow
      have hradius : ∀ θ,
          (observableMap θ.1 (input θ 0)).fullCenterDisplacement 0 -
            centerDriftCoefficient θ * (0 : ℝ) ^ 2 = 0 :=
        centerResidual_zeroRadius
      have hpunctured : ∀ θ r, |r| < δ → θ.1 ≠ 0 → r ≠ 0 →
          (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
            centerDriftCoefficient θ * r ^ 2 =
          (θ.1 * r ^ (3 : ℕ)) • Q θ r := by
        intro θ r hr hθ hr0
        have hzero : θ.1 * r ^ (3 : ℕ) ≠ 0 :=
          mul_ne_zero hθ (pow_ne_zero 3 hr0)
        simp only [Q, hzero, ite_false, smul_eq_mul]
        rw [mul_div_cancel₀ _ hzero]
      intro θ r hr
      by_cases hθ : θ.1 = 0
      · rw [hscale θ r hr hθ, hθ]
        simp
      · by_cases hr0 : r = 0
        · subst r
          rw [hradius θ]
          simp
        · exact hpunctured θ r hr hθ hr0
    obtain ⟨C', hC', hbound⟩ := localScalarCubicBound δ hfactor ⟨C, hC, hQsmall⟩
    refine ⟨C', hC', δ, hδ, ?_⟩
    intro θ hθ r hr
    simpa only [centerDriftCoefficient] using hbound θ hθ r hr

/-- A positive real scale factors out of a reassociated scalar residual norm. -/
private lemma norm_scale_sub_reassociated_of_pos
    (G x a q : ℝ) (hG : 0 < G) :
    ‖G * x - a * G * q‖ = G * ‖x - a * q‖ := by
  -- First reassociate the residual algebraically, then evaluate the norm of the
  -- positive scalar factor.
  have hfactor : G * x - a * G * q = G * (x - a * q) := by
    ring
  rw [hfactor, norm_mul, Real.norm_eq_abs, abs_of_pos hG]

/-- Uniformly
    on `parameterSet β B` with `0 < β < 1/4` and `0 ≤ B`, the incoming-low-frame center
    displacement scaled by `G > 0` has its specified quadratic drift with a joint
    `G * |b| * |r| ^ 3` bound. -/
theorem centerDisplacementExpansion (G β B : ℝ) (hG : 0 < G) (hβ : 0 < β)
    (hβ_small : β < 1 / 4) (hB : 0 ≤ B) :
    ∃ C > 0, Asymptotics.IsBigOWith C
      (principal (parameterSet β B) ×ˢ 𝓝 0)
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        let θ := z.1
        let r := z.2
        let observable := observableMap θ.1 (input θ r)
        G * observable.fullCenterDisplacement 0 -
          (-(2 * θ.1 ^ 2 * (6 * θ.2.2 - θ.2.1 + 96) / 9) * G * r ^ 2))
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ G * |z.1.1| * |z.2| ^ 3) := by
  -- Scale the unscaled residual estimate by the positive constant `G`.
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    unscaledCenterResidual_uniformBound β B hβ hβ_small hB
  refine ⟨C, hC, ?_⟩
  apply Asymptotics.IsBigOWith.of_bound
  refine Metric.eventually_prod_nhds_iff.mpr
    ⟨fun θ ↦ θ ∈ parameterSet β B,
      Filter.eventually_principal.mpr (fun θ hθ ↦ hθ), δ, hδ, ?_⟩
  intro θ hθ r hr
  dsimp only
  have hr' : |r| < δ := by
    simpa only [Real.dist_0_eq_abs] using hr
  have hres := hbound θ hθ r hr'
  let a := -(2 * θ.1 ^ 2 * (6 * θ.2.2 - θ.2.1 + 96) / 9)
  calc
    ‖G * (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        (a * G * r ^ 2)‖ =
        G * ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          a * r ^ 2‖ := by
      exact norm_scale_sub_reassociated_of_pos G
        ((observableMap θ.1 (input θ r)).fullCenterDisplacement 0) a (r ^ 2) hG
    _ ≤ G * (C * |θ.1| * |r| ^ (3 : ℝ)) := by
      have hscaled := mul_le_mul_of_nonneg_left hres hG.le
      dsimp [a]
      exact hscaled
    _ ≤ C * ‖G * |θ.1| * |r| ^ (3 : ℝ)‖ := by
      have hnonneg : 0 ≤ G * |θ.1| * |r| ^ (3 : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact le_of_eq (by ring)
  all_goals
    have hp : |r| ^ (3 : ℝ) = |r| ^ (3 : ℕ) :=
      Real.rpow_natCast |r| 3
    rw [hp]

end DFP.TwoLeg.Mixed
