/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/CenterFrameQuadraticGerm.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.FrameAngleJet.LowFrameQuadraticGerm
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondQuadraticGerm
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusTransport
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusTransport

/-!
# Independent-radius quadratic germs of the two low eigenframes

The normalized metric expansions give entrywise quadratic germs for the
canonical planar low eigenframes of the two DFP legs. Both frames start
at the identity. Their lower-left entries have linear coefficients
`-1` and `-2`, respectively, and the diagonal quadratic coefficients are
`-1 / 2` and `-2`. The off-diagonal quadratic coefficients record the
dependence on the signed control and the transverse parameters.
-/

public section

noncomputable section

open scoped Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- For every parameter triple, the four entries of the canonical low eigenframe
of the first independent-radius metric path have the indicated quadratic germs. -/
theorem independentRadiusFirstFrameQuadraticGerms (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusFirstMetricTriple (θ, r)).1
            (independentRadiusFirstMetricTriple (θ, r)).2.1
            (independentRadiusFirstMetricTriple (θ, r)).2.2) 0 0)
        1 0 (-1 / 2) ∧
      HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusFirstMetricTriple (θ, r)).1
            (independentRadiusFirstMetricTriple (θ, r)).2.1
            (independentRadiusFirstMetricTriple (θ, r)).2.2) 0 1)
        0 1 (-2 * θ.1) ∧
      HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusFirstMetricTriple (θ, r)).1
            (independentRadiusFirstMetricTriple (θ, r)).2.1
            (independentRadiusFirstMetricTriple (θ, r)).2.2) 1 0)
        0 (-1) (2 * θ.1) ∧
      HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusFirstMetricTriple (θ, r)).1
            (independentRadiusFirstMetricTriple (θ, r)).2.1
            (independentRadiusFirstMetricTriple (θ, r)).2.2) 1 1)
        1 0 (-1 / 2) := by
  obtain ⟨hA, hC, hD, _, _⟩ :=
    independentFirstResidualQuadraticGerms θ.1 θ.2.1 θ.2.2
  have hRadius : HasQuadraticGerm (fun r : ℝ ↦ r) 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp [quadraticModel]
  have hRadiusSquareRaw := hRadius.mul hRadius
  have hRadiusSquarePath : ∀ r : ℝ, r * r = r ^ 2 := by
    intro r
    ring
  have hRadiusSquare := hRadiusSquareRaw.congrFunction
    (fun r ↦ (hRadiusSquarePath r).symm)
  have hRadiusSquare' : HasQuadraticGerm (fun r : ℝ ↦ r ^ 2) 0 0 1 := by
    have hzero : (0 * 0 : ℝ) = 0 := by ring
    have hlinear : (0 * 1 + 1 * 0 : ℝ) = 0 := by ring
    have hquadratic : (0 * 0 + 1 * 1 + 0 * 0 : ℝ) = 1 := by ring
    exact hRadiusSquare.congrCoefficients hzero hlinear hquadratic
  have hmetricARaw := hRadiusSquare'.mul hA
  have hmetricAPath : ∀ r : ℝ,
      (fun s : ℝ ↦ s ^ 2 *
        (independentFirstResiduals θ.1 s
          (2 + θ.2.1 * θ.1 * s) (1 + θ.2.2 * θ.1 * s)).1) r =
        (independentRadiusFirstMetricTriple (θ, r)).1 := by
    intro r
    rfl
  have hmetricA := hmetricARaw.congrFunction (fun r ↦ (hmetricAPath r).symm)
  have hmetricA' : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstMetricTriple (θ, r)).1) 0 0 3 := by
    apply hmetricA.congrCoefficients
    · ring
    · ring
    · ring
  have hmetricCRaw := hRadius.mul hC
  have hmetricCPath : ∀ r : ℝ,
      (fun s : ℝ ↦ s *
        (independentFirstResiduals θ.1 s
          (2 + θ.2.1 * θ.1 * s) (1 + θ.2.2 * θ.1 * s)).2.1) r =
        (independentRadiusFirstMetricTriple (θ, r)).2.1 := by
    intro r
    rfl
  have hmetricC := hmetricCRaw.congrFunction (fun r ↦ (hmetricCPath r).symm)
  have hmetricC' : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstMetricTriple (θ, r)).2.1)
      0 1 (-4 * θ.1) := by
    apply hmetricC.congrCoefficients
    · ring
    · ring
    · ring
  have hmetricDPath : ∀ r : ℝ,
      (independentFirstResiduals θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)).2.2 =
        (independentRadiusFirstMetricTriple (θ, r)).2.2 := by
    intro r
    rfl
  have hmetricD := hD.congrFunction (fun r ↦ (hmetricDPath r).symm)
  have hmetricD' : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstMetricTriple (θ, r)).2.2)
      1 (-2 * θ.1) (6 * θ.1 ^ 2 - 1) := by
    apply hmetricD.congrCoefficients
    · ring
    · ring
    · ring
  have hframe := RealSymmetric2.lowFrame_quadraticGerms hmetricA' hmetricC' hmetricD'
  rcases hframe with ⟨h00, h01, h10, h11⟩
  have h00' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusFirstMetricTriple (θ, r)).1
          (independentRadiusFirstMetricTriple (θ, r)).2.1
          (independentRadiusFirstMetricTriple (θ, r)).2.2) 0 0)
      1 0 (-1 / 2) := by
    apply h00.congrCoefficients
    · ring
    · ring
    · ring
  have h01' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusFirstMetricTriple (θ, r)).1
          (independentRadiusFirstMetricTriple (θ, r)).2.1
          (independentRadiusFirstMetricTriple (θ, r)).2.2) 0 1)
      0 1 (-2 * θ.1) := by
    apply h01.congrCoefficients
    · ring
    · ring
    · ring
  have h10' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusFirstMetricTriple (θ, r)).1
          (independentRadiusFirstMetricTriple (θ, r)).2.1
          (independentRadiusFirstMetricTriple (θ, r)).2.2) 1 0)
      0 (-1) (2 * θ.1) := by
    apply h10.congrCoefficients
    · ring
    · ring
    · ring
  have h11' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusFirstMetricTriple (θ, r)).1
          (independentRadiusFirstMetricTriple (θ, r)).2.1
          (independentRadiusFirstMetricTriple (θ, r)).2.2) 1 1)
      1 0 (-1 / 2) := by
    apply h11.congrCoefficients
    · ring
    · ring
    · ring
  exact ⟨h00', h01', h10', h11'⟩

/-- For every parameter triple, the four entries of the canonical low eigenframe
of the second independent-radius metric path have the indicated quadratic germs. -/
theorem independentRadiusSecondFrameQuadraticGerms (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusSecondMetricTriple (θ, r)).1
            (independentRadiusSecondMetricTriple (θ, r)).2.1
            (independentRadiusSecondMetricTriple (θ, r)).2.2) 0 0)
        1 0 (-2) ∧
      HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusSecondMetricTriple (θ, r)).1
            (independentRadiusSecondMetricTriple (θ, r)).2.1
            (independentRadiusSecondMetricTriple (θ, r)).2.2) 0 1)
        0 2 (θ.1 * (6 * θ.2.2 + θ.2.1 + 36) / 3) ∧
      HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusSecondMetricTriple (θ, r)).1
            (independentRadiusSecondMetricTriple (θ, r)).2.1
            (independentRadiusSecondMetricTriple (θ, r)).2.2) 1 0)
        0 (-2) (-θ.1 * (6 * θ.2.2 + θ.2.1 + 36) / 3) ∧
      HasQuadraticGerm
        (fun r ↦ EuclideanPlane.frame
          (RealSymmetric2.lowVector
            (independentRadiusSecondMetricTriple (θ, r)).1
            (independentRadiusSecondMetricTriple (θ, r)).2.1
            (independentRadiusSecondMetricTriple (θ, r)).2.2) 1 1)
        1 0 (-2) := by
  obtain ⟨hA, hC, hD, _, _⟩ := independentRadiusSecondComponentQuadraticGerms θ
  have hRadius : HasQuadraticGerm (fun r : ℝ ↦ r) 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp [quadraticModel]
  have hRadiusSquareRaw := hRadius.mul hRadius
  have hRadiusSquarePath : ∀ r : ℝ, r * r = r ^ 2 := by
    intro r
    ring
  have hRadiusSquare := hRadiusSquareRaw.congrFunction
    (fun r ↦ (hRadiusSquarePath r).symm)
  have hRadiusSquare' : HasQuadraticGerm (fun r : ℝ ↦ r ^ 2) 0 0 1 := by
    have hzero : (0 * 0 : ℝ) = 0 := by ring
    have hlinear : (0 * 1 + 1 * 0 : ℝ) = 0 := by ring
    have hquadratic : (0 * 0 + 1 * 1 + 0 * 0 : ℝ) = 1 := by ring
    exact hRadiusSquare.congrCoefficients hzero hlinear hquadratic
  have hmetricARaw := hRadiusSquare'.mul hA
  have hmetricAPath : ∀ r : ℝ,
      (fun s : ℝ ↦ s ^ 2 *
        (independentSecondResiduals θ.1 s
          (independentRadiusFirstSpectral (θ, s)).1
          (independentRadiusFirstSpectral (θ, s)).2
          (independentRadiusFirstGradient (θ, s)).1
          (independentRadiusFirstGradient (θ, s)).2).1) r =
        (independentRadiusSecondMetricTriple (θ, r)).1 := by
    intro r
    rfl
  have hmetricA := hmetricARaw.congrFunction (fun r ↦ (hmetricAPath r).symm)
  have hmetricA' : HasQuadraticGerm
      (fun r ↦ (independentRadiusSecondMetricTriple (θ, r)).1) 0 0 6 := by
    apply hmetricA.congrCoefficients
    · ring
    · ring
    · ring
  have hmetricCRaw := hRadius.mul hC
  have hmetricCPath : ∀ r : ℝ,
      (fun s : ℝ ↦ s *
        (independentSecondResiduals θ.1 s
          (independentRadiusFirstSpectral (θ, s)).1
          (independentRadiusFirstSpectral (θ, s)).2
          (independentRadiusFirstGradient (θ, s)).1
          (independentRadiusFirstGradient (θ, s)).2).2.1) r =
        (independentRadiusSecondMetricTriple (θ, r)).2.1 := by
    intro r
    rfl
  have hmetricC := hmetricCRaw.congrFunction (fun r ↦ (hmetricCPath r).symm)
  have hmetricC' : HasQuadraticGerm
      (fun r ↦ (independentRadiusSecondMetricTriple (θ, r)).2.1)
      0 2 (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3) := by
    apply hmetricC.congrCoefficients
    · ring
    · ring
    · ring
  have hmetricDPath : ∀ r : ℝ,
      (independentSecondResiduals θ.1 r
        (independentRadiusFirstSpectral (θ, r)).1
        (independentRadiusFirstSpectral (θ, r)).2
        (independentRadiusFirstGradient (θ, r)).1
        (independentRadiusFirstGradient (θ, r)).2).2.2 =
        (independentRadiusSecondMetricTriple (θ, r)).2.2 := by
    intro r
    rfl
  have hmetricD := hD.congrFunction (fun r ↦ (hmetricDPath r).symm)
  have hmetricD' : HasQuadraticGerm
      (fun r ↦ (independentRadiusSecondMetricTriple (θ, r)).2.2)
      1 (8 * θ.1)
      (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
        78 * θ.1 ^ 2 - 3) / 3) := by
    apply hmetricD.congrCoefficients
    · ring
    · ring
    · ring
  have hframe := RealSymmetric2.lowFrame_quadraticGerms hmetricA' hmetricC' hmetricD'
  rcases hframe with ⟨h00, h01, h10, h11⟩
  have h00' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusSecondMetricTriple (θ, r)).1
          (independentRadiusSecondMetricTriple (θ, r)).2.1
          (independentRadiusSecondMetricTriple (θ, r)).2.2) 0 0)
      1 0 (-2) := by
    apply h00.congrCoefficients
    · ring
    · ring
    · ring
  have h01' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusSecondMetricTriple (θ, r)).1
          (independentRadiusSecondMetricTriple (θ, r)).2.1
          (independentRadiusSecondMetricTriple (θ, r)).2.2) 0 1)
      0 2 (θ.1 * (6 * θ.2.2 + θ.2.1 + 36) / 3) := by
    apply h01.congrCoefficients
    · ring
    · ring
    · ring
  have h10' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusSecondMetricTriple (θ, r)).1
          (independentRadiusSecondMetricTriple (θ, r)).2.1
          (independentRadiusSecondMetricTriple (θ, r)).2.2) 1 0)
      0 (-2) (-θ.1 * (6 * θ.2.2 + θ.2.1 + 36) / 3) := by
    apply h10.congrCoefficients
    · ring
    · ring
    · ring
  have h11' : HasQuadraticGerm
      (fun r ↦ EuclideanPlane.frame
        (RealSymmetric2.lowVector
          (independentRadiusSecondMetricTriple (θ, r)).1
          (independentRadiusSecondMetricTriple (θ, r)).2.1
          (independentRadiusSecondMetricTriple (θ, r)).2.2) 1 1)
      1 0 (-2) := by
    apply h11.congrCoefficients
    · ring
    · ring
    · ring
  exact ⟨h00', h01', h10', h11'⟩

end DFP.TwoLeg.Mixed
