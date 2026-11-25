/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.Analyticity

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFP.SecondLeg

/-- The unnormalized low-frame coordinate expression formed from the output metric and
output gradient at a second-leg state. -/
@[expose] def lowGradientTransverseNumerator (x : ℝ × ℝ × ℝ) : ℝ :=
  let metric := outputMetric x.1 x.2.1 x.2.2
  let gradient := outputGradient x.1 x.2.1 x.2.2
  (metric 1 1 - RealSymmetric2.low (metric 0 0) (metric 0 1) (metric 1 1)) *
      gradient 0 - metric 0 1 * gradient 1

/-- The `RealSymmetric2` low-eigenvector normalization of the output metric at a
second-leg state. -/
@[expose] def lowGradientTransverseDenominator (x : ℝ × ℝ × ℝ) : ℝ :=
  let metric := outputMetric x.1 x.2.1 x.2.2
  RealSymmetric2.lowDenom (metric 0 0) (metric 0 1) (metric 1 1)

/-- The frame-coordinate identity together with the two displayed frame-entry formulas
implies the low gradient factor equals the explicit transverse quotient. -/
theorem gradientFactors_low_eq_transverseQuotient_of_frame
    (x : ℝ × ℝ × ℝ)
    (hcoordinate :
      (frame x.1 x.2.1 x.2.2).transpose *ᵥ
          outputGradient x.1 x.2.1 x.2.2 =
        ![(gradientFactors x.1 x.2.1 x.2.2).1,
          x.1 ^ 2 * (gradientFactors x.1 x.2.1 x.2.2).2])
    (hframe0 :
      frame x.1 x.2.1 x.2.2 0 0 =
        (outputMetric x.1 x.2.1 x.2.2 1 1 -
          RealSymmetric2.low (outputMetric x.1 x.2.1 x.2.2 0 0)
            (outputMetric x.1 x.2.1 x.2.2 0 1)
            (outputMetric x.1 x.2.1 x.2.2 1 1)) /
          lowGradientTransverseDenominator x)
    (hframe1 :
      frame x.1 x.2.1 x.2.2 1 0 =
        -outputMetric x.1 x.2.1 x.2.2 0 1 /
          lowGradientTransverseDenominator x) :
    (gradientFactors x.1 x.2.1 x.2.2).1 =
      lowGradientTransverseNumerator x / lowGradientTransverseDenominator x := by
  have hlow := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hcoordinate
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply] at hlow
  have hlow' :
      frame x.1 x.2.1 x.2.2 0 0 * outputGradient x.1 x.2.1 x.2.2 0 +
          frame x.1 x.2.1 x.2.2 1 0 * outputGradient x.1 x.2.1 x.2.2 1 =
        (gradientFactors x.1 x.2.1 x.2.2).1 := by
    simpa using hlow
  rw [← hlow', lowGradientTransverseNumerator]
  dsimp [lowGradientTransverseNumerator, lowGradientTransverseDenominator]
  dsimp [lowGradientTransverseDenominator] at hframe0 hframe1 ⊢
  rw [hframe0, hframe1]
  field_simp
  ring_nf

end DFP.SecondLeg
