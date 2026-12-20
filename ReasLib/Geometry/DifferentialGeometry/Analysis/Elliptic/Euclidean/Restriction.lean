/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Localization
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem bilinFormOfCoeff_restrict_eq_integral
    {Omega W : Set E} (hW : IsOpen W)
    (hsub : W ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f v : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ z, MemH01 z Omega →
      ∀ hz : MemW1pWitness 2 z Omega,
        bilinFormOfCoeff A hu hz =
          ∫ x in Omega, f x * z x ∂(volume : Measure E))
    (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
      ∫ x in W, f x * v x ∂(volume : Measure E) := by
  rw [bilinFormOfCoeff_restrict_eq_zeroExtend hW hsub A hu hv0 hv,
    hweak _ (hv0.indicator hW.measurableSet hsub)]
  have he : (fun x => f x * W.indicator v x) = W.indicator (fun x => f x * v x) := by
    ext x
    by_cases hx : x ∈ W <;> simp [hx]
  rw [he, integral_indicator hW.measurableSet, Measure.restrict_restrict_of_subset hsub]

end DeGiorgi
