/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem MemW1pWitness.exists_compactly_supported_extension
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {u : E → ℝ} (hu : MemW1pWitness p u Omega)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ Omega) :
    ∃ (U : E → ℝ) (hU : MemW1pWitness p U Set.univ),
      HasCompactSupport U ∧ tsupport U ⊆ Omega ∧
      EqOn U u K ∧ EqOn hU.weakGrad hu.weakGrad K := by
  obtain ⟨v, w, hc, hs, he, hg⟩ := hu.exists_compactly_supported_localization hp hOmega hK hsub
  refine ⟨v, w.extendOfSupport hp hOmega hs, hc, hs, he, ?_⟩
  intro x hx
  rw [MemW1pWitness.extendOfSupport_weakGrad, Set.indicator_of_mem (hsub hx), hg hx]

end DeGiorgi
