/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-! # Laplace eigenvalues from resolvent eigenvalues -/

namespace DifferentialGeometry.Analysis.Laplacian

/-- Convert an eigenvalue of the resolvent to one of the Laplacian. -/
noncomputable def laplacianEigenvalueOf (μ : ℝ) : ℝ := (1 - μ) / μ

theorem laplacianEigenvalueOf_nonneg_of_mem_Ioc {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ laplacianEigenvalueOf μ :=
  div_nonneg (sub_nonneg.mpr hμ.2) hμ.1.le

end DifferentialGeometry.Analysis.Laplacian
