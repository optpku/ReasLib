/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Metric.Packing

set_option autoImplicit false

open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Topology

theorem exists_finite_separated_cover_containing
    {X : Type*} [PseudoEMetricSpace X] {C A : Set X}
    (hC : TotallyBounded C) (_hA : A.Finite) (hAC : A ⊆ C)
    {r : ℝ≥0} (hr : 0 < r) (hsep : Metric.IsSeparated r A) :
    ∃ S : Set X, A ⊆ S ∧ S ⊆ C ∧ S.Finite ∧
      Metric.IsSeparated r S ∧ Metric.IsCover r C S := by
  exact Metric.exists_finite_separated_cover_containing hC hAC hr hsep

end DifferentialGeometry.Topology
