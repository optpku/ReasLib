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

theorem exists_pos_isSeparated_of_finite
    {X : Type*} [EMetricSpace X] {A : Set X} (hA : A.Finite) :
    ∃ r : ℝ≥0, 0 < r ∧ Metric.IsSeparated r A := by
  exact Metric.exists_pos_isSeparated_of_finite hA

@[deprecated_arg hA _hA (since := "2026-12-15")]
theorem exists_finite_separated_cover_containing
    {X : Type*} [PseudoEMetricSpace X] {C A : Set X}
    (hC : TotallyBounded C) (_hA : A.Finite) (hAC : A ⊆ C)
    {r : ℝ≥0} (hr : 0 < r) (hsep : Metric.IsSeparated r A) :
    ∃ S : Set X, A ⊆ S ∧ S ⊆ C ∧ S.Finite ∧
      Metric.IsSeparated r S ∧ Metric.IsCover r C S := by
  exact Metric.exists_finite_separated_cover_containing hC hAC hr hsep

theorem reflTransGen_edist_lt_of_isPreconnected_isCover
    {X : Type*} [PseudoEMetricSpace X] {C S : Set X}
    (hC : IsPreconnected C) (hSC : S ⊆ C) {r : ℝ≥0} (hr : 0 < r)
    (hcover : Metric.IsCover r C S) (a b : S) :
    Relation.ReflTransGen (fun p q : S => edist (p : X) q < (4 * r : ℝ≥0)) a b := by
  exact Metric.reflTransGen_edist_lt_of_isPreconnected_isCover hC hSC hr hcover a b

end DifferentialGeometry.Topology
