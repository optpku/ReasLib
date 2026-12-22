/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def IsTopologicalSolidTorus {E : Type u} [TopologicalSpace E] (S : Set E) : Prop :=
  Nonempty (S ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))

protected theorem IsTopologicalSolidTorus.isCompact {M : Type*} [TopologicalSpace M]
    {S : Set M} (hS : IsTopologicalSolidTorus S) : IsCompact S := by
  obtain ⟨f⟩ := hS
  exact isCompact_iff_compactSpace.mpr f.symm.compactSpace

end DifferentialGeometry.Topology.PiecewiseLinear
