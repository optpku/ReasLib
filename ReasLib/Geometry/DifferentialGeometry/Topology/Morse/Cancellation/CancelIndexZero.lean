/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Cancellation.CancelFunction
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Cancellation.Flow.CancelGoodExists

open Set

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}

variable {f : M → ℝ}

namespace GradientLikeStrip

variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

namespace IndexZeroCancellingPair

variable [DecidableEq M] {a' b' : ℝ} {p q : M}

theorem main (c : IndexZeroCancellingPair I f a' b' p q) :
    ∃ g : M → ℝ, ModifiedWithin f a' b' g ∧ MorseStrip I g a' b' ∧
      ∀ x, g x ∈ Ioo a' b' → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g x := by
  obtain ⟨k, ⟨hk⟩⟩ := c.exists_good
  exact k.exists_modification hk

end IndexZeroCancellingPair

end GradientLikeStrip

end DifferentialGeometry.Topology
