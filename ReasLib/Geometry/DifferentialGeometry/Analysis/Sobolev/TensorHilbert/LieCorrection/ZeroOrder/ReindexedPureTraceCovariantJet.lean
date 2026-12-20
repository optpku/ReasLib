/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem reindexedPureTrace_sub
    (g gT gU : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) :
    reindexedPureTrace g gT p σ -
      reindexedPureTrace g gU p σ =
      reindexCoefficientInputSlots (I := I) (M := M) g (p + 2) p
        (pureTrace g gT p -
          pureTrace g gU p) σ := by
  rw [reindexedPureTrace, reindexedPureTrace, ← reindexCoefficientInputSlots_sub]

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_reindexedPureTrace
    (g gm : SmoothRiemannianMetric I M) (p m : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) :
    covariantJetNormSq (I := I) (M := M) g m
        (reindexedPureTrace g gm p σ) =
      covariantJetNormSq (I := I) (M := M) g m
        (pureTrace g gm p) := by
  rw [reindexedPureTrace, covariantJetNormSq_reindexCoefficientInputSlots]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
