/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.SpatialFirstVariation

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [hDim : NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

-- Preserve the dimension assumption in the original regular-time interface.
include hDim

theorem hasDerivAt_lChartAction_line
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 ≤ L) (u v : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hbuf : MapsTo
      (fun q : Real × Real ↦ u.toFun q.2 + q.1 • v.toFun q.2)
      (Icc (-1 : Real) 1 ×ˢ Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    HasDerivAt (fun c : Real ↦ lChartAction S T a p (u + c • v))
      (∫ r in (0 : Real)..L,
        inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
          inner Real
            (chartGramOp (I := I) S.family p
              (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
            (v.deriv r)) 0 := by
  obtain ⟨hG, hSc⟩ := continuousOn_lChart_spatial_derivatives S hS p
  exact hasDerivAt_lChartAction_line_of_spatial_derivatives
    S hS T a p hL u v D.regular_subset hreg
    (fun r hr => hreg r ⟨hr.1.le, hr.2.le⟩) hG hSc hbuf

theorem lChartAction_weak_euler_lagrange_of_isLocalMinOn
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hmin : IsLocalMinOn (lChartAction S T a p) (sameTimeEnds u) u) :
    IntegrableOn (lChartForce (I := I) S T a p u)
        (Icc (0 : Real) L) volume ∧
      ∀ v : timeH1 E L, v.initial = 0 → v.toFun L = 0 →
        (∫ r in (0 : Real)..L,
          inner Real (lChartForce (I := I) S T a p u r) (v.toFun r) +
            inner Real
              (chartGramOp (I := I) S.family p
                (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
              (v.deriv r)) = 0 := by
  obtain ⟨hG, hSc⟩ := continuousOn_lChart_spatial_derivatives S hS p
  exact lChartAction_weak_euler_lagrange_of_spatial_derivatives
    S hS T a p hL u D.regular_subset hreg
    (fun r hr => hreg r ⟨hr.1.le, hr.2.le⟩) hG hSc hchart hmin

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
