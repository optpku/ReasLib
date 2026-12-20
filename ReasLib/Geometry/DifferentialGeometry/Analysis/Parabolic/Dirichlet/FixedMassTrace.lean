/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletDensity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.LionsMagenes

/-! The Dirichlet mass is J*J for the inclusion into L².
Its continuous trace and endpoint values follow from the Hilbert triple formula. -/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private abbrev DirichletL2
    (q : SmoothRiemannianMetric (I_half n) M) :=
  Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) q)

theorem exists_continuous_l2_representative_of_resolvent_timeH1
    (q : SmoothRiemannianMetric (I_half n) M)
    {T : ℝ}
    (u : timeL2 (H1ComplDirichlet q) T)
    (w : timeH1 (H1ComplDirichlet q) T)
    (hmass : (fun t => resolventDirichlet q
      (H1ComplDirichletToLp q (u t))) =ᵐ[timeMeasure T] w.toFun) :
    ∃ U : ℝ → DirichletL2 q,
      ContinuousOn U (Icc (0 : ℝ) T) ∧
      (U =ᵐ[timeMeasure T] fun t => H1ComplDirichletToLp q (u t)) ∧
      ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          ∫ t in a..b, 2 * inner ℝ (u t) (w.deriv t) := by
  have hex : ∃ U, IsEnergyTrace (H1ComplDirichletToLp q) u w U := by
    rcases lt_or_ge 0 T with hT | hT
    · rw [← adjoint_H1ComplDirichletToLp] at hmass
      obtain ⟨U, hU, _⟩ := exists_energyTrace_of_adjoint_timeH1
        (H1ComplDirichletToLp_injective q) hT hmass
      exact ⟨U, hU⟩
    · exact ⟨_, isEnergyTrace_const_of_nonpos hT 0⟩
  obtain ⟨U, hU⟩ := hex
  exact ⟨U, hU.continuousOn, hU.ae_eq, hU.energy⟩

theorem exists_continuous_l2_representative_of_mass_timeH1
    (q : SmoothRiemannianMetric (I_half n) M)
    {T : ℝ} (hT : 0 ≤ T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (w : timeH1 (H1ComplDirichlet q) T)
    (f₀ : DirichletL2 q)
    (hmass : (fun t => resolventDirichlet q
      (H1ComplDirichletToLp q (u t))) =ᵐ[timeMeasure T] w.toFun)
    (hinit : w.initial = resolventDirichlet q f₀) :
    ∃ U : ℝ → DirichletL2 q,
      ContinuousOn U (Icc (0 : ℝ) T) ∧
      (U =ᵐ[timeMeasure T] fun t => H1ComplDirichletToLp q (u t)) ∧
      U 0 = f₀ ∧
      ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          ∫ t in a..b, 2 * inner ℝ (u t) (w.deriv t) := by
  rcases hT.eq_or_lt with hT | hT
  · have hU : IsEnergyTrace (H1ComplDirichletToLp q) u w (fun _ => f₀) :=
      isEnergyTrace_const_of_nonpos hT.ge f₀
    exact ⟨_, hU.continuousOn, hU.ae_eq, rfl, hU.energy⟩
  · rw [← adjoint_H1ComplDirichletToLp] at hmass
    obtain ⟨U, hU, hpoint⟩ := exists_energyTrace_of_adjoint_timeH1
      (H1ComplDirichletToLp_injective q) hT hmass
    refine ⟨U, hU.continuousOn, hU.ae_eq, resolventDirichlet_injective q ?_, hU.energy⟩
    simpa only [adjoint_H1ComplDirichletToLp, timeH1.toFun_zero, hinit] using
      hpoint 0 ⟨le_rfl, hT.le⟩

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
