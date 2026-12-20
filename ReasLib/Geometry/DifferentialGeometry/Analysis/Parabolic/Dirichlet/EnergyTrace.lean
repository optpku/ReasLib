/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.LionsMagenes
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.DirichletHs.EnergyDuality

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Hs

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_continuous_dirichletHs_zero_representative
    (q : SmoothRiemannianMetric (I_half n) M)
    {T : ℝ} (hT : 0 < T)
    (u : timeH1 (DirichletHs q (-1)) T)
    (U₁ : timeL2 (DirichletHs q 1) T)
    (hfield : (fun t => dirichletHsInclusion (show (-1 : ℝ) ≤ 1 by norm_num) (U₁ t))
      =ᵐ[timeMeasure T] u.toFun) :
    ∃ U : ℝ → DirichletHs q 0,
      ContinuousOn U (Icc (0 : ℝ) T) ∧
      (U =ᵐ[timeMeasure T] fun t =>
        dirichletHsInclusion (show (0 : ℝ) ≤ 1 by norm_num) (U₁ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        dirichletHsInclusion (show (-1 : ℝ) ≤ 0 by norm_num) (U t) = u.toFun t) ∧
      ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          ∫ t in a..b, 2 * dirichletHsNegOneEquivH1Dual q (u.deriv t)
            (dirichletHsOneEquivH1Compl q (U₁ t)) := by
  let J := dirichletHsInclusion (g := q) (show (0 : ℝ) ≤ 1 by norm_num)
  let K := dirichletHsInclusion (g := q) (show (-1 : ℝ) ≤ 0 by norm_num)
  have hlink : (fun t => K (J (U₁ t))) =ᵐ[timeMeasure T] u.toFun := by
    filter_upwards [hfield] with t ht
    dsimp only [K, J]
    rw [← DirichletHs.dirichletHsInclusion_trans_apply]
    exact ht
  have hdual (x y) : inner ℝ (J x) y = inner ℝ (dirichletHsOneEquivH1Compl q x)
      (dirichletHsNegOneRieszEquivH1Compl q (K y)) := by
    dsimp only [J, K]
    rw [← (dirichletHsZeroEquivL2 q).inner_map_map, ←
      H1ComplDirichletToLp_dirichletHsOneEquivH1Compl, dirichletHsNegOneRieszEquivH1Compl_inclusion_zero,
      real_inner_comm (resolventDirichlet q _), resolventDirichlet_inner_eq_lpFunctional]
  obtain ⟨U, hc, ha, hp, he⟩ := exists_intermediate_trace J K (dirichletHsOneEquivH1Compl q)
    (dirichletHsNegOneRieszEquivH1Compl q) (DirichletHs.dirichletHsInclusion_injective _)
    hdual hT hlink
  refine ⟨U, hc, ha, hp, fun a b ha hb => (he a b ha hb).trans ?_⟩
  simp_rw [dirichletHsNegOneEquivH1Dual_apply,
    real_inner_comm (dirichletHsOneEquivH1Compl q _) (dirichletHsNegOneRieszEquivH1Compl q _)]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
