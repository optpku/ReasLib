/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.ComponentDisk

noncomputable section

open DifferentialGeometry.Topology (closedDisk)

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] in
theorem differential_subtypeVal (U : TopologicalSpace.Opens Q)
    (v : SmoothDisk (I := I) (Q := U)) (u : SmoothDisk (I := I) (Q := Q))
    (hmap : ∀ z, u.map z = (v.map z : Q)) (z : closedDisk) (X : ℂ) :
    (v.differential z X : E) = (u.differential z X : E) := by
  have hext : Geometry.diskExtension u.map = Subtype.val ∘ Geometry.diskExtension v.map := by
    rw [show (u.map : closedDisk → Q) = (fun z => (v.map z : Q)) from funext hmap]
    rfl
  have hd := DifferentialGeometry.Topology.mfderivWithin_subtypeVal_comp
    (I := 𝓘(ℝ, ℂ)) (J := I) U (Geometry.diskExtension v.map)
    (Metric.closedBall (0 : ℂ) 1) (z : ℂ) (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
  change mfderivWithin 𝓘(ℝ, ℂ) I (Geometry.diskExtension v.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) X =
    mfderivWithin 𝓘(ℝ, ℂ) I (Geometry.diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) X
  rw [hext, hd]
  rfl

theorem conformal_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q)
    (v : SmoothDisk (I := I) (Q := U)) (u : SmoothDisk (I := I) (Q := Q))
    (hmap : ∀ z, u.map z = (v.map z : Q)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    v.IsConformal (g.restrictOpen U) ↔ u.IsConformal g := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  have hd := differential_subtypeVal U v u hmap
  unfold SmoothDisk.IsConformal
  have hi (z : closedDisk) (X Y : ℂ) :
      (g.restrictOpen U).inner (v.map z) (v.differential z X) (v.differential z Y) =
      g.inner (u.map z) (u.differential z X) (u.differential z Y) := by
    change g.inner (v.map z : Q) (v.differential z X) (v.differential z Y) = _
    rw [hd z X, hd z Y, hmap z]
  simp only [hi]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
