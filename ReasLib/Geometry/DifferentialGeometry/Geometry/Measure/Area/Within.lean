/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.ManifoldDensity
import ReasLib.MeasureTheory.Measure.Haar.Convex

/-!
# Area density on a parameter domain

The differential within the domain records boundary information. On convex
domains the usual area density agrees with it almost everywhere.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

def riemannianAreaDensityWithin (g : SmoothRiemannianMetric I M) (u : ℂ → M)
    (s : Set ℂ) (z : ℂ) : ℝ :=
  tangentTwoJacobian g (mfderivWithin 𝓘(ℝ, ℂ) I u s z (1 : ℂ))
    (mfderivWithin 𝓘(ℝ, ℂ) I u s z Complex.I)

theorem riemannianAreaDensityWithin_congr (g : SmoothRiemannianMetric I M)
    {u v : ℂ → M} {s : Set ℂ} (h : EqOn u v s) {z : ℂ} (hz : z ∈ s) :
    riemannianAreaDensityWithin g u s z = riemannianAreaDensityWithin g v s z := by
  unfold riemannianAreaDensityWithin
  rw [mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℂ)) (I' := I) h hz, h hz]
  rfl

theorem riemannianAreaDensityWithin_of_mem_nhds (g : SmoothRiemannianMetric I M)
    (u : ℂ → M) {s : Set ℂ} {z : ℂ} (hs : s ∈ 𝓝 z) :
    riemannianAreaDensityWithin g u s z = riemannianAreaDensity g u z := by
  rw [riemannianAreaDensityWithin, mfderivWithin_of_mem_nhds hs]
  rfl

theorem riemannianAreaDensityWithin_ae_eq (g : SmoothRiemannianMetric I M)
    (u : ℂ → M) {s : Set ℂ} (hs : Convex ℝ s) :
    riemannianAreaDensityWithin g u s =ᵐ[volume.restrict s] riemannianAreaDensity g u :=
  hs.ae_mem_nhds.mono fun _ hz ↦ riemannianAreaDensityWithin_of_mem_nhds g u hz

/-- A parametrization which factors through a real curve has rank at most one. -/
theorem riemannianAreaDensityWithin_comp_real (g : SmoothRiemannianMetric I M)
    {f : ℝ → M} {p : ℂ → ℝ} {s : Set ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (p z))
    (hp : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) p s z)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) s z) :
    riemannianAreaDensityWithin g (f ∘ p) s z = 0 := by
  have hd := mfderivWithin_comp z hf.mdifferentiableWithinAt hp
    (show s ⊆ p ⁻¹' (univ : Set ℝ) from fun _ _ ↦ mem_univ _) hs
  rw [mfderivWithin_univ] at hd
  let A : ℝ →L[ℝ] TangentSpace I (f (p z)) := mfderiv 𝓘(ℝ, ℝ) I f (p z)
  let B : ℂ →L[ℝ] ℝ := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) p s z
  have hcol (v : ℂ) :
      mfderivWithin 𝓘(ℝ, ℂ) I (f ∘ p) s z v = B v • A 1 := by
    rw [hd]
    change A (B v) = B v • A 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [riemannianAreaDensityWithin, hcol, hcol, tangentTwoJacobian]
  simp only [map_smul, smul_apply, smul_eq_mul]
  convert Real.sqrt_zero using 2
  ring

theorem riemannianAreaDensity_comp_real (g : SmoothRiemannianMetric I M)
    {f : ℝ → M} {p : ℂ → ℝ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (p z))
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) p z) :
    riemannianAreaDensity g (f ∘ p) z = 0 := by
  rw [← riemannianAreaDensityWithin_of_mem_nhds g _ (univ_mem : Set.univ ∈ 𝓝 z)]
  exact riemannianAreaDensityWithin_comp_real g hf hp.mdifferentiableWithinAt (uniqueMDiffWithinAt_univ _)

theorem riemannianAreaDensityWithin_eq_zero_of_subsingleton [Subsingleton E]
    (g : SmoothRiemannianMetric I M) (u : ℂ → M) (s : Set ℂ) (z : ℂ) :
    riemannianAreaDensityWithin g u s z = 0 := by
  let : Subsingleton (TangentSpace I (u z)) := ‹Subsingleton E›
  have h (v : ℂ) : mfderivWithin 𝓘(ℝ, ℂ) I u s z v = 0 := Subsingleton.elim _ _
  rw [riemannianAreaDensityWithin, h, h]
  simp [tangentTwoJacobian]

theorem riemannianAreaDensityWithin_eq_zero_of_eventuallyEq_const
    (g : SmoothRiemannianMetric I M) {u : ℂ → M} {s : Set ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) (h : u =ᶠ[𝓝 z] fun _ ↦ u z) :
    riemannianAreaDensityWithin g u s z = 0 := by
  rw [riemannianAreaDensityWithin_of_mem_nhds g u hs, riemannianAreaDensity_congr g h,
    riemannianAreaDensity_const]

end DifferentialGeometry.Geometry
