/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.ClosedManifold
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.SmoothBridge
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

abbrev heatMassSpace (g : SmoothRiemannianMetric I M) :=
  Lp ℝ 2 (riemannianVolumeMeasure I M g)

noncomputable def heatMassOne (g : SmoothRiemannianMetric I M) : heatMassSpace g := by
  classical
  letI : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact indicatorConstLp 2 (MeasurableSet.univ : MeasurableSet (Set.univ : Set M))
    (measure_ne_top (riemannianVolumeMeasure I M g) Set.univ) (1 : ℝ)

noncomputable def heatMass (g : SmoothRiemannianMetric I M)
    (u₀ : heatMassSpace g) (t : ℝ) : ℝ :=
  ⟪heatMassOne (I := I) (M := M) g, heatSemigroup (I := I) (M := M) g t u₀⟫_ℝ

theorem heatMass_eq_integral
    (g : SmoothRiemannianMetric I M) (v : heatMassSpace g)
    (s : ℝ) :
    heatMass (I := I) (M := M) g v s =
      ∫ x, ((heatSemigroup (I := I) (M := M) g s v : heatMassSpace g) : M → ℝ) x
        ∂(riemannianVolumeMeasure I M g) := by
  classical
  set μ := riemannianVolumeMeasure I M g with hμ
  let : IsFiniteMeasure μ := by
    rw [hμ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  unfold heatMass
  calc
    ⟪heatMassOne (I := I) (M := M) g, heatSemigroup (I := I) (M := M) g s v⟫_ℝ =
        ∫ x in Set.univ, ((heatSemigroup (I := I) (M := M) g s v :
            heatMassSpace g) : M → ℝ) x ∂μ := by
      exact MeasureTheory.L2.inner_indicatorConstLp_one
        (μ := μ) (𝕜 := ℝ)
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set M))
        (measure_ne_top μ Set.univ) (heatSemigroup (I := I) (M := M) g s v)
    _ = ∫ x, ((heatSemigroup (I := I) (M := M) g s v : heatMassSpace g) : M → ℝ) x ∂μ :=
      setIntegral_univ

theorem heatMass_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (u₀ : heatMassSpace g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => heatMass (I := I) (M := M) g u₀ s)
      ⟪heatMassOne (I := I) (M := M) g, -(heatPower (I := I) (M := M) g 1 t u₀)⟫_ℝ t := by
  obtain ⟨u_smooth, du_smooth, hu, hdu, hderiv, hlap⟩ :=
    heatSemigroup_has_smooth_generator_representative_of_closed (I := I) (M := M) g ht u₀
  let L : heatMassSpace g →L[ℝ] ℝ :=
    innerSL (𝕜 := ℝ) (E := heatMassSpace g)
      (heatMassOne (I := I) (M := M) g)
  have hcomp : HasDerivAt (fun s : ℝ =>
      L (heatSemigroup (I := I) (M := M) g s u₀))
      (L (smoothToLp (I := I) (M := M) g du_smooth)) t := by
    exact HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt hderiv
  have hmass_eq : (fun s : ℝ => heatMass (I := I) (M := M) g u₀ s) =
      fun s : ℝ => L (heatSemigroup (I := I) (M := M) g s u₀) := by
    funext s
    rfl
  have hval_eq : ⟪heatMassOne (I := I) (M := M) g, -(heatPower (I := I) (M := M) g 1 t u₀)⟫_ℝ =
      L (smoothToLp (I := I) (M := M) g du_smooth) := by
    rw [hdu]
    rfl
  simpa [hmass_eq, hval_eq] using hcomp

theorem heatMass_deriv_zero
    (g : SmoothRiemannianMetric I M)
    (u₀ : heatMassSpace g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => heatMass (I := I) (M := M) g u₀ s) 0 t := by
  have hderiv := heatMass_hasDerivAt (I := I) (M := M) g u₀ ht
  have hval : ⟪heatMassOne (I := I) (M := M) g,
      -(heatPower (I := I) (M := M) g 1 t u₀)⟫_ℝ = 0 := by
    obtain ⟨u_smooth, du_smooth, hu, hdu, hderiv', hlap⟩ :=
      heatSemigroup_has_smooth_generator_representative_of_closed (I := I) (M := M) g ht u₀
    rw [← hdu]
    classical
    set μ := riemannianVolumeMeasure I M g with hμ
    let : IsFiniteMeasure μ := by
      rw [hμ]
      exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
    have hinner :
        ⟪heatMassOne (I := I) (M := M) g, smoothToLp (I := I) (M := M) g du_smooth⟫_ℝ =
          ∫ x in Set.univ, ((smoothToLp (I := I) (M := M) g du_smooth :
            heatMassSpace g) : M → ℝ) x ∂μ := by
      exact MeasureTheory.L2.inner_indicatorConstLp_one
        (μ := μ) (𝕜 := ℝ)
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set M))
        (measure_ne_top μ Set.univ) (smoothToLp (I := I) (M := M) g du_smooth)
    rw [hinner]
    rw [setIntegral_univ]
    have hae := MemLp.coeFn_toLp (f := du_smooth.toFun) (p := (2 : ℝ≥0∞))
      (μ := μ) du_smooth.memLp_two
    have hint_congr : (∫ x, ((smoothToLp (I := I) (M := M) g du_smooth :
        heatMassSpace g) : M → ℝ) x ∂μ) =
        ∫ x, du_smooth.toFun x ∂μ := by
      apply MeasureTheory.integral_congr_ae
      exact hae
    rw [hint_congr]
    have htoFun : du_smooth.toFun = ΔG (I := I) g u_smooth.toContMDiffMap := by
      rw [← congrArg SmoothScalar.toFun hlap]
      exact SmoothScalar.laplacian_toFun u_smooth
    rw [htoFun]
    exact laplacian_integral_eq_zero (I := I) (M := M) g u_smooth.smooth
  simpa [hval] using hderiv

theorem heatSemigroup_mass_invariant
    (g : SmoothRiemannianMetric I M)
    (u₀ : heatMassSpace g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ((heatSemigroup (I := I) (M := M) g t u₀ : heatMassSpace g) : M → ℝ) x
        ∂(riemannianVolumeMeasure I M g)) =
      ∫ x, ((u₀ : heatMassSpace g) : M → ℝ) x
        ∂(riemannianVolumeMeasure I M g) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hc : ContinuousOn (heatMass g u₀) (Icc 0 t) :=
    (continuousOn_const.inner ((heatSemigroup g).continuousOn_apply u₀)).mono Icc_subset_Ici_self
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (heatMass g u₀) (fun _ => 0) ht hc
    (fun x hx => heatMass_deriv_zero g u₀ hx.1)
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_ne_zero.mpr ht.ne'))
  rw [← heatMass_eq_integral, heq, heatMass_eq_integral]
  simp

end HeatEquation
end Analysis
end DifferentialGeometry

end
