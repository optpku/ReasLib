/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci

/-! # Moving an orthonormal frame by the Ricci endomorphism -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A time-dependent isometry from the reference bundle to the evolving
metric, including its initial value, spatial regularity and time equation. -/
structure IsUhlenbeckFrame [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (J : Set ℝ) (s : ℝ)
    (gSource : RiemannianMetric (TangentSpace I : M → Type _))
    (ι₀ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (ι : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x) : Prop where
  initial : ∀ x, ι s x = ι₀ x
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)))
    (J ×ˢ (Set.univ : Set M))
  smooth_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)))
    (J ×ˢ (Set.univ : Set M))
  ode : ∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun r => ι r x v)
    (ricciSharp (S.family.metric t) x (ι t x v)) J t
  isometry : ∀ t ∈ J, ∀ x v w,
    (S.family.metric t).inner x (ι t x v) (ι t x w) = gSource.inner x v w

theorem ricciEndAt_metricRicci_eq_ricciSharp
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (x : M) :
    (ricciEndAt g (metricRicci g x)).toContinuousLinearMap = ricciSharp g x := by
  ext v
  apply ricciSharpVec_unique g x v
  intro w
  rw [LinearMap.coe_toContinuousLinearMap', ricciEnd_inner]
  exact metricRicciAt_apply_eq_ricciTensor g x v w

theorem IsUhlenbeckFrame.hasDerivWithinAt [I.Boundaryless]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {J : Set ℝ} {s : ℝ}
    {gSource : RiemannianMetric (TangentSpace I : M → Type _)}
    {ι₀ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x}
    {ι : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x}
    (h : IsUhlenbeckFrame S J s gSource ι₀ ι)
    {t : ℝ} (ht : t ∈ J) (x : M) (v : TangentSpace I x) :
    HasDerivWithinAt (fun r => ι r x v)
      ((ricciEndAt (S.family.metric t) (metricRicci (S.family.metric t) x)).toContinuousLinearMap
        (ι t x v)) J t := by
  rw [ricciEndAt_metricRicci_eq_ricciSharp]
  exact h.ode x v t ht

end DifferentialGeometry.PDE.RicciFlow
