/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.Adjoint
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.SmoothBridge
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.SmoothDenseLp


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem adjoint_resolvent (g : SmoothRiemannianMetric I M) :
    (resolvent g).adjoint = H1ComplToLp g := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun v f => ?_
  rw [← resolvent_inner_eq_lpFunctional, real_inner_comm]

theorem resolvent_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (resolvent (I := I) (M := M) g) := by
  rw [← ContinuousLinearMap.denseRange_adjoint_iff, adjoint_resolvent]
  exact denseRange_H1ComplToLp g

def laplacianDomain (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (H1Compl g) :=
  LinearMap.range (resolvent (I := I) (M := M) g).toLinearMap

lemma laplacianDomain_mem_iff (g : SmoothRiemannianMetric I M) {u : H1Compl g} :
    u ∈ laplacianDomain (I := I) (M := M) g ↔
      ∃ f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
        u = resolvent (I := I) (M := M) g f := by
  unfold laplacianDomain
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩
  · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩

def laplacianDomain.preimage (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  Classical.choose ((laplacianDomain_mem_iff (I := I) (M := M) g).mp u.2)

@[simp] lemma resolvent_laplacianDomain_preimage_eq
    (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    resolvent (I := I) (M := M) g
        (laplacianDomain.preimage (I := I) (M := M) g u) =
      (u : H1Compl g) :=
  (Classical.choose_spec ((laplacianDomain_mem_iff (I := I) (M := M) g).mp u.2)).symm

lemma laplacianDomain_preimage_zero (g : SmoothRiemannianMetric I M) :
    laplacianDomain.preimage (I := I) (M := M) g
        (0 : laplacianDomain (I := I) (M := M) g) = 0 := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(resolvent (I := I) (M := M) g).map_zero]
  rfl

lemma laplacianDomain_preimage_add (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g (u + v) =
      laplacianDomain.preimage (I := I) (M := M) g u +
      laplacianDomain.preimage (I := I) (M := M) g v := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(resolvent (I := I) (M := M) g).map_add]
  rw [resolvent_laplacianDomain_preimage_eq, resolvent_laplacianDomain_preimage_eq]
  rfl

lemma laplacianDomain_preimage_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u : laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g (c • u) =
      c • laplacianDomain.preimage (I := I) (M := M) g u := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(resolvent (I := I) (M := M) g).map_smul]
  rw [resolvent_laplacianDomain_preimage_eq]
  rfl

def laplacianDomain.preimageLin (g : SmoothRiemannianMetric I M) :
    laplacianDomain (I := I) (M := M) g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun := laplacianDomain.preimage (I := I) (M := M) g
  map_add' := laplacianDomain_preimage_add (I := I) (M := M) g
  map_smul' c u := laplacianDomain_preimage_smul (I := I) (M := M) g c u

def laplacianOp (g : SmoothRiemannianMetric I M) :
    laplacianDomain (I := I) (M := M) g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ((H1ComplToLp (I := I) (M := M) g).toLinearMap.comp
    (laplacianDomain (I := I) (M := M) g).subtype) -
  laplacianDomain.preimageLin (I := I) (M := M) g

@[simp] lemma laplacianOp_apply (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    laplacianOp (I := I) (M := M) g u =
      H1ComplToLp (I := I) (M := M) g (u : H1Compl g) -
        laplacianDomain.preimage (I := I) (M := M) g u := by
  unfold laplacianOp
  rw [LinearMap.sub_apply]
  rfl

theorem laplacianOp_resolvent (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    laplacianOp (I := I) (M := M) g
        ⟨resolvent (I := I) (M := M) g f,
          (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ =
      H1ComplToLp (I := I) (M := M) g (resolvent (I := I) (M := M) g f) - f := by
  rw [laplacianOp_apply]
  have h_preimage_eq :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨resolvent (I := I) (M := M) g f,
            (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ = f := by
    apply resolvent_injective (I := I) (M := M) g
    rw [resolvent_laplacianDomain_preimage_eq]
  rw [h_preimage_eq]

lemma smoothToH1Compl_mem_laplacianDomain
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g u ∈
      laplacianDomain (I := I) (M := M) g := by
  rw [laplacianDomain_mem_iff]
  refine ⟨smoothToLp (I := I) (M := M) g u.oneSubLapClassical, ?_⟩
  exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u

theorem laplacianDomain_preimage_smoothToH1Compl
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    laplacianDomain.preimage g ⟨smoothToH1Compl g u, smoothToH1Compl_mem_laplacianDomain u⟩ =
      smoothToLp g u.oneSubLapClassical := by
  apply resolvent_injective g
  rw [resolvent_laplacianDomain_preimage_eq]
  exact smoothToH1Compl_eq_resolvent_oneSubLap u

theorem laplacianOp_smoothToH1Compl
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    laplacianOp (I := I) (M := M) g
        ⟨smoothToH1Compl (I := I) (M := M) g u,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ =
      smoothToLp (I := I) (M := M) g u -
        smoothToLp (I := I) (M := M) g u.oneSubLapClassical := by
  rw [laplacianOp_apply, laplacianDomain_preimage_smoothToH1Compl]
  exact congrArg (· - smoothToLp g u.oneSubLapClassical) (H1ComplToLp_smoothToH1Compl g u)

theorem laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    laplacianOp (I := I) (M := M) g
        ⟨smoothToH1Compl (I := I) (M := M) g u,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ =
      smoothToLp (I := I) (M := M) g u.laplacian := by
  rw [laplacianOp_smoothToH1Compl]
  rw [← map_sub, SmoothScalar.sub_oneSubLapClassical]

private lemma h1Inner_eq_lpInner_with_preimage
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪(u : H1Compl g), (v : H1Compl g)⟫_ℝ =
      ⟪H1ComplToLp (I := I) (M := M) g (v : H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g u⟫_ℝ := by
  have h_u_eq : (u : H1Compl g) = resolvent (I := I) (M := M) g
      (laplacianDomain.preimage (I := I) (M := M) g u) :=
    (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g u).symm
  rw [h_u_eq]
  exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g
    (laplacianDomain.preimage (I := I) (M := M) g u) (v : H1Compl g)

private lemma lpInner_preimage_swap
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪H1ComplToLp (I := I) (M := M) g (v : H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g u⟫_ℝ =
      ⟪H1ComplToLp (I := I) (M := M) g (u : H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g v⟫_ℝ := by
  rw [← h1Inner_eq_lpInner_with_preimage (I := I) (M := M) g u v]
  rw [← h1Inner_eq_lpInner_with_preimage (I := I) (M := M) g v u]
  exact real_inner_comm _ _

theorem laplacianOp_symmetric (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪H1ComplToLp (I := I) (M := M) g (u : H1Compl g),
        laplacianOp (I := I) (M := M) g v⟫_ℝ =
      ⟪laplacianOp (I := I) (M := M) g u,
        H1ComplToLp (I := I) (M := M) g (v : H1Compl g)⟫_ℝ := by
  rw [laplacianOp_apply, laplacianOp_apply]
  rw [inner_sub_right, inner_sub_left]
  have h_swap := lpInner_preimage_swap (I := I) (M := M) g v u
  have h_swap_inner :
      ⟪H1ComplToLp (I := I) (M := M) g (u : H1Compl g),
          laplacianDomain.preimage (I := I) (M := M) g v⟫_ℝ =
        ⟪laplacianDomain.preimage (I := I) (M := M) g u,
          H1ComplToLp (I := I) (M := M) g (v : H1Compl g)⟫_ℝ := by
    rw [h_swap, real_inner_comm]
  linarith [h_swap_inner]

theorem h1Inner_symmetric_on_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪(u : H1Compl g), (v : H1Compl g)⟫_ℝ =
      ⟪(v : H1Compl g), (u : H1Compl g)⟫_ℝ :=
  real_inner_comm _ _

end Laplacian
end Analysis
end DifferentialGeometry

end
