/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.DirichletHs.Inclusion

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Hs

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

namespace DirichletHs

variable {g : SmoothRiemannianMetric (I_half n) M} {σ : ℝ}

def ofFiniteSupport (g : SmoothRiemannianMetric (I_half n) M) (σ : ℝ)
    (f : DirichletLaplacianEigenIndex g → ℝ)
    (hf : (Function.support f).Finite) :
    DirichletHs g σ where
  coeff := f
  weighted_summable := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset hf
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hfi
    apply hi
    rw [hfi]
    ring

@[simp] lemma ofFiniteSupport_coeff (g : SmoothRiemannianMetric (I_half n) M)
    (σ : ℝ) (f : DirichletLaplacianEigenIndex g → ℝ)
    (hf : (Function.support f).Finite) :
    (ofFiniteSupport g σ f hf).coeff = f := rfl

open scoped Classical in
def basisVec (g : SmoothRiemannianMetric (I_half n) M) (σ : ℝ)
    (i : DirichletLaplacianEigenIndex g) :
    DirichletHs g σ :=
  ofFiniteSupport g σ
    (fun j => if j = i then (1 : ℝ) else 0)
    (by
      apply Set.Finite.subset (Set.finite_singleton i)
      intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hj
      simpa using hj)

open scoped Classical in
@[simp] lemma basisVec_coeff (g : SmoothRiemannianMetric (I_half n) M) (σ : ℝ)
    (i j : DirichletLaplacianEigenIndex g) :
    (basisVec g σ i).coeff j =
      (if j = i then (1 : ℝ) else 0) := rfl

def finiteSupportSubmodule (g : SmoothRiemannianMetric (I_half n) M) (σ : ℝ) :
    Submodule ℝ (DirichletHs g σ) :=
  (DirichletHs.coordinates (g := g) (σ := σ)).finiteSupport


@[simp] lemma mem_finiteSupportSubmodule
    (T : DirichletHs g σ) :
    T ∈ finiteSupportSubmodule g σ ↔
      (Function.support T.coeff).Finite := Iff.rfl

theorem hasSum_smul_basisVec_of_finite
    (T : DirichletHs g σ)
    (hT : T ∈ finiteSupportSubmodule g σ) :
    T = ∑ i ∈ ((mem_finiteSupportSubmodule T).mp hT).toFinset,
      T.coeff i • basisVec g σ i := by
  classical
  exact (DirichletHs.coordinates (g := g) (σ := σ)).eq_sum_of_finiteSupport
    (b := DirichletHs.basisVec g σ) (DirichletHs.basisVec_coeff g σ) T hT

open scoped Classical in
lemma rescaleEquivL2_smul_basisVec
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    rescaleEquivL2 (g := g) (σ := σ)
        (T.coeff i • basisVec g σ i) =
      lp.single 2 i
        (Real.sqrt (dirichletSobolevWeight i σ) *
          T.coeff i) := by
  exact (DirichletHs.coordinates (g := g) (σ := σ)).rescale_smul_single
    (b := DirichletHs.basisVec g σ) (DirichletHs.basisVec_coeff g σ) (T.coeff i) i

theorem hasSum_smul_basisVec
    (T : DirichletHs g σ) :
    HasSum (fun i : DirichletLaplacianEigenIndex g =>
      T.coeff i • basisVec g σ i) T := by
  classical
  exact (DirichletHs.coordinates (g := g) (σ := σ)).hasSum_smul
    (DirichletHs.norm_sq_eq_tsum) (b := DirichletHs.basisVec g σ)
    (DirichletHs.basisVec_coeff g σ) T

theorem mem_closure_finiteSupportSubmodule
    (T : DirichletHs g σ) :
    T ∈ closure
      (finiteSupportSubmodule g σ :
        Set (DirichletHs g σ)) := by
  classical
  exact (DirichletHs.coordinates (g := g) (σ := σ)).dense_finiteSupport
    (DirichletHs.norm_sq_eq_tsum) (b := DirichletHs.basisVec g σ)
    (DirichletHs.basisVec_coeff g σ) T

end DirichletHs

theorem DirichletHs.finiteSupportSubmodule_topologicalClosure_eq_top
    {g : SmoothRiemannianMetric (I_half n) M} {σ : ℝ} :
    (DirichletHs.finiteSupportSubmodule g σ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact DirichletHs.mem_closure_finiteSupportSubmodule T

theorem DirichletHs.finiteSupportSubmodule_dense
    {g : SmoothRiemannianMetric (I_half n) M} {σ : ℝ} :
    Dense (DirichletHs.finiteSupportSubmodule g σ :
      Set (DirichletHs g σ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact DirichletHs.finiteSupportSubmodule_topologicalClosure_eq_top

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

end
