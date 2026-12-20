/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Hs.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Hs.Inclusion


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace ScalarHs

variable {g : SmoothRiemannianMetric I M} {σ : ℝ}

def ofFiniteSupport (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (f : EigenIdx (I := I) (M := M) g → ℝ)
    (hf : (Function.support f).Finite) :
    ScalarHs (I := I) (M := M) g σ where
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

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ofFiniteSupport_coeff (g : SmoothRiemannianMetric I M)
    (σ : ℝ) (f : EigenIdx (I := I) (M := M) g → ℝ)
    (hf : (Function.support f).Finite) :
    (ofFiniteSupport (I := I) (M := M) g σ f hf).coeff = f := rfl

open scoped Classical in
def basisVec (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (i : EigenIdx (I := I) (M := M) g) :
    ScalarHs (I := I) (M := M) g σ :=
  ofFiniteSupport (I := I) (M := M) g σ
    (fun j => if j = i then (1 : ℝ) else 0)
    (by
      apply Set.Finite.subset (Set.finite_singleton i)
      intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hj
      simpa using hj)

open scoped Classical in
omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma basisVec_coeff (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (i j : EigenIdx (I := I) (M := M) g) :
    (basisVec (I := I) (M := M) g σ i).coeff j =
      (if j = i then (1 : ℝ) else 0) := rfl

def finiteSupportSubmodule (g : SmoothRiemannianMetric I M) (σ : ℝ) :
    Submodule ℝ (ScalarHs (I := I) (M := M) g σ) :=
  (ScalarHs.coordinates (I := I) (M := M) (g := g) (σ := σ)).finiteSupport

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma mem_finiteSupportSubmodule
    (T : ScalarHs (I := I) (M := M) g σ) :
    T ∈ finiteSupportSubmodule (I := I) (M := M) g σ ↔
      (Function.support T.coeff).Finite := Iff.rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasSum_smul_basisVec_of_finite
    (T : ScalarHs (I := I) (M := M) g σ)
    (hT : T ∈ finiteSupportSubmodule (I := I) (M := M) g σ) :
    T = ∑ i ∈ ((mem_finiteSupportSubmodule (I := I) (M := M) T).mp hT).toFinset,
      T.coeff i • basisVec (I := I) (M := M) g σ i := by
  classical
  exact (ScalarHs.coordinates (I := I) (M := M) (g := g) (σ := σ)).eq_sum_of_finiteSupport
    (b := ScalarHs.basisVec (I := I) (M := M) g σ) (ScalarHs.basisVec_coeff (I := I) (M := M) g σ) T hT

open scoped Classical in
omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma rescaleEquivL2_smul_basisVec
    (T : ScalarHs (I := I) (M := M) g σ)
    (i : EigenIdx (I := I) (M := M) g) :
    rescaleEquivL2 (I := I) (M := M) (g := g) (σ := σ)
        (T.coeff i • basisVec (I := I) (M := M) g σ i) =
      lp.single 2 i
        (Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) *
          T.coeff i) := by
  exact (ScalarHs.coordinates (I := I) (M := M) (g := g) (σ := σ)).rescale_smul_single
    (b := ScalarHs.basisVec (I := I) (M := M) g σ) (ScalarHs.basisVec_coeff (I := I) (M := M) g σ) (T.coeff i) i

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasSum_smul_basisVec
    (T : ScalarHs (I := I) (M := M) g σ) :
    HasSum (fun i : EigenIdx (I := I) (M := M) g =>
      T.coeff i • basisVec (I := I) (M := M) g σ i) T := by
  classical
  exact (ScalarHs.coordinates (I := I) (M := M) (g := g) (σ := σ)).hasSum_smul
    (ScalarHs.norm_sq_eq_tsum (I := I) (M := M)) (b := ScalarHs.basisVec (I := I) (M := M) g σ)
    (ScalarHs.basisVec_coeff (I := I) (M := M) g σ) T

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mem_closure_finiteSupportSubmodule
    (T : ScalarHs (I := I) (M := M) g σ) :
    T ∈ closure
      (finiteSupportSubmodule (I := I) (M := M) g σ :
        Set (ScalarHs (I := I) (M := M) g σ)) := by
  classical
  exact (ScalarHs.coordinates (I := I) (M := M) (g := g) (σ := σ)).dense_finiteSupport
    (ScalarHs.norm_sq_eq_tsum (I := I) (M := M)) (b := ScalarHs.basisVec (I := I) (M := M) g σ)
    (ScalarHs.basisVec_coeff (I := I) (M := M) g σ) T

end ScalarHs

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ScalarHs.finiteSupportSubmodule_topologicalClosure_eq_top
    {g : SmoothRiemannianMetric I M} {σ : ℝ} :
    (ScalarHs.finiteSupportSubmodule (I := I) (M := M)
        g σ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact ScalarHs.mem_closure_finiteSupportSubmodule (I := I) (M := M) T

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ScalarHs.finiteSupportSubmodule_dense
    {g : SmoothRiemannianMetric I M} {σ : ℝ} :
    Dense (ScalarHs.finiteSupportSubmodule (I := I) (M := M) g σ :
      Set (ScalarHs (I := I) (M := M) g σ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact ScalarHs.finiteSupportSubmodule_topologicalClosure_eq_top
    (I := I) (M := M)

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

end
