/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_mono {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) {τ σ : ℝ} (hτσ : τ ≤ σ) :
    tensorSobolevWeight (I := I) (M := M) i τ ≤
      tensorSobolevWeight (I := I) (M := M) i σ := by
  unfold tensorSobolevWeight
  exact Real.rpow_le_rpow_of_exponent_le
    (one_le_one_add_lambda (I := I) (M := M) i) hτσ

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
lemma weighted_summable_of_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le ?_ ?_ T.weighted_summable
  · intro i
    have hw : 0 ≤ tensorSobolevWeight (I := I) (M := M) i τ :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i τ
    positivity
  · intro i
    have hmono : tensorSobolevWeight (I := I) (M := M) i τ ≤
        tensorSobolevWeight (I := I) (M := M) i σ :=
      tensorSobolevWeight_mono (I := I) (M := M) i hτσ
    exact mul_le_mul_of_nonneg_right hmono (sq_nonneg _)

def inclusionFun {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    TensorHs (I := I) (M := M) g r s τ where
  coeff := T.coeff
  weighted_summable := weighted_summable_of_le (I := I) (M := M) hτσ T

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma inclusionFun_coeff {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    (inclusionFun (I := I) (M := M) hτσ T).coeff = T.coeff := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma inclusionFun_add {τ σ : ℝ} (hτσ : τ ≤ σ)
    (S T : TensorHs (I := I) (M := M) g r s σ) :
    inclusionFun (I := I) (M := M) hτσ (S + T) =
      inclusionFun (I := I) (M := M) hτσ S +
        inclusionFun (I := I) (M := M) hτσ T := by
  ext i
  simp only [inclusionFun_coeff, add_coeff]

omit [NeZero (Module.finrank ℝ E)] in
lemma inclusionFun_smul {τ σ : ℝ} (hτσ : τ ≤ σ) (c : ℝ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    inclusionFun (I := I) (M := M) hτσ (c • T) =
      c • inclusionFun (I := I) (M := M) hτσ T := by
  ext i
  simp only [inclusionFun_coeff, smul_coeff]

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_inclusionFun_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖inclusionFun (I := I) (M := M) hτσ T‖ ≤ ‖T‖ := by
  have h_t_sq : ‖inclusionFun (I := I) (M := M) hτσ T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2 := by
    have h := norm_sq_eq_tsum (I := I) (M := M)
      (inclusionFun (I := I) (M := M) hτσ T)
    rwa [inclusionFun_coeff] at h
  have h_s_sq : ‖T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ * (T.coeff i) ^ 2 :=
    norm_sq_eq_tsum (I := I) (M := M) T
  have h_le_terms : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2 ≤
        tensorSobolevWeight (I := I) (M := M) i σ * (T.coeff i) ^ 2 := by
    intro i
    exact mul_le_mul_of_nonneg_right
      (tensorSobolevWeight_mono (I := I) (M := M) i hτσ) (sq_nonneg _)
  have h_tsum_le :
      ∑' i, tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2 ≤
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
          (T.coeff i) ^ 2 :=
    Summable.tsum_le_tsum h_le_terms
      (weighted_summable_of_le (I := I) (M := M) hτσ T) T.weighted_summable
  have h_sq_le : ‖inclusionFun (I := I) (M := M) hτσ T‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [h_t_sq, h_s_sq]; exact h_tsum_le
  have h1 : 0 ≤ ‖inclusionFun (I := I) (M := M) hτσ T‖ := norm_nonneg _
  have h2 : 0 ≤ ‖T‖ := norm_nonneg T
  nlinarith [h_sq_le, h1, h2]

end TensorHs

def tensorHsInclusion {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {τ σ : ℝ} (hτσ : τ ≤ σ) :
    TensorHs (I := I) (M := M) g r s σ →L[ℝ]
      TensorHs (I := I) (M := M) g r s τ :=
  LinearMap.mkContinuous
    { toFun := TensorHs.inclusionFun (I := I) (M := M) hτσ
      map_add' := TensorHs.inclusionFun_add (I := I) (M := M) hτσ
      map_smul' := fun c T =>
        TensorHs.inclusionFun_smul (I := I) (M := M) hτσ c T }
    1
    (fun T => by
      change ‖TensorHs.inclusionFun (I := I) (M := M) hτσ T‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact TensorHs.norm_inclusionFun_le (I := I) (M := M) hτσ T)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHsInclusion_apply {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T =
      TensorHs.inclusionFun (I := I) (M := M) hτσ T := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsInclusion_coeff {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T).coeff =
      T.coeff := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsInclusion_coeff_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {τ σ : ℝ}
    (hτσ : τ ≤ σ) (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T).coeff i =
      T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_opNorm_le_one {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ) :
    ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_norm_le {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T‖ ≤ ‖T‖ :=
  TensorHs.norm_inclusionFun_le (I := I) (M := M) hτσ T

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_injective {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ) :
    Function.Injective
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ) := by
  intro S T hST
  ext i
  have h := congrArg (fun U => TensorHs.coeff U i) hST
  simpa only [tensorHsInclusion_coeff] using h

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsInclusion_refl {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ} :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (le_refl σ) =
      ContinuousLinearMap.id ℝ
        (TensorHs (I := I) (M := M) g r s σ) := by
  refine ContinuousLinearMap.ext (fun T => ?_)
  refine TensorHs.ext ?_
  funext i
  rw [tensorHsInclusion_coeff_apply, ContinuousLinearMap.id_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_refl_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}
    (T : TensorHs (I := I) (M := M) g r s σ) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (le_refl σ) T = T := by
  ext i
  simp only [tensorHsInclusion_coeff_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_trans {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {ρ τ σ : ℝ} (hρτ : ρ ≤ τ) (hτσ : τ ≤ σ) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (hρτ.trans hτσ) =
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hρτ).comp
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ) := by
  ext T i
  simp only [tensorHsInclusion_coeff_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_trans_apply {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {ρ τ σ : ℝ} (hρτ : ρ ≤ τ) (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (hρτ.trans hτσ) T =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hρτ
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T) := by
  ext i
  simp only [tensorHsInclusion_coeff_apply]

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

def finiteSupportSubmodule (σ : ℝ) :
    Submodule ℝ (TensorHs (I := I) (M := M) g r s σ) :=
  (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).finiteSupport

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma mem_finiteSupportSubmodule {σ : ℝ}
    (T : TensorHs (I := I) (M := M) g r s σ) :
    T ∈ finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s) σ ↔
      (Function.support T.coeff).Finite := Iff.rfl

end TensorHs

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
lemma rescaleEquivL2_smul_basisVec
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    rescaleEquivL2 (I := I) (M := M) (σ := σ)
        (T.coeff i • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) =
      lp.single 2 i
        (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
          T.coeff i) := by
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).rescale_smul_single
    (b := tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ) (tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ) (T.coeff i) i

omit [NeZero (Module.finrank ℝ E)] in
theorem hasSum_smul_basisVec
    (T : TensorHs (I := I) (M := M) g r s σ) :
    HasSum (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      T.coeff i • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) T := by
  classical
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).hasSum_smul
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) (b := tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)
    (tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ) T

omit [NeZero (Module.finrank ℝ E)] in
theorem mem_closure_finiteSupportSubmodule
    (T : TensorHs (I := I) (M := M) g r s σ) :
    T ∈ closure
      (finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s) σ :
        Set (TensorHs (I := I) (M := M) g r s σ)) := by
  classical
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).dense_finiteSupport
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) (b := tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)
    (tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ) T

end TensorHs

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsFiniteSupportSubmodule_topologicalClosure
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ} :
    (TensorHs.finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s)
        σ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact TensorHs.mem_closure_finiteSupportSubmodule (I := I) (M := M) T

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsFiniteSupportSubmodule_dense
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ} :
    Dense (TensorHs.finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s)
      σ :
      Set (TensorHs (I := I) (M := M) g r s σ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact tensorHsFiniteSupportSubmodule_topologicalClosure
    (I := I) (M := M) (g := g) (r := r) (s := s)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHs_dense_finiteSupport {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ} :
    Dense {T : TensorHs (I := I) (M := M) g r s σ |
      (Function.support T.coeff).Finite} :=
  tensorHsFiniteSupportSubmodule_dense (I := I) (M := M) (g := g) (r := r) (s := s)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsBasisVec_span_dense {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ} :
    Dense (Submodule.span ℝ
      (Set.range (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)) :
      Set (TensorHs (I := I) (M := M) g r s σ)) := by
  classical
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).dense_span
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) (b := tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)
    (tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ)

def tensorHsHilbertBasis {g : SmoothRiemannianMetric I M} {r s : ℕ} (σ : ℝ) :
    HilbertBasis (TensorEigenIdx (I := I) (M := M) g r s) ℝ
      (TensorHs (I := I) (M := M) g r s σ) :=
  HilbertBasis.ofRepr
    (TensorHs.rescaleEquivL2 (I := I) (M := M)
      (g := g) (r := r) (s := s) (σ := σ))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsHilbertBasis_repr_apply_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ} (σ : ℝ)
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ((tensorHsHilbertBasis (I := I) (M := M)
        (g := g) (r := r) (s := s) σ).repr T : _ → ℝ) i =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * T.coeff i :=
  rfl

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry

end
