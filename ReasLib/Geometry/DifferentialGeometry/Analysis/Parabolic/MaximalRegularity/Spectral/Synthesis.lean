/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.L2Space.Orthogonal
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Spectral.Plancherel
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
open scoped Classical
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_tensorHsBasisVec {σ : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i‖ =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) := by
  exact (TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).norm_single
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) i (tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ i)

def singleModeCLM {σ : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ℝ →L[ℝ] TensorHs (I := I) (M := M) g r s σ :=
  ContinuousLinearMap.toSpanSingleton ℝ (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem singleModeCLM_apply {σ : ℝ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (c : ℝ) :
    singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i c =
      c • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i := rfl

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
theorem singleModeCLM_coeff {σ : ℝ}
    (i j : TensorEigenIdx (I := I) (M := M) g r s) (c : ℝ) :
    (singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i c).coeff j =
      (if j = i then c else 0) := by
  simp [singleModeCLM_apply, TensorHs.smul_coeff, mul_ite]

variable {σ : ℝ} {T : ℝ}

def singleModeTimeL2 {σ : ℝ}
    {T : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T →L[ℝ] timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  (singleModeCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i).compLpL 2 (timeMeasure T)

omit [NeZero (Module.finrank ℝ E)] in
theorem singleModeTimeL2_coeFn (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    singleModeTimeL2 (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i gf =ᵐ[timeMeasure T]
      fun t => (gf t) • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i := by
  exact Lp.coeFn_smulConst (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) gf

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_singleModeTimeL2
    (i j : TensorEigenIdx (I := I) (M := M) g r s) (gf : timeL2 ℝ T) :
    timeModeCoeff (I := I) (M := M)
        (singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf) j =
      (if j = i then gf else 0) := by
  classical
  change (tensorHsCoeffL (I := I) (M := M) (a := σ) j).compLpL 2 (timeMeasure T)
    (Lp.smulConst (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) gf) = _
  rw [Lp.compLpL_smulConst, tensorHsCoeffL_apply, tensorHsBasisVec_coeff]
  split_ifs <;> simp

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_singleModeTimeL2 (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    ‖singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf‖ =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * ‖gf‖ := by
  exact (Lp.norm_smulConst (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) gf).trans
    (congrArg (· * ‖gf‖) (norm_tensorHsBasisVec (I := I) (M := M) i))

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_singleModeTimeL2_sq (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    ‖singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf‖ ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * ‖gf‖ ^ 2 := by
  rw [norm_singleModeTimeL2, mul_pow,
    Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_tensorHsBasisVec_eq_zero {i j : TensorEigenIdx (I := I) (M := M) g r s}
    (hij : i ≠ j) :
    (inner ℝ (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i)
      (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j) : ℝ) = 0 := by
  classical
  rw [(TensorHs.coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).inner_single_left
    (TensorHs.norm_sq_eq_tsum (I := I) (M := M)) i (tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ i)]
  change _ * (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j).coeff i = 0
  rw [tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ j i, ite_eq_right hij, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_singleModeTimeL2_eq_zero
    {i j : TensorEigenIdx (I := I) (M := M) g r s} (hij : i ≠ j)
    (gf hf : timeL2 ℝ T) :
    (inner ℝ (singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf)
      (singleModeTimeL2 (I := I) (M := M) (σ := σ) j hf) : ℝ) = 0 := by
  exact (Lp.inner_smulConst (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i)
    (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j) gf hf).trans (by
      rw [inner_tensorHsBasisVec_eq_zero (I := I) (M := M) hij, mul_zero])

def singleModeScaledCLM {σ : ℝ}
    {T : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T →L[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
    singleModeTimeL2 (I := I) (M := M) (σ := σ) (T := T) i

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem singleModeScaledCLM_apply
    (i : TensorEigenIdx (I := I) (M := M) g r s) (gf : timeL2 ℝ T) :
    singleModeScaledCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i gf =
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
        singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf := by
  rw [singleModeScaledCLM, smul_apply]

def singleModeIsometry {σ : ℝ}
    {T : ℝ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeL2 ℝ T →ₗᵢ[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  { (singleModeScaledCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i).toLinearMap with
    norm_map' := fun gf => by
      have hsqrt_pos : 0 < Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) :=
        Real.sqrt_pos.mpr (tensorSobolevWeight_pos (I := I) (M := M) i σ)
      have hval : ((singleModeScaledCLM (I := I) (M := M) (g := g) (r := r) (s := s)
            (σ := σ) i).toLinearMap gf) =
            (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
              singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf :=
        singleModeScaledCLM_apply (I := I) (M := M) i gf
      rw [hval, norm_smul, norm_singleModeTimeL2 (I := I) (M := M) i, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos), ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_mul] }

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem singleModeIsometry_apply
    (i : TensorEigenIdx (I := I) (M := M) g r s) (gf : timeL2 ℝ T) :
    singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i gf =
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ •
        singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf :=
  singleModeScaledCLM_apply (I := I) (M := M) i gf

omit [NeZero (Module.finrank ℝ E)] in
theorem orthogonalFamily_singleModeIsometry {σ : ℝ} {T : ℝ} :
    OrthogonalFamily ℝ (fun _ : TensorEigenIdx (I := I) (M := M) g r s => timeL2 ℝ T)
      (fun i => singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s)
        (σ := σ) (T := T) i) := by
  intro i j hij gf hf
  rw [singleModeIsometry_apply, singleModeIsometry_apply, inner_smul_left,
    inner_smul_right, inner_singleModeTimeL2_eq_zero (I := I) (M := M) hij,
    mul_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem singleModeTimeL2_eq_isometry (i : TensorEigenIdx (I := I) (M := M) g r s)
    (gf : timeL2 ℝ T) :
    singleModeTimeL2 (I := I) (M := M) (σ := σ) i gf =
      singleModeIsometry (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ) i
        ((Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ)) • gf) := by
  have hsqrt_pos : 0 < Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) :=
    Real.sqrt_pos.mpr (tensorSobolevWeight_pos (I := I) (M := M) i σ)
  rw [singleModeIsometry_apply, map_smul, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_smul]

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_singleModeTimeL2
    (gFam : TensorEigenIdx (I := I) (M := M) g r s → timeL2 ℝ T)
    (hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
      ‖gFam i‖ ^ 2)) :
    Summable (fun i => singleModeTimeL2 (I := I) (M := M) (σ := σ) i
      (gFam i)) := by
  apply (Lp.summable_smulConst_iff (x := tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)
    (fun _ _ hij => inner_tensorHsBasisVec_eq_zero (I := I) (M := M) hij) gFam).mpr
  refine hsum.congr fun i => ?_
  rw [norm_tensorHsBasisVec (I := I) (M := M), Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]

def timeL2OfModes
    (gFam : TensorEigenIdx (I := I) (M := M) g r s → timeL2 ℝ T) :
    timeL2 (TensorHs (I := I) (M := M) g r s σ) T :=
  ∑' i, singleModeTimeL2 (I := I) (M := M) (σ := σ) i (gFam i)

omit [NeZero (Module.finrank ℝ E)] in
theorem timeL2OfModes_timeModeCoeff
    (gFam : TensorEigenIdx (I := I) (M := M) g r s → timeL2 ℝ T)
    (hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
      ‖gFam i‖ ^ 2))
    (j : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (timeL2OfModes (I := I) (M := M) (σ := σ) gFam) j =
      gFam j := by
  exact Lp.compLpL_tsum_smulConst (x := tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)
    (u := gFam) (summable_singleModeTimeL2 (I := I) (M := M) gFam hsum)
    (tensorHsCoeffL (I := I) (M := M) j) j (fun i => tensorHsBasisVec_coeff (I := I) (M := M) (g := g) (r := r) (s := s) σ i j)

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
