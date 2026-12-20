/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.OrderZero

/-! # Composition and application of smooth tensor operators

All source ranks use the same pointwise composition. Applying an operator
to a covariant tensor is composition with a tensor of source rank zero.
-/

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


def ccOperatorFieldCompPointwise (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (x : M) :
    TensorRSSpace a c I x :=
  (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x).comp
    (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem ccOperatorFieldCompPointwise_contMDiff (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel a c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel a c ℝ E)
        (E := fun z : M => TensorRSSpace a c I z) x
        (ccOperatorFieldCompPointwise (I := I) (M := M) g a b c Φ W x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel a ℝ E) (V₁ := fun x : M => Tensor0SSpace a I x)
    (F₂ := Tensor0SModel c ℝ E) (V₂ := fun x : M => Tensor0SSpace c I x)
    (φ := fun x => ccOperatorFieldCompPointwise (I := I) (M := M) g a b c Φ W x)
  intro Y
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel c ℝ E)
      (E := fun z : M => Tensor0SSpace c I z) x
      (ccOperatorFieldCompPointwise (I := I) (M := M) g a b c Φ W x (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel c ℝ E)
      (E := fun z : M => Tensor0SSpace c I z) x
      ((show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x) (Y x)))) := by
    funext x; rfl
  rw [heq]
  have hWY : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel b ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel b ℝ E)
        (E := fun z : M => Tensor0SSpace b I z) x
        ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x) (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id) W.toSection.contMDiff Y.contMDiff
  exact ContMDiff.clm_bundle_apply (b := id) Φ.toSection.contMDiff hWY

def ccOperatorFieldComp (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) : SmoothCcTensor g a c where
  toSection :=
    { toFun := fun x : M => ccOperatorFieldCompPointwise (I := I) (M := M) g a b c Φ W x
      contMDiff_toFun := ccOperatorFieldCompPointwise_contMDiff (I := I) (M := M) g a b c Φ W }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] lemma operatorFieldComposition_toSection (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (x : M) :
    (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W).toSection x =
      (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x).comp
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x) := rfl

/-- Action on a covariant tensor, viewed as a map out of the scalar fibre. -/
def operatorFieldApply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) : SmoothCcTensor g 0 s :=
  ccOperatorFieldComp g 0 r s Φ W

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] lemma operatorFieldApplication_toSection (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (x : M) :
    (operatorFieldApply g r s Φ W).toSection x =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_zero_eq_operatorFieldApply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    ccOperatorFieldComp g 0 r s Φ W = operatorFieldApply g r s Φ
      W := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldApplication_assoc (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (C : SmoothCcTensor g a b)
    (W : SmoothCcTensor g 0 a) :
    operatorFieldApply g b c Φ
        (operatorFieldApply g a b C W) =
      operatorFieldApply g a c
        (ccOperatorFieldComp g a b c Φ C) W := rfl

/-- The bilinear operation underlying the algebra of tensor fields. -/
def operatorFieldCompositionLinear (g : SmoothRiemannianMetric I M) (a b c : ℕ) :
    SmoothCcTensor g b c →ₗ[ℝ] SmoothCcTensor g a b →ₗ[ℝ] SmoothCcTensor g a c :=
  LinearMap.mk₂ ℝ (ccOperatorFieldComp g a b c)
    (by
      intro Φ Ψ W
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      exact ContinuousLinearMap.add_comp
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Ψ.toSection x)
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x))
    (by
      intro k Φ W
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      exact ContinuousLinearMap.smul_comp k
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x))
    (by
      intro Φ W V
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      exact ContinuousLinearMap.comp_add
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x)
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from V.toSection x))
    (by
      intro k Φ W
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      exact ContinuousLinearMap.comp_smul
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) k
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W.toSection x))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
section

theorem operatorFieldComposition_add_right (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W₁ W₂ : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c Φ (W₁ + W₂) =
      ccOperatorFieldComp g a b c Φ W₁ + ccOperatorFieldComp g a b c Φ W₂ :=
  map_add (operatorFieldCompositionLinear g a b c Φ) W₁ W₂

theorem operatorFieldApplication_add_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W₁ W₂ : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s Φ (W₁ + W₂) =
      operatorFieldApply g r s Φ W₁ + operatorFieldApply g r s Φ W₂ :=
  operatorFieldComposition_add_right g 0 r s Φ W₁ W₂

theorem operatorFieldComposition_smul_right (g : SmoothRiemannianMetric I M) (a b c : ℕ) (k : ℝ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c Φ (k • W) =
      k • ccOperatorFieldComp g a b c Φ W :=
  map_smul (operatorFieldCompositionLinear g a b c Φ) k W

theorem operatorFieldApplication_smul_right (g : SmoothRiemannianMetric I M) (r s : ℕ) (c : ℝ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s Φ (c • W) =
      c • operatorFieldApply g r s Φ W :=
  operatorFieldComposition_smul_right g 0 r s c Φ W

theorem operatorFieldComposition_zero_right (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ccOperatorFieldComp g a b c Φ (0 : SmoothCcTensor g a b) =
      0 :=
  map_zero (operatorFieldCompositionLinear g a b c Φ)

theorem operatorFieldApplication_zero_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) :
    operatorFieldApply g r s Φ (0 : SmoothCcTensor g 0 r) =
      0 :=
  operatorFieldComposition_zero_right g 0 r s Φ

theorem operatorFieldComposition_neg_right (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c Φ (-W) =
      -ccOperatorFieldComp g a b c Φ W :=
  map_neg (operatorFieldCompositionLinear g a b c Φ) W

theorem operatorFieldApplication_neg_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s Φ (-W) =
      -operatorFieldApply g r s Φ W :=
  operatorFieldComposition_neg_right g 0 r s Φ W

theorem operatorFieldComposition_sub_right (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W₁ W₂ : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c Φ (W₁ - W₂) =
      ccOperatorFieldComp g a b c Φ W₁ - ccOperatorFieldComp g a b c Φ W₂ :=
  map_sub (operatorFieldCompositionLinear g a b c Φ) W₁ W₂

theorem operatorFieldApplication_sub_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W₁ W₂ : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s Φ (W₁ - W₂) =
      operatorFieldApply g r s Φ W₁ - operatorFieldApply g r s Φ W₂ :=
  operatorFieldComposition_sub_right g 0 r s Φ W₁ W₂

theorem operatorFieldComposition_add_left (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c (Φ₁ + Φ₂) W =
      ccOperatorFieldComp g a b c Φ₁ W + ccOperatorFieldComp g a b c Φ₂ W :=
  map_add ((operatorFieldCompositionLinear g a b c).flip W) Φ₁ Φ₂

theorem operatorFieldApplication_add_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s (Φ₁ + Φ₂) W =
      operatorFieldApply g r s Φ₁ W + operatorFieldApply g r s Φ₂ W :=
  operatorFieldComposition_add_left g 0 r s Φ₁ Φ₂ W

theorem operatorFieldComposition_smul_left (g : SmoothRiemannianMetric I M) (a b c : ℕ) (k : ℝ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c (k • Φ) W =
      k • ccOperatorFieldComp g a b c Φ W :=
  map_smul ((operatorFieldCompositionLinear g a b c).flip W) k Φ

theorem operatorFieldApplication_smul_left (g : SmoothRiemannianMetric I M) (r s : ℕ) (c : ℝ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s (c • Φ) W =
      c • operatorFieldApply g r s Φ W :=
  operatorFieldComposition_smul_left g 0 r s c Φ W

theorem operatorFieldComposition_zero_left (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c (0 : SmoothCcTensor g b c) W =
      0 :=
  map_zero ((operatorFieldCompositionLinear g a b c).flip W)

theorem operatorFieldApplication_zero_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s (0 : SmoothCcTensor g r s) W =
      0 :=
  operatorFieldComposition_zero_left g 0 r s W

theorem operatorFieldComposition_neg_left (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c (-Φ) W =
      -ccOperatorFieldComp g a b c Φ W :=
  map_neg ((operatorFieldCompositionLinear g a b c).flip W) Φ

theorem operatorFieldApplication_neg_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s (-Φ) W =
      -operatorFieldApply g r s Φ W :=
  operatorFieldComposition_neg_left g 0 r s Φ W

theorem operatorFieldComposition_sub_left (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp g a b c (Φ₁ - Φ₂) W =
      ccOperatorFieldComp g a b c Φ₁ W - ccOperatorFieldComp g a b c Φ₂ W :=
  map_sub ((operatorFieldCompositionLinear g a b c).flip W) Φ₁ Φ₂

theorem operatorFieldApplication_sub_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    operatorFieldApply g r s (Φ₁ - Φ₂) W =
      operatorFieldApply g r s Φ₁ W - operatorFieldApply g r s Φ₂ W :=
  operatorFieldComposition_sub_left g 0 r s Φ₁ Φ₂ W

end

end Spectral
end Analysis
end DifferentialGeometry

end
