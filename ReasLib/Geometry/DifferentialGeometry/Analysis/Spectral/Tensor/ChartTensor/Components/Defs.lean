/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.LinearAlgebra.Multilinear.Basis
import ReasLib.Analysis.InnerProductSpace.HilbertSchmidt
import ReasLib.Geometry.Manifold.ContMDiff.Extension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Pushforward
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Resolvent
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.Compactness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Defs
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Analysis.Normed.Operator.Bilinear
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

section NormedComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

abbrev TensorCompIdx (r s : ℕ) : Type _ :=
  (Fin r → Fin (Module.finrank ℝ E)) ×
    (Fin s → Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def dualCoordinateProductMultilinearMap (r : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
    (fun k : Fin r =>
      LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k)))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma dualCovariantCMM_apply (r : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E)) (v : Fin r → E) :
    dualCoordinateProductMultilinearMap (E := E) r Idx v =
      ∏ k : Fin r, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k)) (v k) := by
  classical
  unfold dualCoordinateProductMultilinearMap
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma dualCovariantCMM_apply_basis_tuple (r : ℕ)
    (Idx Jdx : Fin r → Fin (Module.finrank ℝ E)) :
    dualCoordinateProductMultilinearMap (E := E) r Idx
        (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k)) =
      if Idx = Jdx then (1 : ℝ) else 0 := by
  classical
  rw [dualCovariantCMM_apply]
  by_cases hEq : Idx = Jdx
  · subst hEq
    rw [ite_eq_left rfl]
    have hone : ∀ k : Fin r,
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Idx k)) = 1 := by
      intro k
      rw [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_left rfl]
    rw [Finset.prod_congr rfl (fun k _ => hone k)]
    simp
  · rw [ite_eq_right hEq]
    have h_exists : ∃ k : Fin r, Idx k ≠ Jdx k := by
      by_contra h_all
      apply hEq
      funext k
      by_contra hne
      exact h_all ⟨k, hne⟩
    obtain ⟨k₀, hk₀⟩ := h_exists
    have hzero : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k₀)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k₀)) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      exact ite_eq_right hk₀.symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    exact hzero

noncomputable def tensorChartComponentProjection (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    TensorRSModel r s ℝ E →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => E) ℝ
      (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k))).comp
    (ContinuousLinearMap.apply ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
      (dualCoordinateProductMultilinearMap (E := E) r Idx))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorChartComponentProjection_apply (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T : TensorRSModel r s ℝ E) :
    tensorChartComponentProjection (E := E) r s Idx Jdx T =
      T (dualCoordinateProductMultilinearMap (E := E) r Idx)
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k)) := rfl

noncomputable def tensorChartBasisElement (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    TensorRSModel r s ℝ E :=
  ContinuousLinearMap.smulRight
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => E) ℝ
      (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Idx k)))
    (dualCoordinateProductMultilinearMap (E := E) s Jdx)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorChartBasisElement_apply (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (w : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) :
    tensorChartBasisElement (E := E) r s Idx Jdx w =
      w (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Idx k)) •
        dualCoordinateProductMultilinearMap (E := E) s Jdx := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartComponentProjection_basisElement (r s : ℕ)
    (Idx₁ Idx₂ : Fin r → Fin (Module.finrank ℝ E))
    (Jdx₁ Jdx₂ : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentProjection (E := E) r s Idx₁ Jdx₁
        (tensorChartBasisElement (E := E) r s Idx₂ Jdx₂) =
      (if Idx₁ = Idx₂ then (1 : ℝ) else 0) *
        (if Jdx₂ = Jdx₁ then (1 : ℝ) else 0) := by
  classical
  rw [tensorChartComponentProjection_apply, tensorChartBasisElement_apply]
  rw [smul_apply,
    dualCovariantCMM_apply_basis_tuple (E := E) s Jdx₂ Jdx₁,
    dualCovariantCMM_apply_basis_tuple (E := E) r Idx₁ Idx₂,
    smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma cmm_eq_sum_basis_coeffs (s : ℕ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    f = ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          f (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k)) •
            dualCoordinateProductMultilinearMap (E := E) s Jdx := by
  ext v
  rw [sum_apply]
  simp only [smul_apply, dualCovariantCMM_apply, smul_eq_mul]
  refine (f.toMultilinearMap.apply_eq_sum_basis
    (fun _ => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) v).trans ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorRSModel_eq_sum_basis (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    T = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            tensorChartComponentProjection (E := E) r s Idx Jdx T •
              tensorChartBasisElement (E := E) r s Idx Jdx := by
  apply ContinuousLinearMap.ext
  intro w
  conv_lhs => rw [cmm_eq_sum_basis_coeffs r w]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, cmm_eq_sum_basis_coeffs s (T (dualCoordinateProductMultilinearMap r i)),
    Finset.smul_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, tensorChartBasisElement_apply,
    tensorChartComponentProjection_apply, smul_comm]

noncomputable def tensorChartBasisNormConstant (r s : ℕ) : ℝ :=
  ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
    ‖tensorChartBasisElement (E := E) r s p.1 p.2‖

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartBasisNormConstant_nonneg (r s : ℕ) :
    0 ≤ tensorChartBasisNormConstant (E := E) r s :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartBasisElement_norm_le (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ‖tensorChartBasisElement (E := E) r s Idx Jdx‖ ≤
      tensorChartBasisNormConstant (E := E) r s := by
  have h := Finset.single_le_sum (f := fun p : TensorCompIdx (E := E) r s =>
    ‖tensorChartBasisElement (E := E) r s p.1 p.2‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (Idx, Jdx))
  exact h

abbrev MIdxC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) :=
  Fin r → Fin (Module.finrank ℝ E)

/-- Sum of squares of the norms of the coordinate tensors, used for synthesis. -/
noncomputable def tensorChartBasisEnergy (r s : ℕ) : ℝ :=
  ∑ p : TensorCompIdx (E := E) r s, ‖tensorChartBasisElement (E := E) r s p.1 p.2‖ ^ 2

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartBasisEnergy_nonneg (r s : ℕ) :
    0 ≤ tensorChartBasisEnergy (E := E) r s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorRSModel_norm_sq_le_basisEnergy (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    ‖T‖ ^ 2 ≤ tensorChartBasisEnergy (E := E) r s *
      ∑ i : MIdxC E r, ∑ j : MIdxC E s, (tensorChartComponentProjection r s i j T) ^ 2 := by
  let c (p : TensorCompIdx (E := E) r s) := tensorChartComponentProjection r s p.1 p.2 T
  let v (p : TensorCompIdx (E := E) r s) := tensorChartBasisElement (E := E) r s p.1 p.2
  have ht : T = ∑ p, c p • v p := by
    rw [Fintype.sum_prod_type]
    exact tensorRSModel_eq_sum_basis _ _ _
  conv_lhs => rw [ht]
  refine (norm_sum_smul_sq_le c v).trans_eq ?_
  congr 1
  simp only [Fintype.sum_prod_type, c, Real.norm_eq_abs, sq_abs]

noncomputable def tensorTrivProj
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) (x : M) :
    TensorRSModel r s ℝ E :=
  (trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ x
      (S.toSection x)

noncomputable def tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (x : M) : ℝ :=
  tensorChartComponentProjection (E := E) r s Idx Jdx
    (tensorTrivProj (I := I) (M := M) g r s S α x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma tensorChartComponentRaw_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (x : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        (tensorTrivProj (I := I) (M := M) g r s S α x) := rfl

noncomputable def tensorChartComponentPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (x : M) : ℝ :=
  (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
    tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x

end NormedComponents

section EuclideanComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorChartComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  chartPushedRaw (I := I) (M := M) α
    (tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma tensorChartComponent_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx =
      chartPushedRaw (I := I) (M := M) α
        (tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx) := rfl

section RawComponentSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma rs_baseSet_eq_chart_source' (α : M) (r s : ℕ) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x) α).baseSet =
      (chartAt H α).source := by
  change ((trivializationAt (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x) α).baseSet) =
        (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
  rw [Set.inter_self]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_contMDiffOn_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) :
    ContMDiffOn I (𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (tensorTrivProj (I := I) (M := M) g r s S α)
      ((chartAt H α).source) := by
  classical
  have hbase := rs_baseSet_eq_chart_source' (I := I) (M := M) α r s
  have hsmooth_total :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E) x (S.toSection x)) :=
    S.toSection.contMDiff
  have hrewrite := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
    (e := trivializationAt (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) α)).mp hsmooth_total.contMDiffOn
  rw [hbase] at hrewrite
  refine ContMDiffOn.congr hrewrite ?_
  intro x hx
  have hx_base : x ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    rw [hbase]; exact hx
  unfold tensorTrivProj
  change (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ x (S.toSection x) = _
  rw [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hx_base]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorChartComponentRaw_contMDiffOn_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
      ((chartAt H α).source) := by
  classical
  have hsmooth := tensorTrivProj_contMDiffOn_chart_source
    (I := I) (M := M) g r s S α
  have hCLM :
      ContMDiff (𝓘(ℝ, TensorRSModel r s ℝ E)) (𝓘(ℝ, ℝ)) ∞
        (tensorChartComponentProjection (E := E) r s Idx Jdx) :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).contMDiff
  exact hCLM.comp_contMDiffOn hsmooth

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M) (x : M) :
    tensorTrivProj (I := I) (M := M) g r s (S₁ + S₂) α x =
      tensorTrivProj (I := I) (M := M) g r s S₁ α x +
        tensorTrivProj (I := I) (M := M) g r s S₂ α x := by
  unfold tensorTrivProj
  rw [show (S₁ + S₂).toSection x = S₁.toSection x + S₂.toSection x from
    by rw [SmoothCcTensor.toSection_add]; rfl]
  exact ContinuousLinearMap.map_add _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M) (x : M) :
    tensorTrivProj (I := I) (M := M) g r s (c • S) α x =
      c • tensorTrivProj (I := I) (M := M) g r s S α x := by
  unfold tensorTrivProj
  rw [show (c • S).toSection x = c • S.toSection x from
    by rw [SmoothCcTensor.toSection_smul]; rfl]
  exact ContinuousLinearMap.map_smul _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (x : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx x =
      tensorChartComponentRaw (I := I) (M := M) g r s S₁ α Idx Jdx x +
        tensorChartComponentRaw (I := I) (M := M) g r s S₂ α Idx Jdx x := by
  unfold tensorChartComponentRaw
  rw [tensorTrivProj_add (I := I) (M := M) g r s S₁ S₂ α x]
  exact ContinuousLinearMap.map_add _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (x : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s (c • S) α Idx Jdx x =
      c • tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x := by
  unfold tensorChartComponentRaw
  rw [tensorTrivProj_smul (I := I) (M := M) g r s c S α x]
  exact ContinuousLinearMap.map_smul _ _ _

/-- A scalar component with an arbitrary weight in the chosen chart. -/
noncomputable def localizedTensorScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : M → ℝ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    SmoothCcTensor g r s →ₗ[ℝ] M → ℝ where
  toFun S b := χ b * tensorChartComponentRaw g r s S α Idx Jdx b
  map_add' S T := by
    funext b
    rw [Pi.add_apply, tensorChartComponentRaw_add, mul_add]
  map_smul' c S := by
    funext b
    rw [Pi.smul_apply, tensorChartComponentRaw_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

/-- The localized component in Euclidean chart coordinates. -/
noncomputable def localizedTensorChartComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : M → ℝ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    SmoothCcTensor g r s →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  (chartPushedRawLinear I α).comp (localizedTensorScalar g r s α χ Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma localizedTensorChartComponent_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : M → ℝ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (S : SmoothCcTensor g r s) :
    localizedTensorChartComponent g r s α χ Idx Jdx S =
      fun y => chartPushedRaw I α χ y *
        chartPushedRaw I α (tensorChartComponentRaw g r s S α Idx Jdx) y :=
  chartPushedRaw_mul α χ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma localizedTensorScalar_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ (chartAt H α).source)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (S : SmoothCcTensor g r s) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (localizedTensorScalar g r s α χ Idx Jdx S) :=
  (tensorChartComponentRaw_contMDiffOn_chart_source g r s S α Idx Jdx).smul_of_tsupport_subset
    (chartAt H α).open_source hχ hs

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartComponentPou_support_subset_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (tensorChartComponentPou (I := I) (M := M)
        g r s S α Idx Jdx) ⊆
      (chartAt H α).source := by
  exact (tsupport_smul_subset_left (chartAtlasPOU I M α)
    (tensorChartComponentRaw g r s S α Idx Jdx)).trans (chartAtlasPOU_isSubordinate (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentPou_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx) := by
  exact localizedTensorScalar_contMDiff g r s α (chartAtlasPOU I M α).contMDiff
    (chartAtlasPOU_isSubordinate (I := I) (M := M) α) Idx Jdx S

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponentPou_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    HasCompactSupport (tensorChartComponentPou (I := I) (M := M)
      g r s S α Idx Jdx) := by
  exact (isClosed_tsupport _).isCompact

end RawComponentSmoothness

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponent_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (𝓘(ℝ, ℝ)) ∞
      (tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_chartPushedRaw (tensorChartComponentPou_contMDiff g r s S α Idx Jdx)
    (tensorChartComponentPou_support_subset_chart_source g r s S α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponent_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    HasCompactSupport
      (tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) := by
  exact hasCompactSupport_chartPushedRaw
    (tensorChartComponentPou_support_subset_chart_source g r s S α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponent_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponent (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx =
      tensorChartComponent (I := I) (M := M) g r s S₁ α Idx Jdx +
        tensorChartComponent (I := I) (M := M) g r s S₂ α Idx Jdx := by
  exact (localizedTensorChartComponent g r s α (chartAtlasPOU I M α) Idx Jdx).map_add S₁ S₂

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponent_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponent (I := I) (M := M) g r s (c • S) α Idx Jdx =
      c • tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx := by
  exact (localizedTensorChartComponent g r s α (chartAtlasPOU I M α) Idx Jdx).map_smul c S

noncomputable def tensorChartPushedRawModel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    TensorRSModel r s ℝ E := by
  classical
  exact
    if y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α then
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) •
        tensorTrivProj (I := I) (M := M) g r s S α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartPushedRawModel_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    tensorChartPushedRawModel (I := I) (M := M) g r s S α y =
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) •
        tensorTrivProj (I := I) (M := M) g r s S α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  unfold tensorChartPushedRawModel
  exact ite_eq_left hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartPushedRawModel_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    tensorChartPushedRawModel (I := I) (M := M) g r s S α y = 0 := by
  classical
  unfold tensorChartPushedRawModel
  exact ite_eq_right hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartComponent_eq_projection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : MIdxC E r) (j : MIdxC E s) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    tensorChartComponent g r s S α i j y =
      tensorChartComponentProjection r s i j (tensorChartPushedRawModel g r s S α y) := by
  rw [tensorChartComponent_def]
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPushedRaw_apply_of_mem _ _ hy, tensorChartPushedRawModel_apply_of_mem _ _ _ _ _ hy,
      map_smul]
    rfl
  · rw [chartPushedRaw_apply_of_notMem _ _ hy,
      tensorChartPushedRawModel_apply_of_notMem _ _ _ _ _ hy, map_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushedRaw_eq_sum_tensorChartComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    tensorChartPushedRawModel (I := I) (M := M) g r s S α y =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx y •
            tensorChartBasisElement (E := E) r s Idx Jdx := by
  simp_rw [tensorChartComponent_eq_projection]
  exact tensorRSModel_eq_sum_basis _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushedRaw_norm_sq_le_sum_tensorChartComponent_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g r s,
        ∀ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          ‖tensorChartPushedRawModel (I := I) (M := M) g r s S α y‖^2 ≤
            C * ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                  ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                    (tensorChartComponent (I := I) (M := M)
                        g r s S α Idx Jdx y)^2 := by
  refine ⟨tensorChartBasisEnergy (E := E) r s, tensorChartBasisEnergy_nonneg _ _, ?_⟩
  intro S y
  simp_rw [tensorChartComponent_eq_projection]
  exact tensorRSModel_norm_sq_le_basisEnergy _ _ _

end EuclideanComponents

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
