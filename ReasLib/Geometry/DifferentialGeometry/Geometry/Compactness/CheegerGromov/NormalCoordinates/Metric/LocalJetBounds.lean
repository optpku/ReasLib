/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.JetBounds

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open Geometry.Riemannian

open Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.NormalCoordinates
open Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

local instance ljbFormNormedAdd :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance ljbFormNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_forall_le_hasLocalCurvDerivBound_of_curvDerivNorm_eventually
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hjets : ∀ A : Real, 0 < A → ∀ p : Nat, ∃ C : Real, 0 ≤ C ∧
      ∀ᶠ i in Filter.atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (A : Real) (hA : 0 < A) (N : Nat) :
    ∃ C : Nat → Real, (∀ k : Nat, 0 ≤ C k) ∧
      ∀ᶠ i in Filter.atTop,
        ∀ k : Nat, k ≤ N →
          HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint A k (C k) := by
  classical
  choose C hC hCbound using fun k : Nat => hjets A hA k
  refine ⟨C, hC, ?_⟩
  have hsta : ∀ᶠ i in Filter.atTop,
      ∀ k ∈ Finset.range (N + 1),
        HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint A k (C k) := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact hCbound k
  refine hsta.mono fun i hi k hk => hi k ?_
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
theorem exists_eventually_intrinsicFrameMetric_iteratedFDeriv_norm_le_of_curvDerivNorm_eventually
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ i : Nat,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hjets : ∀ A : Real, 0 < A → ∀ p : Nat, ∃ C : Real, 0 ≤ C ∧
      ∀ᶠ i in Filter.atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (A : Real) (hA : 0 < A) (n : Nat) {U : Real} (hUA : U ≤ A) :
    ∃ Cb : Real, 0 ≤ Cb ∧
      ∀ᶠ i in Filter.atTop,
        letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
        letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
        letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        letI : IsManifold I 1 (X.obj i).M :=
          IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
        letI : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        letI : T2Space (X.obj i).M := (X.obj i).t2
        letI : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
        letI : RiemannianBundle (fun x : (X.obj i).M => TangentSpace I x) :=
          (X.obj i).riemBundle (I := I)
        letI : (x : (X.obj i).M) → InnerProductSpace Real (TangentSpace I x) :=
          (X.obj i).riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun x : (X.obj i).M => TangentSpace I x) :=
          (X.obj i).riemBundle_cont (I := I)
        letI : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
        letI : CompleteSpace (X.obj i).M :=
          MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
        letI : ConnectedSpace (X.obj i).M := hconn i
        let hEnorm : ∀ (x : (X.obj i).M) (v : TangentSpace I x),
            ‖v‖ₑ = ENNReal.ofReal
              (Real.sqrt ((X.obj i).metric.inner x v v)) := by
          intro x v
          with_unfolding_all
            exact
              Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
                (I := I) (X.obj i).metric x v
        ∀ z : E, ‖z‖ ≤ U →
          ContDiffAt Real ∞
            (intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm
              (X.obj i).basepoint) z →
          ‖iteratedFDeriv Real n
            (intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm
              (X.obj i).basepoint) z‖ ≤ Cb := by
  classical
  obtain ⟨C, hC, hsta⟩ :=
    exists_forall_le_hasLocalCurvDerivBound_of_curvDerivNorm_eventually
      (I := I) X hjets A hA (n + 1)
  refine ⟨ContinuousMultilinearMap.polarConst n *
      (2 * (2 ^ n * jacobiJetBound C U 1 n ^ 2)), ?_, ?_⟩
  · exact mul_nonneg (ContinuousMultilinearMap.polarConst_nonneg n)
      (mul_nonneg (by norm_num)
        (mul_nonneg (pow_nonneg (by norm_num) n) (sq_nonneg _)))
  · refine hsta.mono fun i hi => ?_
    let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
    let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
    let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
    let _ : IsManifold I 1 (X.obj i).M :=
      IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
    let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
    let _ : T2Space (X.obj i).M := (X.obj i).t2
    let _ : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
    let _ : RiemannianBundle (fun x : (X.obj i).M => TangentSpace I x) :=
      (X.obj i).riemBundle (I := I)
    let _ : (x : (X.obj i).M) → InnerProductSpace Real (TangentSpace I x) :=
      (X.obj i).riemInner (I := I)
    let _ : IsContinuousRiemannianBundle E
        (fun x : (X.obj i).M => TangentSpace I x) :=
      (X.obj i).riemBundle_cont (I := I)
    let _ : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
    let _ : CompleteSpace (X.obj i).M :=
      MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
    let _ : ConnectedSpace (X.obj i).M := hconn i
    intro hEnorm z hz hcd
    exact intrinsic_frame_metric_iterated_fderiv_norm_le_local_order (I := I)
      (X.obj i) (hcomplete.complete i) (hconn i) (X.obj i).basepoint
      (n + 1) C hC (fun k hk => hi k hk) z n U hUA hz
      (le_refl (n + 1)) hcd
end CheegerGromovCompactness
end DifferentialGeometry
