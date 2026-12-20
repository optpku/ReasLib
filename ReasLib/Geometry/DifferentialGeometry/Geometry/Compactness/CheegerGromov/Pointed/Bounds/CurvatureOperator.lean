/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.CovariantDerivative.Variation.CurvatureDerivative
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Tower

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [eAdd : NormedAddCommGroup E] [nE : NormedSpace Real E]
  [fdE : FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [boundarylessI : I.Boundaryless]

namespace HasCurvDerivBound

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [CompleteSpace E] in
theorem curv_op_n_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {k : Nat} {C : Real} (hP : HasCurvDerivBound (I := I) P k C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (x : P.M) (v : Fin (k + 3) -> TangentSpace I x),
      let R := curvOpN (I := I) P.metric k x v
      Real.sqrt (P.metric.inner x R R) <=
        C * ∏ a : Fin (k + 3),
          Real.sqrt (P.metric.inner x (v a) (v a)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : T2Space P.M := P.t2
  intro x
  exact curvOpN_apply_le (k := k) P.metric x (hP x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem curvature_along_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {C : Real} (hP : HasCurvDerivBound (I := I) P 0 C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (γ : Real -> P.M)
      (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real),
      let R :=
        Geometry.Riemannian.Variation.curvAlong (I := I)
          P.metric γ X Y Z t
      Real.sqrt (P.metric.inner (γ t) R R) <=
        C * Real.sqrt (P.metric.inner (γ t) (X t) (X t)) *
          Real.sqrt (P.metric.inner (γ t) (Y t) (Y t)) *
          Real.sqrt (P.metric.inner (γ t) (Z t) (Z t)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro γ X Y Z t
  simpa only [Geometry.Riemannian.Variation.curvAlong] using
    (HasCurvDerivBound.riemann_op_le (I := I) P hP
      (γ t) (X t) (Y t) (Z t))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem curvature_derivative_along_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {C : Real} (hP : HasCurvDerivBound (I := I) P 1 C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (γ : Real -> P.M)
      (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real),
      ContMDiff 𝓘(Real, Real) I ∞ γ ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (γ s) (X s) : TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (γ s) (Y s) : TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (γ s) (Z s) : TangentBundle I P.M)) ->
      let R :=
        Geometry.Riemannian.Variation.curvDerivAlong (I := I)
          P.metric γ X Y Z t
      let D :=
        (mfderiv 𝓘(Real, Real) I γ t : Real →L[Real] TangentSpace I (γ t))
          (1 : Real)
      Real.sqrt (P.metric.inner (γ t) R R) <=
        C * Real.sqrt (P.metric.inner (γ t) D D) *
          Real.sqrt (P.metric.inner (γ t) (X t) (X t)) *
          Real.sqrt (P.metric.inner (γ t) (Y t) (Y t)) *
          Real.sqrt (P.metric.inner (γ t) (Z t) (Z t)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro γ X Y Z t hγ hX hY hZ
  rw [Geometry.Riemannian.Variation.curvDeriv_eq_nabla
    (I := I) P.metric γ X Y Z t hγ hX hY hZ]
  exact HasCurvDerivBound.nabla_riemann_op_le (I := I) P hP
    (γ t)
    ((mfderiv 𝓘(Real, Real) I γ t :
      Real →L[Real] TangentSpace I (γ t)) (1 : Real))
    (X t) (Y t) (Z t)

end HasCurvDerivBound


section Local

open Geometry.Riemannian

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasLocalCurvDerivBound
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M) (A : Real)
    (k : Nat) (C : Real) : Prop :=
  letI : TopologicalSpace X.M := X.topology
  letI : ChartedSpace H X.M := X.charted
  letI : IsManifold I ∞ X.M := X.smooth
  letI : SigmaCompactSpace X.M := X.sigmaCompact
  letI : T2Space X.M := X.t2
  ∀ x : X.M, riemannianEDistOf (I := I) X.metric p x ≤ ENNReal.ofReal A →
    curvDerivNorm (I := I) k X.metric x ≤ C

structure LocalBoundedGeometryOn
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M) (A : Real) where
  C : Nat → Real
  nonneg : ∀ k : Nat, 0 ≤ C k
  bound : ∀ k : Nat, HasLocalCurvDerivBound (I := I) X p A k (C k)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
def LocalBoundedGeometryOn.ofBoundedGeometry
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hX : BoundedGeometry (I := I) X) (p : X.M) (A : Real) :
    LocalBoundedGeometryOn (I := I) X p A where
  C := hX.C
  nonneg := hX.nonneg
  bound k := by
    intro x _
    exact hX.bound k x

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem HasCurvDerivBound.apply_le_local
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : X.M) {k : Nat} {C A : Real}
    (hX : HasLocalCurvDerivBound (I := I) X p A k C) :
    letI : TopologicalSpace X.M := X.topology
    letI : ChartedSpace H X.M := X.charted
    letI : IsManifold I ∞ X.M := X.smooth
    letI : SigmaCompactSpace X.M := X.sigmaCompact
    letI : T2Space X.M := X.t2
    ∀ (x : X.M)
      (_ : riemannianEDistOf (I := I) X.metric p x ≤ ENNReal.ofReal A)
      (v : Fin (k + 4) -> TangentSpace I x),
      |curvCovDeriv (I := I) (M := X.M) X.metric k x v| <=
        C * ∏ a : Fin (k + 4),
          Real.sqrt (X.metric.inner x (v a) (v a)) := by
  let : TopologicalSpace X.M := X.topology
  let : ChartedSpace H X.M := X.charted
  let : IsManifold I ∞ X.M := X.smooth
  let : T2Space X.M := X.t2
  intro x hx v
  exact (curv_apply_le X.metric k x v).trans
    (mul_le_mul_of_nonneg_right (hX x hx) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))

omit [NeZero (Module.finrank ℝ E)] in
theorem HasCurvDerivBound.riemann_op_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) {C A : Real}
    (hP : HasLocalCurvDerivBound (I := I) P p A 0 C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (x : P.M)
      (_ : riemannianEDistOf (I := I) P.metric p x ≤ ENNReal.ofReal A)
      (X Y Z : TangentSpace I x),
      let R :=
        DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita
            (I := I) P.metric) x X Y Z
      Real.sqrt (P.metric.inner x R R) <=
        C * Real.sqrt (P.metric.inner x X X) *
          Real.sqrt (P.metric.inner x Y Y) *
          Real.sqrt (P.metric.inner x Z Z) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : T2Space P.M := P.t2
  intro x hx
  exact riemannOp_apply_le_of_curvDerivNorm_le P.metric x (hP x hx)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem HasCurvDerivBound.curv_op_n_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) {k : Nat} {C A : Real}
    (hP : HasLocalCurvDerivBound (I := I) P p A k C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (x : P.M)
      (_ : riemannianEDistOf (I := I) P.metric p x ≤ ENNReal.ofReal A)
      (v : Fin (k + 3) -> TangentSpace I x),
      let R := curvOpN (I := I) P.metric k x v
      Real.sqrt (P.metric.inner x R R) <=
        C * ∏ a : Fin (k + 3),
          Real.sqrt (P.metric.inner x (v a) (v a)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : T2Space P.M := P.t2
  intro x hx
  exact curvOpN_apply_le (k := k) P.metric x (hP x hx)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasCurvDerivBound.curvature_along_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) {C A : Real}
    (hP : HasLocalCurvDerivBound (I := I) P p A 0 C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (γ : Real -> P.M)
      (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
      (_ : riemannianEDistOf (I := I) P.metric p (γ t) ≤ ENNReal.ofReal A),
      let R :=
        Geometry.Riemannian.Variation.curvAlong (I := I)
          P.metric γ X Y Z t
      Real.sqrt (P.metric.inner (γ t) R R) <=
        C * Real.sqrt (P.metric.inner (γ t) (X t) (X t)) *
          Real.sqrt (P.metric.inner (γ t) (Y t) (Y t)) *
          Real.sqrt (P.metric.inner (γ t) (Z t) (Z t)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro γ X Y Z t ht
  simpa only [Geometry.Riemannian.Variation.curvAlong] using
    (HasCurvDerivBound.riemann_op_le_local (I := I) P p hP
      (γ t) ht (X t) (Y t) (Z t))


end Local

end CheegerGromovCompactness
end DifferentialGeometry
