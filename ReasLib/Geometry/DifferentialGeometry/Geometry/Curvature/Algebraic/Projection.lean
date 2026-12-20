/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-! # Orthogonal projection onto curvature tensors commutes with isometric pullback -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A map taking one orthonormal basis to another induces an isometry
on covariant tensors of every rank. -/
theorem Tensor0SBundle.inner0S_compContinuousLinearMap_of_orthonormal
    (g h : SmoothRiemannianMetric I M) {x y : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (c : Module.Basis ι ℝ (TangentSpace I y))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h.inner y (c i) (c j) = if i = j then 1 else 0)
    (L : TangentSpace I y →L[ℝ] TangentSpace I x) (hL : ∀ i, b i = L (c i))
    {s : ℕ} (X Y : Tensor0SSpace s I x) :
    inner0S (I := I) h y s
        (X.compContinuousLinearMap (fun _ : Fin s => L))
        (Y.compContinuousLinearMap (fun _ : Fin s => L)) =
      inner0S (I := I) g x s X Y := by
  have h₀ := metricInverseInBasis_identity_of_orthonormal h c hc
  have h₁ := metricInverseInBasis_identity_of_orthonormal g b hb
  erw [inner0S_identity_eq_sum _ _ s _ h₀, inner0S_identity_eq_sum _ _ s _ h₁]
  simp only [component0S_apply, hL]
  rfl

namespace Geometry.Curvature

/-- Pullback preserves the projection onto algebraic curvature tensors whenever
it preserves the tensor inner product and comes from a map with a left inverse.
The base points and metrics may both change. -/
theorem algebraicCurvatureTensorProjection_comp_of_inner_eq
    (g h : SmoothRiemannianMetric I M) {x y : M}
    (L : TangentSpace I y →L[ℝ] TangentSpace I x)
    (R : TangentSpace I x →L[ℝ] TangentSpace I y)
    (hRL : Function.LeftInverse R L)
    (hinner : ∀ A B : Tensor04At (I := I) (M := M) x,
      inner0S (I := I) h y 4
        (A.compContinuousLinearMap (fun _ : Fin 4 => L))
        (B.compContinuousLinearMap (fun _ : Fin 4 => L)) =
      inner0S (I := I) g x 4 A B)
    (A : Tensor04At (I := I) (M := M) x) :
    (algebraicCurvatureTensorProjection (I := I) h y
      (A.compContinuousLinearMap (fun _ : Fin 4 => L)) : Tensor04At (I := I) (M := M) y) =
    ContinuousMultilinearMap.compContinuousLinearMap
      (algebraicCurvatureTensorProjection (I := I) g x A : Tensor04At (I := I) (M := M) x)
      (fun _ : Fin 4 => L) := by
  let pull : Tensor04At (I := I) (M := M) x → Tensor04At (I := I) (M := M) y :=
    fun B => B.compContinuousLinearMap (fun _ : Fin 4 => L)
  let p := algebraicCurvatureTensorProjection (I := I) g x A
  let q := algebraicCurvatureTensorProjection (I := I) h y (pull A)
  let u : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
    ⟨pull p, compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule (I := I) L p⟩
  have htest (B : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
      inner0S (I := I) h y 4 q B = inner0S (I := I) h y 4 u B := by
    let C : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
      ⟨(B : Tensor04At (I := I) (M := M) y).compContinuousLinearMap (fun _ : Fin 4 => R),
        compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule (I := I) R B⟩
    have hC : pull C = (B : Tensor04At (I := I) (M := M) y) := by
      apply tensor0SSpace_ext 4 y
      intro v
      change (B : Tensor04At (I := I) (M := M) y) (fun i => R (L (v i))) =
        (B : Tensor04At (I := I) (M := M) y) v
      congr 1
      exact funext fun i => hRL (v i)
    refine (algebraicCurvatureTensorProjection_inner h y (pull A) B).trans ?_
    rw [← hC]
    exact (hinner A C).trans ((algebraicCurvatureTensorProjection_inner g x A C).symm.trans
      (hinner p C).symm)
  change (q : Tensor04At (I := I) (M := M) y) = u
  apply sub_eq_zero.mp
  apply ((tensor0SMetricData (I := I) h y 4).inner_self_eq_zero_iff _).mp
  change inner0S (I := I) h y 4 ((q : Tensor04At (I := I) (M := M) y) - u)
    (q - u : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) = 0
  rw [inner0S_sub_left]
  exact sub_eq_zero.mpr (htest (q - u))

end Geometry.Curvature

end DifferentialGeometry
