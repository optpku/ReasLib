/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Functoriality.Pullback
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

def metricTimeDerivWithin (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    {r : ℕ} {x : M} (A : ℝ → Tensor0SSpace r I x) (t : ℝ) :
    Tensor0SSpace r I x :=
  derivWithin A J t + covariantEndomorphismAction0S (A t) (ricciSharp (g t) x)

theorem metricTimeDerivWithin_eq_of_hasDerivWithinAt
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    {r : ℕ} {x : M} {A : ℝ → Tensor0SSpace r I x}
    {t : ℝ} {A' : Tensor0SSpace r I x}
    (hA : HasDerivWithinAt A A' J t) (hJ : UniqueDiffWithinAt ℝ J t) :
    metricTimeDerivWithin g J A t =
      A' + covariantEndomorphismAction0S (A t) (ricciSharp (g t) x) := by
  exact congrArg
    (fun B : Tensor0SSpace r I x =>
      B + covariantEndomorphismAction0S (A t) (ricciSharp (g t) x))
    (hA.derivWithin hJ)

theorem metricTimeDerivWithin_apply
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    {r : ℕ} {x : M} {A : ℝ → Tensor0SSpace r I x} {t : ℝ}
    (hA : DifferentiableWithinAt ℝ A J t) (hJ : UniqueDiffWithinAt ℝ J t)
    (v : Fin r → TangentSpace I x) :
    metricTimeDerivWithin g J A t v =
      derivWithin (fun s => A s v) J t +
        ∑ i : Fin r, A t (Function.update v i (ricciSharp (g t) x (v i))) := by
  have hev := (tensor0SEvalCLM (I := I) v).hasFDerivAt.comp_hasDerivWithinAt
    t hA.hasDerivWithinAt
  have heq : derivWithin (fun s => A s v) J t = derivWithin A J t v :=
    hev.derivWithin hJ
  rw [metricTimeDerivWithin, Tensor0SSpace.add_apply,
    covariantEndomorphismAction0S_apply, heq]

open Filter
open scoped Topology

/-- Evaluate the metric time derivative through a permutation of the slots.
The comparison field only has to agree locally along a differentiability subset. -/
theorem metricTimeDerivWithin_apply_reindex
    (g : ℝ → SmoothRiemannianMetric I M) {J L : Set ℝ} {r r' : ℕ} {x : M} {t : ℝ}
    {A : ℝ → Tensor0SSpace r I x} {B : ℝ → Tensor0SSpace r' I x}
    (hA : DifferentiableWithinAt ℝ A J t) (hL : UniqueDiffWithinAt ℝ L t)
    (ht : t ∈ L) (hsub : L ⊆ J) (e : Fin r ≃ Fin r')
    (h : ∀ᶠ s in 𝓝[L] t, ∀ v, B s v = A s (v ∘ e))
    (v : Fin r' → TangentSpace I x) :
    metricTimeDerivWithin g J A t (v ∘ e) =
      derivWithin (fun s => B s v) L t +
        ∑ j, B t (Function.update v j (ricciSharp (g t) x (v j))) := by
  have h0 := h.self_of_nhdsWithin ht
  have hev : HasDerivWithinAt (fun s => A s (v ∘ e))
      (derivWithin A J t (v ∘ e)) J t :=
    (tensor0SEvalCLM (I := I) (v ∘ e)).hasFDerivAt.comp_hasDerivWithinAt t
      hA.hasDerivWithinAt
  have hd : HasDerivWithinAt (fun s => B s v) (derivWithin A J t (v ∘ e)) L t :=
    (hev.mono hsub).congr_of_eventuallyEq (h.mono fun _ hs => hs v) (h0 v)
  rw [metricTimeDerivWithin, Tensor0SSpace.add_apply,
    covariantEndomorphismAction0S_apply, hd.derivWithin hL]
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  rw [h0, Function.update_comp_equiv v e (e i) _, Equiv.symm_apply_apply]
  rfl

end DifferentialGeometry.PDE.RicciFlow

end
