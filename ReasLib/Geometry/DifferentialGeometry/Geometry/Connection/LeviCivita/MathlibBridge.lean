/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

open Bundle Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Mathlib's Levi-Civita connection for an explicit smooth metric. -/
noncomputable def mathlibLeviCivitaOf (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection I M

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- The original connection agrees pointwise with Mathlib's connection for the same metric. -/
theorem LeviCivita_apply_eq_mathlib
    (g : SmoothRiemannianMetric I M) {Y : (y : M) → TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (LeviCivita (I := I) g).toFun Y x v =
      (CovariantDerivative.leviCivitaConnection I M).toFun Y x v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine CovariantDerivative.IsLeviCivitaConnection.uniqueness I
    (cov := LeviCivita (I := I) g) (cov' := CovariantDerivative.leviCivitaConnection I M)
    ⟨?_, ?_⟩
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)
    hY v
  · rw [CovariantDerivative.isMetricCompatible_iff]
    intro y X V W _ hV hW
    exact (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g).mvfderiv_inner (X y) hV hW
  · funext y
    exact leviCivitaConnectionOfMetric_isTorsionFree (I := I) g y

end DifferentialGeometry.Geometry.Connection
