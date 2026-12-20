/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [T2Space M]

omit [IsManifold I 2 M] [T2Space M] in
theorem normSq0S_prod
    (g : SmoothRiemannianMetric I M) (x : M) {s q : ℕ}
    (A : Tensor0SSpace s I x) (B : Tensor0SSpace q I x) :
    normSq0S (I := I) g x (s + q) (Tensor0SSpace.product A B) =
      normSq0S (I := I) g x s A * normSq0S (I := I) g x q B := by
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (I := I) g x
  have hinv := metricInverseInBasis_of_orthonormal g basis horth
  rw [normSq0S_identity_eq_sum_sq g x (s + q) basis hinv,
    normSq0S_identity_eq_sum_sq g x s basis hinv,
    normSq0S_identity_eq_sum_sq g x q basis hinv,
    Finset.sum_mul_sum, Fintype.sum_fin_append]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  simp only [component0S_apply, Tensor0SSpace.product_apply, Function.comp_def,
    Fin.append_left, Fin.append_right, mul_pow]

omit [IsManifold I 2 M] [T2Space M] in
theorem normSq0S_cast (g : SmoothRiemannianMetric I M) (x : M) {s q : ℕ}
    (h : s = q) (A : Tensor0SSpace s I x) :
    normSq0S (I := I) g x q (cast (congrArg (fun n => Tensor0SSpace n I x) h) A) =
      normSq0S (I := I) g x s A := by
  subst q
  rfl

omit [IsManifold I 2 M] [T2Space M] in
theorem normSq0S_domDomCongr
    (g : SmoothRiemannianMetric I M) (x : M) {s s' : ℕ}
    (e : Fin s ≃ Fin s') (T : Tensor0SSpace s I x) :
    normSq0S (I := I) g x s' (T.domDomCongr e) = normSq0S (I := I) g x s T := by
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (I := I) g x
  have hinv := metricInverseInBasis_of_orthonormal g basis horth
  rw [normSq0S_identity_eq_sum_sq (I := I) g x s' basis hinv,
    normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ ?_
  intro w
  simp only [component0S_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Equiv.coe_refl, Function.comp, id_eq]
  rw [Tensor0SSpace.domDomCongr_apply]

end Tensor0SBundle
end DifferentialGeometry
