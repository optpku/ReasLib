/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.CovariantTensor
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Differentiating metric contractions

The derivative slot is placed first. When a trace is taken it must be moved
past the two contracted slots. The rules below handle this movement before
any choice of frame and apply to nested contractions as well as single ones.
-/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {p q n : ℕ} (g : SmoothRiemannianMetric I M)

theorem roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} {s : Nat}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (T : Tensor0SSpace (s + 2) I x) :
    Geometry.Operator.roughLap0STensor (I := I) g T =
      metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) T := by
  ext tail
  rw [Geometry.Operator.roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Idx))
      (metricInverseInBasis_identity_of_orthonormal
        (I := I) g basis horth),
    metricTrace0S2TensorInBasis_apply]

section
variable [T2Space M]

theorem metricNabla0S_realizes (A : Tensor0SField (I := I) (M := M) ∞ p) :
    TotalNabla0SRealizes p (metricCov g) A (metricNabla0S g A) :=
  totalNabla0S_realizes p (metricCov g) A
    (totalNabla0S_regularity p (metricCov g) (metricCov_smooth g) A)

theorem metricNabla0S_domDomCongr (e : Fin p ≃ Fin q)
    (A : Tensor0SField (I := I) (M := M) ∞ p) :
    metricNabla0S g (Tensor0SField.domDomCongr ∞ e A) =
      Tensor0SField.domDomCongr ∞ (frontExtendEquiv e) (metricNabla0S g A) :=
  totalNabla0SRealizes_unique (metricNabla0S_realizes g _)
    (totalNabla0SRealizes_domDomCongr (metricCov g) e A _ (metricNabla0S_realizes g A))

theorem metricNabla0S_product (A : Tensor0SField (I := I) (M := M) ∞ p)
    (B : Tensor0SField (I := I) (M := M) ∞ q) :
    metricNabla0S g (tensor0SFieldProduct ∞ A B) =
      Tensor0SField.domDomCongr ∞ (leibnizLeftEquiv p q)
          (tensor0SFieldProduct ∞ (metricNabla0S g A) B) +
        Tensor0SField.domDomCongr ∞ (leibnizRightEquiv p q)
          (tensor0SFieldProduct ∞ A (metricNabla0S g B)) :=
  totalNabla0SRealizes_unique (metricNabla0S_realizes g _)
    (nabla0S_product_realizes (metricCov g) A B _ _
      (metricNabla0S_realizes g A) (metricNabla0S_realizes g B))

theorem metricNabla0S_trace (A : Tensor0SField (I := I) (M := M) ∞ (q + 2)) :
    metricNabla0S g (metricTraceFirstTwoField g A) =
      metricTraceFirstTwoField g
        (Tensor0SField.domDomCongr ∞ (traceNablaShuffle q) (metricNabla0S g A)) :=
  totalNabla0SRealizes_unique (metricNabla0S_realizes g _)
    (nablaRealizes_metricTraceFirstTwo (metricCov g) g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g)
      A _ (metricNabla0S_realizes g A))

end

/-- Contract the pairs (0, 1) and (2, 3) in that order after reindexing. -/
def metricDoubleTrace (e : Equiv.Perm (Fin (q + 4)))
    (A : Tensor0SField (I := I) (M := M) ∞ (q + 4)) :
    Tensor0SField (I := I) (M := M) ∞ q :=
  metricTraceFirstTwoField g (metricTraceFirstTwoField g (Tensor0SField.domDomCongr ∞ e A))

/-- Move the derivative slot past both pairs of contracted inputs. -/
def doubleTraceNablaPerm (e : Equiv.Perm (Fin (q + 4))) : Equiv.Perm (Fin (q + 5)) :=
  (frontExtendEquiv e).trans ((traceNablaShuffle (q + 2)).trans
    (frontExtendEquiv (frontExtendEquiv (traceNablaShuffle q))))

theorem metricNabla0S_doubleTrace [T2Space M] (e : Equiv.Perm (Fin (q + 4)))
    (A : Tensor0SField (I := I) (M := M) ∞ (q + 4)) :
    metricNabla0S g (metricDoubleTrace g e A) =
      metricDoubleTrace g (doubleTraceNablaPerm e) (metricNabla0S g A) := by
  unfold metricDoubleTrace doubleTraceNablaPerm
  rw [metricNabla0S_trace, metricNabla0S_trace, metricNabla0S_domDomCongr,
    ← metricTraceFirstTwoField_domDomCongr_frontExtendEquiv,
    Tensor0SField.domDomCongr_trans, Tensor0SField.domDomCongr_trans]

variable {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)

include horth

theorem metricTraceFirstTwoField_apply_orthonormal
    (A : Tensor0SField (I := I) (M := M) ∞ (q + 2))
    (tail : Fin q → TangentSpace I x) :
    metricTraceFirstTwoField g A x tail =
      ∑ i : Fin n, A x (metricTraceInput (basis i) (basis i) tail) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal g basis horth
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis
      (fun i j => if i = j then (1 : ℝ) else 0) hinv]
  unfold metricTrace0S2InBasis
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem metricDoubleTrace_apply_orthonormal (e : Equiv.Perm (Fin (q + 4)))
    (A : Tensor0SField (I := I) (M := M) ∞ (q + 4))
    (tail : Fin q → TangentSpace I x) :
    metricDoubleTrace g e A x tail =
      ∑ i : Fin n, ∑ j : Fin n,
        A x (metricTraceInput (basis i) (basis i)
          (metricTraceInput (basis j) (basis j) tail) ∘ e) := by
  rw [metricDoubleTrace, metricTraceFirstTwoField_apply_orthonormal g basis horth,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [metricTraceFirstTwoField_apply_orthonormal g basis horth,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply, Function.comp_def]

end DifferentialGeometry.PDE.RicciFlow
