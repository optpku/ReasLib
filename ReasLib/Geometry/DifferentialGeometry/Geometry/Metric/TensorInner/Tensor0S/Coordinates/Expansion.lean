/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.MetricFiberData.Hom
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Algebra.Product

set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem linearMap_trace_eq_sum_inv_inner_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (A : TangentSpace I x →ₗ[Real] TangentSpace I x) :
    LinearMap.trace Real (TangentSpace I x) A =
      ∑ i : Idx, ∑ j : Idx, gInv i j * g.inner x (A (basis i)) (basis j) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace Real basis A]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  exact basis_repr_eq_sum_inv_inner (I := I) g x basis gInv hinv (A (basis i)) i

theorem linearMap_trace_nonneg_of_metric_inner_apply_self_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →ₗ[Real] TangentSpace I x)
    (hA : ∀ v : TangentSpace I x, 0 <= g.inner x (A v) v) :
    0 <= LinearMap.trace Real (TangentSpace I x) A := by
  classical
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  rw [LinearMap.trace_eq_sum_inner A
    (stdOrthonormalBasis Real (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ => by
    have hi := hA (stdOrthonormalBasis Real (TangentSpace I x) i)
    have hinner :
        Inner.inner Real
            (A (stdOrthonormalBasis Real (TangentSpace I x) i))
            (stdOrthonormalBasis Real (TangentSpace I x) i) =
          g.inner x
            (A (stdOrthonormalBasis Real (TangentSpace I x) i))
            (stdOrthonormalBasis Real (TangentSpace I x) i) := by
      change D.inner
          (A (stdOrthonormalBasis Real (TangentSpace I x) i))
          (stdOrthonormalBasis Real (TangentSpace I x) i) =
        g.inner x
          (A (stdOrthonormalBasis Real (TangentSpace I x) i))
          (stdOrthonormalBasis Real (TangentSpace I x) i)
      rfl
    rw [real_inner_comm, hinner]
    exact hi

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_smul_smul
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c d : Real) :
    coordInner0S (I := I) (x := x) s gInv (c • A) (d • B) basis =
      c * d * coordInner0S (I := I) (x := x) s gInv A B basis := by
  classical
  unfold coordInner0S tensor0SComponent
  simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_smul_right
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c : Real) :
    coordInner0S (I := I) (x := x) s gInv A (c • B) basis =
      c * coordInner0S (I := I) (x := x) s gInv A B basis := by
  classical
  unfold coordInner0S tensor0SComponent
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_smul_left
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c : Real) :
    coordInner0S (I := I) (x := x) s gInv (c • A) B basis =
      c * coordInner0S (I := I) (x := x) s gInv A B basis := by
  classical
  unfold coordInner0S tensor0SComponent
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_zero_left
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (B : Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) s gInv 0 B basis = 0 := by
  classical
  unfold coordInner0S tensor0SComponent
  simp

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_add_left
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B C : Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) s gInv (A + B) C basis =
      coordInner0S (I := I) (x := x) s gInv A C basis +
        coordInner0S (I := I) (x := x) s gInv B C basis := by
  classical
  unfold coordInner0S tensor0SComponent
  simp [Finset.sum_add_distrib, mul_add, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_sum_left
    {Idx ι : Type*} [Fintype Idx] [Fintype ι] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A : ι -> Tensor0SSpace s I x) (B : Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c : ι -> Real) :
    coordInner0S (I := I) (x := x) s gInv
        (∑ i : ι, c i • A i) B basis =
      ∑ i : ι, c i *
        coordInner0S (I := I) (x := x) s gInv (A i) B basis := by
  classical
  simpa using
    (show
      coordInner0S (I := I) (x := x) s gInv
          ((Finset.univ : Finset ι).sum fun i : ι => c i • A i) B basis =
        (Finset.univ : Finset ι).sum fun i : ι =>
          c i * coordInner0S (I := I) (x := x) s gInv (A i) B basis from by
        refine Finset.induction_on (Finset.univ : Finset ι) ?base ?step
        · exact coordInner0S_zero_left (I := I) s gInv B basis
        · intro a S ha hS
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change
            coordInner0S (I := I) (x := x) s gInv
                ((c a • A a) + (∑ i ∈ S, c i • A i)) B basis =
              c a * coordInner0S (I := I) (x := x) s gInv (A a) B basis +
                ∑ i ∈ S, c i *
                  coordInner0S (I := I) (x := x) s gInv (A i) B basis
          rw [coordInner0S_add_left (I := I) s gInv (c a • A a)
            (∑ i ∈ S, c i • A i) B basis]
          rw [coordInner0S_smul_left (I := I) s gInv (A a) B basis]
          rw [hS])

omit [FiniteDimensional ℝ E] in
theorem tensor0S_curry_product_one_two
    {x : M}
    (α : Tensor0SSpace 1 I x) (A : Tensor0SSpace 2 I x)
    (X : TangentSpace I x) :
    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
        (Tensor0SSpace.product (r := 1) (s := 2) α A) X) =
      α (fun _ : Fin 1 => X) • A := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  change
    (((continuousMultilinearCurryLeftEquiv Real
        (fun _ : Fin 3 => TangentSpace I x) Real)
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 3 x
          (Tensor0SSpace.product (r := 1) (s := 2) α A)) X) v) =
      α (fun _ : Fin 1 => X) * A v
  rw [continuousMultilinearCurryLeftEquiv_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_apply_apply, Tensor0SSpace.product_apply]
  have hhead :
      (Fin.cons X v ∘ Fin.castAdd 2) = fun _ : Fin 1 => X := by
    funext a
    fin_cases a
    rfl
  have htail :
      (Fin.cons X v ∘ Fin.natAdd 1) = v := by
    funext a
    fin_cases a <;> rfl
  rw [hhead, htail]

end

end Tensor0SBundle
end DifferentialGeometry
