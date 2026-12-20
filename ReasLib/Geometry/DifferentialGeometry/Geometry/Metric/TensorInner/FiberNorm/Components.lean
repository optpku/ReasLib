/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace TensorMetric

open DifferentialGeometry.Tensor0SBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def fiberNormSqComponent
    (g : SmoothRiemannianMetric I M) (b : M) (r s : ℕ)
    (S : TensorRSSpace r s I b)
    (n : ℕ) (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) : ℝ :=
  Tensor0SSpace.eval
    ((S : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
          (fun k => g.inner b (e (K k))))))
    (fun k => e (J k))

lemma fiberNormSqSummand_eq_component_sq
    (g : SmoothRiemannianMetric I M) (b : M) (r s : ℕ)
    (S : TensorRSSpace r s I b)
    (n : ℕ) (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g b r s S n e K J =
      fiberNormSqComponent (I := I) (M := M) g b r s S n e K J ^ 2 := rfl

lemma fiberNormSqComponent_add
    (g : SmoothRiemannianMetric I M) (b : M) (r s : ℕ)
    (S S' : TensorRSSpace r s I b)
    (n : ℕ) (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g b r s (S + S') n e K J =
      fiberNormSqComponent (I := I) (M := M) g b r s S n e K J +
        fiberNormSqComponent (I := I) (M := M) g b r s S' n e K J := by
  unfold fiberNormSqComponent
  rfl

lemma fiberNormSqComponent_smul
    (g : SmoothRiemannianMetric I M) (b : M) (r s : ℕ)
    (c : ℝ) (S : TensorRSSpace r s I b)
    (n : ℕ) (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g b r s (c • S) n e K J =
      c * fiberNormSqComponent (I := I) (M := M) g b r s S n e K J := by
  unfold fiberNormSqComponent
  rfl

lemma fiberNormSqComponent_zero
    (g : SmoothRiemannianMetric I M) (b : M) (r s : ℕ)
    (n : ℕ) (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g b r s
      (0 : TensorRSSpace r s I b) n e K J = 0 := rfl

lemma fiberNormSqComponent_sum
    {ι : Type*} (g : SmoothRiemannianMetric I M) (b : M) (r s : ℕ)
    (t : Finset ι) (F : ι → TensorRSSpace r s I b)
    (n : ℕ) (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g b r s (∑ i ∈ t, F i) n e K J =
      ∑ i ∈ t, fiberNormSqComponent (I := I) (M := M) g b r s (F i) n e K J := by
  classical
  refine Finset.cons_induction ?_ ?_ t
  · simp [fiberNormSqComponent_zero]
  · intro a s' ha ih
    rw [Finset.sum_cons, Finset.sum_cons, fiberNormSqComponent_add, ih]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open scoped RealInnerProductSpace

noncomputable def tensor00Scalar (x : M) :
    Tensor0SSpace 0 I x →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearMap.comp
    (Tensor0SSpace.toModelL (I := I) 0 x)

lemma tensor00Scalar_apply (x : M) (τ : Tensor0SSpace 0 I x)
    (m : Fin 0 → TangentSpace I x) :
    tensor00Scalar (I := I) (M := M) x τ = τ m := by
  unfold tensor00Scalar
  rw [ContinuousLinearMap.comp_apply]
  have h1 : (Tensor0SSpace.toModelL (I := I) 0 x) τ = Tensor0SSpace.toModel τ := rfl
  rw [h1]
  change (continuousMultilinearCurryFin0 ℝ E ℝ) (Tensor0SSpace.toModel τ) = _
  rw [continuousMultilinearCurryFin0_apply]
  change τ (0 : Fin 0 → TangentSpace I x) = τ m
  congr 1
  exact Subsingleton.elim _ _

lemma exists_tangent_orthonormalBasisRS_with_norm_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x)
      (bse : Module.Basis (Fin n) ℝ (TangentSpace I x)),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      (∀ i : Fin n, bse i = e i) ∧
      (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) ∧
      (∀ v : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) v ^ 2 = g.inner x v v) ∧
      (∀ v : TangentSpace I x, v = ∑ i : Fin n, g.inner x (e i) v • e i) ∧
      ∀ S : TensorRSSpace r s I x,
        riemannianFiberNormSq (I := I) (M := M) g r s x S =
          ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
            fiberNormSqSummand (I := I) (M := M) g x r s S n e K J := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank ℝ (TangentSpace I x) with hn_def
  set eob : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ _
    with heob_def
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  refine ⟨n, fun i => eob i, eob.toBasis, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [OrthonormalBasis.coe_toBasis]
  · intro i j
    have horth : Orthonormal ℝ (fun i : Fin n => eob i) := eob.orthonormal
    have hite := (orthonormal_iff_ite (𝕜 := ℝ) (E := TangentSpace I x)).mp horth i j
    rw [← hinner_eq (eob i) (eob j)]
    exact hite
  · intro v
    have hpars : ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) ^ 2 = ‖v‖ ^ 2 :=
      OrthonormalBasis.sum_sq_inner_right eob v
    have hnorm_sq : (‖v‖ : ℝ) ^ 2 = g.inner x v v := by
      have hri : (inner ℝ v v : ℝ) = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      rw [hinner_eq v v] at hri
      exact hri.symm
    calc
      ∑ i : Fin n, g.inner x (eob i) v ^ 2
          = ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [hinner_eq (eob i) v]
      _ = ‖v‖ ^ 2 := hpars
      _ = g.inner x v v := hnorm_sq
  · intro v
    have hrepr : ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) • eob i = v :=
      OrthonormalBasis.sum_repr' eob v
    have hcongr : (∑ i : Fin n, g.inner x (eob i) v • eob i) =
        ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) • eob i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hinner_eq (eob i) v]
    rw [hcongr, hrepr]
  · intro S
    rfl

end TensorMetric
end DifferentialGeometry

end
