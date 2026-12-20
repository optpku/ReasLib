/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Topology.MetricSpace.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import ReasLib.Analysis.InnerProductSpace.Orthogonal
import ReasLib.Analysis.InnerProductSpace.Orthonormal

/-!
# Orthogonal projection onto subspaces

For a submodule admitting orthogonal projection, the projected point is
characterized by membership in the submodule and a residual in its
orthogonal complement. It is the unique best approximation. The distance
to either submodule is the norm of the component projected onto the other.
A finite orthonormal basis gives a pointwise expansion of the ambient projection.

Finite-dimensional submodules of a real Hilbert space are Chebyshev.
For the span of a finite real orthonormal family, the projection is the
sum of the family vectors weighted by their inner products with the
input. The squared distance to the span is the squared norm of the
input minus the sum of the squared coefficients.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
-/

public section

namespace Submodule

open scoped BigOperators InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A point is the orthogonal projection of `x` onto `K` exactly when it belongs to `K`
and the residual belongs to the orthogonal complement of `K`. -/
theorem starProjection_eq_iff_mem_and_sub_mem_orthogonal
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) {p : E} :
    K.starProjection x = p ↔ p ∈ K ∧ x - p ∈ Kᗮ := by
  constructor
  · intro hp
    rw [← hp]
    exact ⟨K.starProjection_apply_mem x, K.sub_starProjection_mem_orthogonal x⟩
  · rintro ⟨hp, horth⟩
    exact K.eq_starProjection_of_mem_orthogonal hp horth

/-- In a real inner product space, the squared norm of the orthogonal projection of `x`
onto `K` equals the inner product of the projected point with `x`. -/
theorem norm_sq_orthogonalProjectionOnto_eq_real_inner_starProjection
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Submodule ℝ F) [K.HasOrthogonalProjection] (x : F) :
    ‖K.orthogonalProjectionOnto x‖ ^ 2 = ⟪K.starProjection x, x⟫_ℝ := by
  simpa using (K.re_inner_starProjection_eq_normSq x).symm

/-- The distance from `x` to a submodule admitting orthogonal projection equals the norm
of the residual `x - K.starProjection x`. -/
theorem infDist_eq_norm_sub_starProjection
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    Metric.infDist x (K : Set E) = ‖x - K.starProjection x‖ := by
  rw [Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]
  exact (Submodule.starProjection_minimal (U := K) x).symm

/-- The distance from `x` to a submodule admitting orthogonal projection equals the norm
of the projection of `x` onto its orthogonal complement. -/
theorem infDist_eq_norm_orthogonalProjectionOnto_orthogonal
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    Metric.infDist x (K : Set E) = ‖Kᗮ.orthogonalProjectionOnto x‖ := by
  rw [infDist_eq_norm_sub_starProjection, K.orthogonalProjectionOnto_orthogonal]
  rfl

/-- The distance from `x` to the orthogonal complement of a submodule admitting orthogonal
projection equals the norm of the projection of `x` onto the submodule itself. -/
theorem infDist_orthogonal_eq_norm_orthogonalProjectionOnto
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    Metric.infDist x (Kᗮ : Set E) = ‖K.orthogonalProjectionOnto x‖ := by
  calc
    Metric.infDist x (Kᗮ : Set E) = ‖Kᗮᗮ.orthogonalProjectionOnto x‖ :=
      Kᗮ.infDist_eq_norm_orthogonalProjectionOnto_orthogonal x
    _ = ‖K.orthogonalProjectionOnto x‖ := by
      change ‖Kᗮᗮ.starProjection x‖ = ‖K.starProjection x‖
      simp only [K.orthogonal_orthogonal]

/-- For a submodule admitting orthogonal projection, `p` is a best approximation to `x`
exactly when `p` is the orthogonal projection of `x` onto the submodule. -/
theorem isBestApproximation_iff_eq_starProjection
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) {p : E} :
    IsBestApproximation x (K : Set E) p ↔ p = K.starProjection x := by
  rw [isBestApproximation_iff_mem_and_dist_eq_infDist, eq_comm (a := p),
    K.starProjection_eq_iff_mem_and_sub_mem_orthogonal]
  refine and_congr_right fun hp ↦ ?_
  simp only [Metric.infDist_eq_iInf, dist_eq_norm, K.mem_orthogonal']
  exact K.norm_eq_iInf_iff_inner_eq_zero (u := x) (v := p) hp

/-- Every finite-dimensional submodule of a real Hilbert space is Chebyshev. For each
ambient point, its orthogonal projection onto the submodule is the unique best approximation. -/
theorem isChebyshev_of_finiteDimensional
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (C : Submodule ℝ F) [FiniteDimensional ℝ C] : IsChebyshev (C : Set F) := by
  intro x
  refine ⟨C.starProjection x, (C.isBestApproximation_iff_eq_starProjection x).2 rfl, ?_⟩
  intro p hp
  exact (C.isBestApproximation_iff_eq_starProjection x).1 hp

section

variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

/-- The ambient orthogonal projection of `x` onto `U` is the sum of the finite orthonormal
basis vectors weighted by their inner products with `x`. -/
theorem starProjection_apply_eq_sum (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.starProjection x =
      ∑ i : ι, inner 𝕜 (b i : E) x • (b i : E) := by
  rw [Submodule.starProjection_apply]
  simpa [map_sum] using congrArg Subtype.val (b.orthogonalProjectionOnto_apply_eq_sum x)

end

end Submodule

section RealFiniteFamily

open scoped BigOperators InnerProductSpace

variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The span of any finite family in a real Hilbert space is a Chebyshev set. -/
theorem Submodule.isChebyshev_span_range [CompleteSpace H] (e : I → H) :
    IsChebyshev (Submodule.span ℝ (Set.range e) : Set H) := by
  exact @Submodule.isChebyshev_of_finiteDimensional H _ _ _ (Submodule.span ℝ (Set.range e))
    (FiniteDimensional.span_of_finite ℝ (Set.finite_range e))

namespace Orthonormal

private theorem sum_inner_mem_span_and_sub_mem_orthogonal
    (e : I → H) (he : Orthonormal ℝ e) (x : H) :
    (∑ i : I, ⟪x, e i⟫_ℝ • e i) ∈ Submodule.span ℝ (Set.range e) ∧
      x - ∑ i : I, ⟪x, e i⟫_ℝ • e i ∈ (Submodule.span ℝ (Set.range e))ᗮ := by
  constructor
  · exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i ↦ ⟪x, e i⟫_ℝ, rfl⟩
  · -- Orthonormality recovers the coordinate at each generator.
    apply Submodule.mem_orthogonal_span_iff.mpr
    rintro _ ⟨i, rfl⟩
    rw [inner_sub_right, he.inner_right_fintype, real_inner_comm (x := x) (y := e i), sub_self]

/-- The orthogonal-coordinate sum is a best approximation to `x` in the span of a finite
real orthonormal family. -/
theorem sum_inner_isBestApproximation_span (e : I → H) (he : Orthonormal ℝ e) (x : H) :
    IsBestApproximation x (Submodule.span ℝ (Set.range e) : Set H)
      (∑ i : I, ⟪x, e i⟫_ℝ • e i) := by
  obtain ⟨hmem, horth⟩ := sum_inner_mem_span_and_sub_mem_orthogonal e he x
  rw [isBestApproximation_iff_mem_and_dist_eq_infDist]
  refine ⟨hmem, ?_⟩
  rw [Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]
  exact ((Submodule.span ℝ (Set.range e)).norm_eq_iInf_iff_inner_eq_zero hmem).2
    (((Submodule.span ℝ (Set.range e)).mem_orthogonal' _).1 horth)

/-- In a real Hilbert space, the Chebyshev projection onto the span of a finite
orthonormal family is the orthogonal-coordinate sum. -/
theorem projectionPoint_span_eq_sum_inner [CompleteSpace H]
    (e : I → H) (he : Orthonormal ℝ e) (x : H) :
    _root_.projectionPoint (Submodule.span ℝ (Set.range e) : Set H)
      (Submodule.isChebyshev_span_range e) x = ∑ i : I, ⟪x, e i⟫_ℝ • e i := by
  -- The orthogonal-coordinate sum is the unique best approximation in the Chebyshev span.
  exact (eq_projectionPoint_of_isBestApproximation _
    (Submodule.isChebyshev_span_range e) (sum_inner_isBestApproximation_span e he x)).symm

/-- The distance from `x` to the span of a finite real orthonormal family is the square
root of the Pythagorean remainder. -/
theorem infDist_span_eq_sqrt_sub_sum_inner_sq (e : I → H) (he : Orthonormal ℝ e) (x : H) :
    Metric.infDist x (Submodule.span ℝ (Set.range e) : Set H) =
      Real.sqrt (‖x‖ ^ 2 - ∑ i : I, |⟪x, e i⟫_ℝ| ^ 2) := by
  let V : Set H := Submodule.span ℝ (Set.range e)
  let p : H := ∑ i : I, ⟪x, e i⟫_ℝ • e i
  have hp : dist x p = Metric.infDist x V := (sum_inner_isBestApproximation_span e he x).2
  -- At the orthogonal coordinates, the coefficient error vanishes.
  have hsq : dist x p ^ 2 = ‖x‖ ^ 2 - ∑ i : I, |⟪x, e i⟫_ℝ| ^ 2 := by
    simpa [p, dist_eq_norm] using norm_sub_sum_smul_sq e he x (fun i ↦ ⟪x, e i⟫_ℝ)
  calc
    Metric.infDist x V = Real.sqrt ((Metric.infDist x V) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    _ = Real.sqrt (‖x‖ ^ 2 - ∑ i : I, |⟪x, e i⟫_ℝ| ^ 2) := by rw [← hp, hsq]

end Orthonormal

end RealFiniteFamily
