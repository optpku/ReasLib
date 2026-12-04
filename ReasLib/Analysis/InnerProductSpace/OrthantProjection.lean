/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Optimization.Duality.FeasibleSet
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import ReasLib.Analysis.Order.NonnegativeOrthant

/-!
# Euclidean projection onto the nonnegative orthant

The nearest point in the nonnegative orthant is the coordinatewise positive
part. The scalar inequality for the truncation residual yields the
set-valued projection as a singleton.

For the nonnegative feasible set on `Fin n`, the module gives the corresponding
single-valued projector, proves its continuity, and establishes a projected-step
limit as the step size tends to zero.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
-/

public section

noncomputable section

open WithLp (toLp)
open scoped RealInnerProductSpace

/-- The residual from truncating `x` at zero has nonpositive product with
every displacement from the truncation point to a nonnegative real number. -/
theorem posPart_sub_mul_nonpos_of_nonneg (x y : ℝ) (hy : 0 ≤ y) :
    (x - x⁺) * (y - x⁺) ≤ 0 := by
  by_cases hx : 0 ≤ x
  · rw [posPart_eq_self.2 hx]
    simp
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    rw [posPart_eq_zero.2 hx']
    simpa using mul_nonpos_of_nonpos_of_nonneg hx' hy

section

variable {ι : Type*}

private lemma convex_nonnegativeOrthantImage : Convex ℝ (toLp 2 '' Set.Ici (0 : ι → ℝ)) :=
  (convex_Ici (0 : ι → ℝ)).linear_image ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap)

variable [Fintype ι]

private lemma inner_le_zero_of_mem_nonnegativeOrthant
    (z v : ι → ℝ) (hv : v ∈ Set.Ici (0 : ι → ℝ)) :
    inner ℝ (toLp 2 (z - z⁺)) (toLp 2 (v - z⁺)) ≤ 0 := by
  rw [show inner ℝ (toLp 2 (z - z⁺)) (toLp 2 (v - z⁺)) = (v - z⁺) ⬝ᵥ (z - z⁺) by
    simpa using (EuclideanSpace.inner_toLp_toLp (z - z⁺) (v - z⁺))]
  rw [dotProduct]
  exact Finset.sum_nonpos fun i _ ↦ by
    simpa [mul_comm] using posPart_sub_mul_nonpos_of_nonneg (z i) (v i) (hv i)

/-- The set of nearest points in the nonnegative orthant of a finite real Euclidean product
is the singleton containing the coordinatewise positive part of the input. -/
theorem projection_mapping_nonnegativeOrthantImage_eq_singleton_posPart (z : EuclideanSpace ℝ ι) :
    P[toLp 2 '' Set.Ici (0 : ι → ℝ)] z = {toLp 2 z.ofLp⁺} := by
  have hz : toLp 2 z.ofLp⁺ ∈ toLp 2 '' Set.Ici (0 : ι → ℝ) := by
    refine ⟨z.ofLp⁺, ?_, rfl⟩
    exact posPart_nonneg z.ofLp
  refine
    (projection_mapping_eq_singleton_iff_inner_le_zero _ convex_nonnegativeOrthantImage z
      (u := toLp 2 z.ofLp⁺) hz).2 ?_
  intro y hy
  rcases hy with ⟨v, hv, rfl⟩
  simpa using inner_le_zero_of_mem_nonnegativeOrthant z.ofLp v hv

end

namespace NonnegativeOrthant

/-- The nonnegative orthant in real Euclidean space is nonempty. -/
theorem feasibleSet_nonempty (n : ℕ) :
    (dual_problem_feasible_set n).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_dual_problem_feasible_set]
  intro i
  exact le_rfl

/-- The nonnegative orthant in real Euclidean space is closed and convex. -/
theorem closedConvex_feasibleSet (n : ℕ) :
    Set.ClosedConvex (dual_problem_feasible_set n) := by
  have hset : dual_problem_feasible_set n =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} := by
    ext x
    rw [mem_dual_problem_feasible_set]
    rfl
  rw [Set.closedConvex_iff, hset]
  exact ⟨EuclideanQuadrant.isClosed_nonnegativeOrthant n, EuclideanQuadrant.convex⟩

/-- The Euclidean nearest-point projection onto the nonnegative orthant in dimension `n`. -/
@[expose] def projector (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  Set.closedConvexProjection (dual_problem_feasible_set n) (feasibleSet_nonempty n)
    (closedConvex_feasibleSet n)

/-- The projection of any vector onto the nonnegative orthant belongs to that orthant. -/
theorem projector_mem_feasibleSet (n : ℕ) (f : EuclideanSpace ℝ (Fin n)) :
    projector n f ∈ dual_problem_feasible_set n :=
  Set.closedConvexProjection_mem (dual_problem_feasible_set n) (feasibleSet_nonempty n)
    (closedConvex_feasibleSet n) f

/-- At every vector, the orthant projector is the closed convex Euclidean projection onto
the coordinatewise nonnegative set. -/
theorem projector_eq_proj (n : ℕ) (f : EuclideanSpace ℝ (Fin n)) :
    projector n f =
      Set.closedConvexProjection (dual_problem_feasible_set n) (feasibleSet_nonempty n)
        (closedConvex_feasibleSet n) f := by
  rfl

/-- The orthant projector fixes every vector in the nonnegative orthant. -/
theorem projector_eq_self_of_mem (n : ℕ) {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ dual_problem_feasible_set n) :
    projector n f = f :=
  Set.closedConvexProjection_eq_self_of_mem (dual_problem_feasible_set n)
    (feasibleSet_nonempty n) (closedConvex_feasibleSet n) hf

/-- The Euclidean projector onto the nonnegative orthant is continuous. -/
theorem continuous_projector (n : ℕ) : Continuous (projector n) := by
  unfold projector
  exact EuclideanProjection.continuous_proj
    (dual_problem_feasible_set n) (feasibleSet_nonempty n) (closedConvex_feasibleSet n)

/-- For a feasible point `x` and a fixed direction `d`, the projection of
`x - α • d` tends to `x` as `α` tends to zero through positive steps. -/
theorem tendsto_projector_sub_smul_at_zero
    (n : ℕ) (d : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ dual_problem_feasible_set n) :
    Filter.Tendsto (fun α : ℝ ↦ projector n (x - α • d))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
  have hcont : Continuous (fun α : ℝ ↦ projector n (x - α • d)) :=
    (continuous_projector n).comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hzero : projector n (x - (0 : ℝ) • d) = x := by
    simpa only [zero_smul, sub_zero] using projector_eq_self_of_mem n hx
  have hlim : ContinuousWithinAt (fun α : ℝ ↦ projector n (x - α • d))
      (Set.Ioi 0) 0 := hcont.continuousAt.continuousWithinAt
  simpa only [hzero] using hlim.tendsto

/-- Each coordinate of the Euclidean projection onto the nonnegative orthant is the
maximum of the corresponding input coordinate and zero. -/
theorem projector_apply_eq_max (n : ℕ) (f : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projector n f i = max (f i) 0 := by
  have hset : dual_problem_feasible_set n = toLp 2 '' Set.Ici (0 : Fin n → ℝ) := by
    ext x
    rw [mem_dual_problem_feasible_set]
    constructor
    · intro hx
      refine ⟨x.ofLp, ?_, WithLp.toLp_ofLp 2 x⟩
      exact hx
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hmem : projector n f ∈ P[dual_problem_feasible_set n] f := by
    rw [projector_eq_proj, mem_projection_mapping_iff]
    obtain ⟨hfeasible, hmin⟩ := Set.closedConvexProjection_spec (dual_problem_feasible_set n)
      (feasibleSet_nonempty n) (closedConvex_feasibleSet n) f
    exact ⟨hfeasible, by simpa only [norm_sub_rev f] using hmin⟩
  rw [hset, projection_mapping_nonnegativeOrthantImage_eq_singleton_posPart] at hmem
  rw [Set.mem_singleton_iff.mp hmem]
  rfl

end NonnegativeOrthant
