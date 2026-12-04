/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Discontinuous linear functionals

An infinite-dimensional real Hilbert space admits a discontinuous linear
functional and a linear functional with nonclosed kernel. A real linear
functional that is discontinuous at every point has sublevel sets with empty
interior.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapters 2 and 17.
-/

public section

universe u

namespace LinearMap

/-- An infinite-dimensional real Hilbert space admits a discontinuous real linear functional. -/
theorem exists_discontinuous_functional
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H) :
    ∃ f : H →ₗ[ℝ] ℝ, ¬ Continuous f := by
  let b := Module.Basis.ofVectorSpace ℝ H
  have hInfinite : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) :=
    not_finite_iff_infinite.mp fun hFinite =>
      hH (@Module.Basis.finiteDimensional_of_finite ℝ H _ _ _ _ hFinite b)
  let e := @Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ H) hInfinite
  let values : ℕ → ℝ := fun n => ((n : ℝ) + 1) * ‖b (e n)‖
  let g := Function.extend e values (fun _ => 0)
  let f : H →ₗ[ℝ] ℝ := b.constr ℝ g
  refine ⟨f, fun hf => ?_⟩
  obtain ⟨C, _, hC⟩ := SemilinearMapClass.bound_of_continuous f hf
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hvalue : f (b (e n)) = ((n : ℝ) + 1) * ‖b (e n)‖ :=
    (b.constr_basis ℝ g (e n)).trans (e.injective.extend_apply values (fun _ => 0) n)
  have hnorm : 0 < ‖b (e n)‖ := norm_pos_iff.mpr (b.ne_zero (e n))
  have hnat : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcoef : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos hnat zero_lt_one
  have hbound := hC (b (e n))
  rw [hvalue, Real.norm_of_nonneg (mul_nonneg hcoef.le hnorm.le)] at hbound
  exact (not_le_of_gt (hn.trans (lt_add_of_pos_right _ zero_lt_one)))
    (le_of_mul_le_mul_right hbound hnorm)

/-- An infinite-dimensional real Hilbert space admits a real linear functional whose kernel is
not closed, by the closed-kernel criterion for continuity of linear functionals. -/
theorem exists_functional_with_nonclosed_ker
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H) :
    ∃ f : H →ₗ[ℝ] ℝ, ¬ IsClosed (f.ker : Set H) := by
  rcases exists_discontinuous_functional hH with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  exact fun hker ↦ hf ((LinearMap.continuous_iff_isClosed_ker f).mpr hker)

end LinearMap
