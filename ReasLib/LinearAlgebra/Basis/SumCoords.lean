/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Kernel of the coordinate-sum functional

In a finite real coordinate space, the vectors whose coordinates sum to zero
are spanned by the differences between the standard basis vectors and one
fixed standard basis vector. When the index type is nonempty, this kernel
has codimension one.
-/

open scoped BigOperators

public section

/-- The coordinate-sum kernel is spanned by the standard basis differences
against a reference coordinate. -/
theorem sum_zero_submodule_eq_span_reference_differences
    (ι : Type*) [Finite ι] (i₀ : ι) :
    LinearMap.ker (Pi.basisFun ℝ ι).sumCoords =
      Submodule.span ℝ (Set.range fun i : ι ↦
        Pi.basisFun ℝ ι i - Pi.basisFun ℝ ι i₀) := by
  classical
  -- The finite sum in the decomposition requires an enumeration of the finite index type.
  let _ : Fintype ι := Fintype.ofFinite ι
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx0 : (Pi.basisFun ℝ ι).sumCoords x = 0 := by
      simpa using hx
    have hdecomp :
        x = ∑ i, x i • (Pi.basisFun ℝ ι i - Pi.basisFun ℝ ι i₀) := by
      -- Coordinatewise, the reference-coordinate correction vanishes because the total sum is zero.
      ext j
      have hcoord : ∑ i, (x i • Pi.basisFun ℝ ι i) j = x j := by
        simpa using congrArg (fun y : ι → ℝ ↦ y j) ((Pi.basisFun ℝ ι).sum_repr x)
      by_cases hj : j = i₀
      · symm
        have hsum : ∑ i, x i = 0 := by
          simpa using hx0
        calc
          (∑ i, x i • (Pi.basisFun ℝ ι i - Pi.basisFun ℝ ι i₀)) j
              = ∑ i, (x i • Pi.basisFun ℝ ι i) j - ∑ i, x i := by
                  rw [hj]
                  simp [Pi.sub_apply, Pi.smul_apply, Pi.basisFun_apply, mul_sub, mul_one,
                    Finset.sum_sub_distrib]
          _ = x j - 0 := by rw [hcoord, hsum]
          _ = x j := by simp
      · symm
        calc
          (∑ i, x i • (Pi.basisFun ℝ ι i - Pi.basisFun ℝ ι i₀)) j
              = ∑ i, (x i • Pi.basisFun ℝ ι i) j := by
                  simp [Pi.sub_apply, Pi.smul_apply, Pi.basisFun_apply, hj]
          _ = x j := hcoord
    -- After the decomposition, each summand belongs to the generating span.
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · -- Each basis difference has coordinate sum zero.
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    change (Pi.basisFun ℝ ι i - Pi.basisFun ℝ ι i₀) ∈
      LinearMap.ker (Pi.basisFun ℝ ι).sumCoords
    simp

/-- The coordinate-sum kernel on `ι → ℝ` has codimension one whenever
`ι` is nonempty. -/
theorem coordinate_sum_ker_finrank
    (ι : Type*) [Fintype ι] [Nonempty ι] :
    Module.finrank ℝ (LinearMap.ker (Pi.basisFun ℝ ι).sumCoords) = Fintype.card ι - 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (Pi.basisFun ℝ ι).sumCoords ≠ 0 := by
    intro hzero
    have hvalue :=
      congrArg (fun f : (ι → ℝ) →ₗ[ℝ] ℝ ↦ f (Pi.basisFun ℝ ι i₀)) hzero
    simp at hvalue
  have hdim :
      Module.finrank ℝ (LinearMap.ker (Pi.basisFun ℝ ι).sumCoords) + 1 =
        Module.finrank ℝ (ι → ℝ) := by
    simpa using
      (Module.Dual.finrank_ker_add_one_of_ne_zero (f := (Pi.basisFun ℝ ι).sumCoords) hne)
  -- Rank-nullity for a nonzero linear functional gives codimension one.
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  omega
