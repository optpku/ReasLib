/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure

import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Chvátal inequalities from empty split branches

A split gives a Chvátal inequality when its upper branch is empty on the
original feasible region. The lower split inequality then holds on the convex
hull of the mixed-integer feasible points and is valid as a split inequality.
For an integral normal with an attained maximum, rounding the maximum down
strictly cuts the original polyhedron exactly when the maximum is nonintegral.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.
-/

public section

open scoped Matrix

variable {m n : ℕ}

/-- For the feasible region `P = {x | A x ≤ b}` and a split `s = (π, π₀)`, the inequality
`π x ≤ π₀` is a Chvátal inequality when the upper branch `P ∩ {x | π x ≥ π₀ + 1}` is empty. -/
@[expose] def IsChvatalInequality
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {I : Finset (Fin n)}
    (s : Split I) : Prop :=
  split_branch_upper (primal_feasible_region A b) s.π s.π0 = ∅

/-- The upper split branch is empty exactly when every feasible point has split value
strictly below the upper threshold `π₀ + 1`. -/
theorem isChvatalInequality_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {I : Finset (Fin n)}
    (s : Split I) :
    IsChvatalInequality A b s ↔
      ∀ x : Fin n → ℝ, A *ᵥ x ≤ b → Int.realDotProduct s.π x < (s.π0 : ℝ) + 1 := by
  constructor
  · intro hch x hx
    -- If `x` satisfied the opposite inequality, it would lie in the forbidden upper branch.
    by_contra hlt
    have hupper_empty : split_branch_upper (primal_feasible_region A b) s.π s.π0 = ∅ := by
      simpa [IsChvatalInequality] using hch
    have hx_upper : x ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 := by
      rw [mem_split_branch_upper_iff]
      exact ⟨(mem_primal_feasible_region_iff A b x).mpr hx, not_lt.mp hlt⟩
    have : False := by
      change x ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 at hx_upper
      simp [hupper_empty] at hx_upper
    exact this.elim
  · intro hvalid
    ext x
    constructor
    · intro hx_upper
      rw [mem_split_branch_upper_iff] at hx_upper
      have hx_lt : Int.realDotProduct s.π x < (s.π0 : ℝ) + 1 := by
        exact hvalid x ((mem_primal_feasible_region_iff A b x).mp hx_upper.1)
      exact (not_lt_of_ge hx_upper.2 hx_lt).elim
    · intro hx_empty
      simp at hx_empty

/-- A Chvátal inequality is valid on the convex hull of the feasible points whose coordinates
indexed by `I` are integral. -/
theorem convexHull_mixed_integer_feasible_set_subset_chvatal_halfspace
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (s : Split I)
    (hch : IsChvatalInequality A b s) :
    convexHull ℝ (mixed_integer_feasible_set A b I) ⊆
      {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (s.π0 : ℝ)} := by
  refine convexHull_min ?_
    (by
      simpa only [Int.realDotProduct, dotProductBilin_apply_apply] using
        convex_halfSpace_le
          (dotProductBilin ℝ ℝ (fun j ↦ (s.π j : ℝ))).isLinear (s.π0 : ℝ))
  intro x hx
  rw [mem_mixed_integer_feasible_set_iff] at hx
  have hx_lt := (isChvatalInequality_iff A b s).mp hch x hx.1
  obtain ⟨z, hz⟩ := split_dot_integral_of_integral_coordinates I s hx.2
  have hz_lt_real : (z : ℝ) < (s.π0 : ℝ) + 1 := by
    simpa [hz] using hx_lt
  have hz_lt : z < s.π0 + 1 := by
    exact_mod_cast hz_lt_real
  have hz_le : z ≤ s.π0 := Int.lt_add_one_iff.mp hz_lt
  -- Integrality of `Int.realDotProduct s.π x` converts the strict branch exclusion
  -- into the desired inequality.
  have hz_le_real : (z : ℝ) ≤ (s.π0 : ℝ) := by
    exact_mod_cast hz_le
  simpa [hz] using hz_le_real

/-- A Chvátal inequality is valid on both branches of the same split, which witnesses that
it is a split inequality. -/
theorem isSplitInequality_of_isChvatalInequality
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (s : Split I)
    (hch : IsChvatalInequality A b s) :
    IsSplitInequality A b I (Int.cast ∘ s.π) (s.π0 : ℝ) := by
  refine ⟨s, ?_⟩
  rw [is_valid_inequality_iff]
  intro x hx
  rcases hx with hx_lower | hx_upper
  · rw [mem_split_branch_lower_iff] at hx_lower
    -- On the lower branch the inequality is exactly the defining branch inequality.
    exact hx_lower.2
  · have : False := by
      have hupper_empty : split_branch_upper (primal_feasible_region A b) s.π s.π0 = ∅ := by
        simpa [IsChvatalInequality] using hch
      change x ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 at hx_upper
      simp [hupper_empty] at hx_upper
    exact this.elim

/-- When `δ` is the attained maximum of an integer row `π` over `A x ≤ b`, imposing the cut
`π x ≤ ⌊δ⌋` gives a proper subset of the feasible region exactly when `δ` is nonintegral. -/
theorem chvatal_floor_cut_strict_subset_iff_nonintegral_max
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (π : Fin n → ℤ)
    (δ : ℝ)
    (hδ : IsGreatest (Int.realDotProduct π '' {x : Fin n → ℝ | A *ᵥ x ≤ b}) δ) :
    {x : Fin n → ℝ | A *ᵥ x ≤ b ∧ Int.realDotProduct π x ≤ (Int.floor δ : ℝ)} ⊂
      {x : Fin n → ℝ | A *ᵥ x ≤ b} ↔
      δ ∉ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨xδ, hxδ_mem, hxδ_eq⟩ := hδ.1
  constructor
  · intro hstrict hδ_int
    rcases hδ_int with ⟨z, rfl⟩
    have hsubset_back :
        {x : Fin n → ℝ | A *ᵥ x ≤ b} ⊆
          {x : Fin n → ℝ | A *ᵥ x ≤ b ∧ Int.realDotProduct π x ≤ (Int.floor (z : ℝ) : ℝ)} := by
      intro x hx
      have hx_image : Int.realDotProduct π x ∈ Int.realDotProduct π '' {x : Fin n → ℝ | A *ᵥ x ≤ b} :=
        ⟨x, hx, rfl⟩
      refine ⟨hx, ?_⟩
      simpa using (show Int.realDotProduct π x ≤ (z : ℝ) from hδ.2 hx_image)
    exact hstrict.2 hsubset_back
  · intro hδ_nonint
    refine ⟨?_, ?_⟩
    · intro x hx
      exact hx.1
    · intro hsubset_back
      have hfloor_lt : (Int.floor δ : ℝ) < δ := by
        simpa using (Int.floor_lt_self_iff.2 hδ_nonint)
      have hxδ_cut : xδ ∈ {x : Fin n → ℝ | A *ᵥ x ≤ b ∧ Int.realDotProduct π x ≤ (Int.floor δ : ℝ)} :=
        hsubset_back hxδ_mem
      have : δ ≤ (Int.floor δ : ℝ) := by
        simpa [hxδ_eq] using hxδ_cut.2
      exact (not_le_of_gt hfloor_lt this).elim
