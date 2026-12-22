/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Hull
public import ReasLib.NumberTheory.IntegerFamily
public import ReasLib.Optimization.MixedInteger

import ReasLib.LinearAlgebra.PrimitiveIntegerVector
import ReasLib.Optimization.IntegerProgramming.SplitHalfspace

/-!
# The integer hull of a halfspace

For a nonzero integer row `a` and real bound `c`, the convex hull of
the lattice points satisfying `a · x ≤ c` is a single rounded halfspace.
Its normal is obtained by dividing `a` by the gcd of its entries, and its
right-hand side is the floor of `c` divided by that gcd.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.5.1.
-/

public section

open scoped IntegerVectorNotation Matrix

namespace PureIntegerHalfspace

variable {n : ℕ}

/-- The pure-integer one-row halfspace
`{x ∈ ℤ^n | (fun i ↦ (a i : ℝ)) ⬝ᵥ x ≤ c}` attached to the integer row `a` and right-hand side
`c`. -/
@[expose] def set
    (a : Fin n → ℤ)
    (c : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ ℤ^n ∧ (fun i ↦ (a i : ℝ)) ⬝ᵥ x ≤ c}

/-- Membership in `set a c` means belonging to `ℤ^n` and satisfying the defining one-row
inequality. -/
theorem mem_set_iff
    (a : Fin n → ℤ)
    (c : ℝ)
    (x : Fin n → ℝ) :
    x ∈ set a c ↔ x ∈ ℤ^n ∧ (fun i ↦ (a i : ℝ)) ⬝ᵥ x ≤ c := by
  -- Unfolding `set` exposes exactly the conjunction in the statement.
  rfl

/-- The rounded halfspace
`{x ∈ ℝ^n | (fun i ↦ (IntegerFamily.normalizeByGcd a i : ℝ)) ⬝ᵥ x ≤ ⌊c / IntegerFamily.gcd a⌋}`. -/
@[expose] def roundedHalfspace
    (a : Fin n → ℤ)
    (c : ℝ) : Set (Fin n → ℝ) :=
  {x |
    (fun i ↦ (IntegerFamily.normalizeByGcd a i : ℝ)) ⬝ᵥ x ≤
      (Int.floor (c / IntegerFamily.gcd a) : ℝ)}

/-- Membership in `roundedHalfspace a c` means satisfying the normalized rounded inequality. -/
theorem mem_roundedHalfspace_iff
    (a : Fin n → ℤ)
    (c : ℝ)
    (x : Fin n → ℝ) :
    x ∈ roundedHalfspace a c ↔
      (fun i ↦ (IntegerFamily.normalizeByGcd a i : ℝ)) ⬝ᵥ x ≤
        (Int.floor (c / IntegerFamily.gcd a) : ℝ) := by
  -- Unfolding `roundedHalfspace` gives the defining normalized inequality.
  rfl

/-- The gcd-normalized row of a nonzero integer row lies in the embedded integer lattice
after casting its coordinates to real numbers. -/
theorem normalizedCoefficients_mem_integerVectors
    (a : Fin n → ℤ)
    (ha_nonzero : a ≠ 0) :
    (fun i ↦ (IntegerFamily.normalizeByGcd a i : ℝ)) ∈ ℤ^n := by
  -- The normalized coefficient vector is already integer-valued before casting to `ℝ`.
  exact (mem_integerVectors_iff).2 ⟨IntegerFamily.normalizeByGcd a, rfl⟩

/-- For a nonzero integer row `a` and a real bound `c`, the real convex hull of the lattice
points satisfying `a · x ≤ c` is the halfspace with the gcd-normalized row and bound
`⌊c / IntegerFamily.gcd a⌋`. -/
theorem convexHull_eq_roundedHalfspace
    (a : Fin n → ℤ)
    (c : ℝ)
    (ha_nonzero : a ≠ 0) :
    convexHull ℝ (set a c) = roundedHalfspace a c := by
  let g := IntegerFamily.gcd a
  -- The coordinate gcd is positive for a nonzero coefficient row.
  have hg_pos : 0 < g := by
    exact (IntegerFamily.gcd_spec a ha_nonzero).1
  -- Normalizing by the gcd produces a primitive coefficient vector.
  have hprimitive :
      IntegerFamily.gcd (IntegerFamily.normalizeByGcd a) = 1 := by
    exact PrimitiveIntegerVector.gcd_ediv_eq_one a ha_nonzero
  -- The normalized row cannot vanish, or its coordinate gcd would be zero instead of one.
  have hnormalized_nonzero : IntegerFamily.normalizeByGcd a ≠ 0 := by
    intro hzero
    have hzero_gcd := (IntegerFamily.gcd_eq_zero_iff _).2 hzero
    rw [hzero_gcd] at hprimitive
    exact Nat.zero_ne_one hprimitive
  -- The universal pure-integer case is the `I = Finset.univ` split with zero threshold.
  have hs_zero_on_continuous :
      ∀ j ∈ (Finset.univ : Finset (Fin n))ᶜ, IntegerFamily.normalizeByGcd a j = 0 := by
    intro j hj
    simp at hj
  let s : Split Finset.univ :=
    { π := IntegerFamily.normalizeByGcd a
      π0 := 0
      nonzero := hnormalized_nonzero
      zero_on_continuous := hs_zero_on_continuous }
  have hs_primitive : s.IsPrimitive := by
    exact hprimitive
  -- The original row is the gcd times the normalized split row.
  have hscale (x : Fin n → ℝ) :
      (fun i ↦ (a i : ℝ)) ⬝ᵥ x = (g : ℝ) * Int.realDotProduct s.π x := by
    exact split_dot_eq_gcd_mul_ediv a ha_nonzero x
  -- Rewrite the source-facing set as the canonical primitive mixed-integer halfspace.
  have hleft :
      set a c =
        {x : Fin n → ℝ |
          (∀ j ∈ (Finset.univ : Finset (Fin n)), ∃ z : ℤ, x j = (z : ℝ)) ∧
            Int.realDotProduct s.π x ≤ c / g} := by
    ext x
    constructor
    · intro hx
      rcases (mem_set_iff a c x).1 hx with ⟨hx_int, hx_le⟩
      refine ⟨?_, ?_⟩
      · rw [mem_integerVectors_iff_forall] at hx_int
        intro j hj
        rcases hx_int j with ⟨z, hz⟩
        exact ⟨z, hz.symm⟩
      · have hg_real_pos : (0 : ℝ) < g := by
          exact_mod_cast hg_pos
        rw [hscale x] at hx_le
        exact (le_div_iff₀ hg_real_pos).2 (by simpa [mul_comm] using hx_le)
    · intro hx
      rcases hx with ⟨hx_int, hx_le⟩
      refine (mem_set_iff a c x).2 ?_
      refine ⟨?_, ?_⟩
      · rw [mem_integerVectors_iff_forall]
        intro j
        rcases hx_int j (by simp) with ⟨z, hz⟩
        exact ⟨z, hz.symm⟩
      · have hg_real_pos : (0 : ℝ) < g := by
          exact_mod_cast hg_pos
        rw [hscale x]
        have hmul : Int.realDotProduct s.π x * g ≤ c := (le_div_iff₀ hg_real_pos).1 hx_le
        simpa [mul_comm] using hmul
  -- Apply the canonical primitive rounded-halfspace hull theorem and unfold back to the target.
  calc
    convexHull ℝ (set a c)
        = convexHull ℝ {x : Fin n → ℝ |
            (∀ j ∈ (Finset.univ : Finset (Fin n)), ∃ z : ℤ, x j = (z : ℝ)) ∧
              Int.realDotProduct s.π x ≤ c / g} := by
            rw [hleft]
    _ = {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor (c / g) : ℝ)} := by
      exact Split.convexHull_eq_floor_halfspace Finset.univ s (c / g) hs_primitive
    _ = roundedHalfspace a c := by
      rfl

end PureIntegerHalfspace

end
