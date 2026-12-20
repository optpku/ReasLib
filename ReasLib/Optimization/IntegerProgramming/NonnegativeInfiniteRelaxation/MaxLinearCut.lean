/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.NonnegativeInfiniteRelaxation
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A maximum-of-linear-forms cut for the nonnegative infinite model

For the base point `f = (1/4, 1/2)`, the maximum of `4 r₁ + 4 r₂` and
`4 r₁ - 4 r₂` is sublinear. Its shifted unit sublevel set is given by
`x₁ + x₂ ≤ 1` and `x₁ ≤ x₂`. The interior contains no nonnegative
integer point, so the function defines a valid inequality for the
two-dimensional nonnegative infinite model.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped Matrix

namespace NonnegativeInfiniteModel.MaxFourCut

/-- The right-hand side `f = (1/4, 1/2)` from the concrete two-dimensional model. -/
@[expose] noncomputable def f : Fin 2 → ℝ :=
  ![(1 / 4 : ℝ), (1 / 2 : ℝ)]

/-- The concrete right-hand side agrees with its displayed coordinate vector. -/
theorem f_eq :
    f = ![(1 / 4 : ℝ), (1 / 2 : ℝ)] := by
  -- This is the displayed definition.
  rfl

/-- The maximum of the two linear forms in the concrete two-dimensional model. -/
@[expose] def psi : (Fin 2 → ℝ) → ℝ :=
  fun r ↦ max ((4 : ℝ) * r 0 + (4 : ℝ) * r 1) ((4 : ℝ) * r 0 - (4 : ℝ) * r 1)

/-- The value of `psi` is the displayed maximum of two linear forms. -/
theorem psi_apply (r : Fin 2 → ℝ) :
    psi r = max ((4 : ℝ) * r 0 + (4 : ℝ) * r 1)
      ((4 : ℝ) * r 0 - (4 : ℝ) * r 1) := by
  -- This is the unfolded maximum formula.
  rfl

/-- The shifted unit sublevel set for the concrete right-hand side and function. -/
@[expose] def levelSet : Set (Fin 2 → ℝ) :=
  Function.shiftedUnitSublevelSet f psi

/-- The concrete shifted level set is the intersection of the two displayed halfspaces. -/
theorem levelSet_eq :
    levelSet = {x | x 0 + x 1 ≤ 1 ∧ x 0 ≤ x 1} := by
  ext x
  constructor
  · intro hx
    have hx' : psi (x - f) ≤ 1 := (Function.mem_shiftedUnitSublevelSet_iff).1 hx
    rw [psi_apply, max_le_iff] at hx'
    constructor
    · -- The first branch encodes the sum inequality.
      have hsum := hx'.1
      simp [f, Pi.sub_apply] at hsum
      linarith
    · -- The second branch encodes the ordering inequality.
      have hdiff := hx'.2
      simp [f, Pi.sub_apply] at hdiff
      linarith
  · rintro ⟨hxsum, hxorder⟩
    -- Reassemble the two explicit inequalities into the max-form inequality.
    change x ∈ Function.shiftedUnitSublevelSet f psi
    rw [Function.mem_shiftedUnitSublevelSet_iff, psi_apply, max_le_iff]
    constructor
    · simp [f, Pi.sub_apply]
      linarith
    · simp [f, Pi.sub_apply]
      linarith

/-- The concrete maximum of linear forms is sublinear. -/
instance instSublinear : Function.Sublinear psi := by
  refine ⟨?_, ?_⟩
  · intro r s
    -- Bound each branch of the maximum separately at `r + s`.
    rw [psi_apply, psi_apply, psi_apply]
    refine max_le ?_ ?_
    · calc
        (4 : ℝ) * (r + s) 0 + (4 : ℝ) * (r + s) 1 =
            ((4 : ℝ) * r 0 + (4 : ℝ) * r 1) +
              ((4 : ℝ) * s 0 + (4 : ℝ) * s 1) := by
                simp only [Pi.add_apply]
                ring
        _ ≤ psi r + psi s := add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc
        (4 : ℝ) * (r + s) 0 - (4 : ℝ) * (r + s) 1 =
            ((4 : ℝ) * r 0 - (4 : ℝ) * r 1) +
              ((4 : ℝ) * s 0 - (4 : ℝ) * s 1) := by
                simp only [Pi.add_apply]
                ring
        _ ≤ psi r + psi s := add_le_add (le_max_right _ _) (le_max_right _ _)
  · intro r c hc
    -- Positive homogeneity follows by pulling the nonnegative scalar through the maximum.
    rw [psi_apply, psi_apply]
    have hsum :
        (4 : ℝ) * (c • r) 0 + (4 : ℝ) * (c • r) 1 =
          c * ((4 : ℝ) * r 0 + (4 : ℝ) * r 1) := by
      simp [Pi.smul_apply]
      ring
    have hdiff :
        (4 : ℝ) * (c • r) 0 - (4 : ℝ) * (c • r) 1 =
          c * ((4 : ℝ) * r 0 - (4 : ℝ) * r 1) := by
      simp [Pi.smul_apply]
      ring
    rw [hsum, hdiff, ← mul_max_of_nonneg _ _ hc.le]

/-- The concrete shifted level set is `ℤ_+^2`-free. -/
theorem levelSetFree :
    is_nonnegative_integer_free levelSet := by
  rw [is_nonnegative_integer_free_iff]
  intro z hz
  have hz_strict :
      psi ((Nat.cast ∘ z : Fin 2 → ℝ) - f) < 1 :=
    (instSublinear.mem_interior_shiftedUnitSublevelSet_iff (f := f)).1 hz
  rw [psi_apply] at hz_strict
  have hsum :
      (4 : ℝ) * (((Nat.cast ∘ z : Fin 2 → ℝ) - f) 0) +
          (4 : ℝ) * (((Nat.cast ∘ z : Fin 2 → ℝ) - f) 1) < 1 := by
    exact lt_of_le_of_lt (le_max_left _ _) hz_strict
  have hdiff :
      (4 : ℝ) * (((Nat.cast ∘ z : Fin 2 → ℝ) - f) 0) -
          (4 : ℝ) * (((Nat.cast ∘ z : Fin 2 → ℝ) - f) 1) < 1 := by
    exact lt_of_le_of_lt (le_max_right _ _) hz_strict
  have hz0_nonneg : 0 ≤ (z 0 : ℝ) := Nat.cast_nonneg (z 0)
  have hz1_nonneg : 0 ≤ (z 1 : ℝ) := Nat.cast_nonneg (z 1)
  -- The two strict branch inequalities have no nonnegative integer solution.
  simp [f, Pi.sub_apply, Function.comp_apply] at hsum hdiff
  have hsum' : (z 0 : ℝ) + (z 1 : ℝ) < 1 := by linarith
  have hz0_lt : (z 0 : ℝ) < 1 :=
    (le_add_of_nonneg_right hz1_nonneg).trans_lt hsum'
  have hz1_lt : (z 1 : ℝ) < 1 :=
    (le_add_of_nonneg_left hz0_nonneg).trans_lt hsum'
  have hz0_nat : z 0 < 1 := by exact_mod_cast hz0_lt
  have hz1_nat : z 1 < 1 := by exact_mod_cast hz1_lt
  have hz0 : z 0 = 0 := Nat.lt_one_iff.mp hz0_nat
  have hz1 : z 1 = 0 := Nat.lt_one_iff.mp hz1_nat
  norm_num [hz0, hz1] at hdiff

/-- For `q = 2`, `f = (1/4, 1/2)`, and
`ψ(r) = max {4 r₁ + 4 r₂, 4 r₁ - 4 r₂}`, the function `ψ` is valid for the
nonnegative infinite model with balance in `ℤ_+^2`. -/
theorem valid :
    NonnegativeInfiniteModel.validFor f psi := by
  exact NonnegativeInfiniteModel.validOfSublinear f psi instSublinear levelSetFree

end NonnegativeInfiniteModel.MaxFourCut
