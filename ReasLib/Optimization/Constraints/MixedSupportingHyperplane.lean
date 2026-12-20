/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Rat.Cast.CharZero
public import ReasLib.Optimization.MixedInteger

/-!
# Rational supporting hyperplanes in mixed space

A rational supporting hyperplane is defined by a valid rational linear inequality on
the two blocks of real coordinates. The normal must be nonzero, the hyperplane is the
full equality level set, and at least one point of the supported set attains equality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

namespace MixedRealPoint

/-- The level set `c · x + d · y = δ` in `ℝ^n × ℝ^p` for rational coefficients and bound. -/
@[expose] def rationalHyperplane
    {n p : ℕ} (c : Fin n → ℚ) (d : Fin p → ℚ) (δ : ℚ) : Set (MixedRealPoint n p) :=
  {xy | mixed_linear_objective (fun i ↦ (c i : ℝ)) (fun j ↦ (d j : ℝ)) xy = (δ : ℝ)}

/-- Membership in the rational level set is equivalent to the mixed objective equaling the bound. -/
theorem mem_rationalHyperplane_iff
    {n p : ℕ} {c : Fin n → ℚ} {d : Fin p → ℚ} {δ : ℚ} {xy : MixedRealPoint n p} :
    xy ∈ rationalHyperplane c d δ ↔
      mixed_linear_objective (fun i ↦ (c i : ℝ)) (fun j ↦ (d j : ℝ)) xy = (δ : ℝ) :=
  Iff.rfl

/-- The rational inequality `c · x + d · y ≤ δ` is valid for `P` when it holds on all points of
`P`. -/
@[expose] def IsValidRationalInequality
    {n p : ℕ} (P : Set (MixedRealPoint n p)) (c : Fin n → ℚ) (d : Fin p → ℚ) (δ : ℚ) : Prop :=
  ∀ ⦃xy : MixedRealPoint n p⦄,
    xy ∈ P →
      mixed_linear_objective (fun i ↦ (c i : ℝ)) (fun j ↦ (d j : ℝ)) xy ≤ (δ : ℝ)

/-- Validity is equivalent to the mixed objective being bounded above by `δ` at every point of
`P`. -/
theorem isValidRationalInequality_iff
    {n p : ℕ} {P : Set (MixedRealPoint n p)} {c : Fin n → ℚ} {d : Fin p → ℚ} {δ : ℚ} :
    IsValidRationalInequality P c d δ ↔
      ∀ ⦃xy : MixedRealPoint n p⦄, xy ∈ P →
        mixed_linear_objective (fun i ↦ (c i : ℝ)) (fun j ↦ (d j : ℝ)) xy ≤ (δ : ℝ) :=
  Iff.rfl

/-- A rational supporting hyperplane of `P` is the full equality level set of a valid rational
inequality with nonzero normal and nonempty contact with `P`. -/
@[expose] def IsRationalSupportingHyperplane
    {n p : ℕ} (P H : Set (MixedRealPoint n p)) : Prop :=
  ∃ c : Fin n → ℚ, ∃ d : Fin p → ℚ, ∃ δ : ℚ,
    (c ≠ 0 ∨ d ≠ 0) ∧
      IsValidRationalInequality P c d δ ∧
      (P ∩ rationalHyperplane c d δ).Nonempty ∧
      H = rationalHyperplane c d δ

/-- Rational support is equivalent to the existence of a nonzero rational normal and a rational
bound defining a valid inequality, with `H` its full level set and `P ∩ H` nonempty. -/
theorem isRationalSupportingHyperplane_iff
    {n p : ℕ} {P H : Set (MixedRealPoint n p)} :
    IsRationalSupportingHyperplane P H ↔
      ∃ c : Fin n → ℚ, ∃ d : Fin p → ℚ, ∃ δ : ℚ,
        (c ≠ 0 ∨ d ≠ 0) ∧
          IsValidRationalInequality P c d δ ∧
          (P ∩ rationalHyperplane c d δ).Nonempty ∧
          H = rationalHyperplane c d δ :=
  Iff.rfl

end MixedRealPoint
