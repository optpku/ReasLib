/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.MixedInteger
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Cutting planes in mixed-integer space

A cutting plane at a mixed-space point is a linear inequality valid on the given set and
strictly violated at the chosen point. This module expresses validity in the coordinate
space obtained by concatenating the two blocks of variables. It relates that inequality
to the sum of the two block dot products and proves that the excluded point lies outside
the set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.2.2.
-/

open scoped Matrix

public section

variable {n p : ℕ}

/- A mixed-space cutting plane consists of a valid flattened inequality and
   strict violation at the selected mixed point. -/
structure isCuttingPlaneAt
    (S : Set (MixedRealPoint n p))
    (xy0 : MixedRealPoint n p)
    (α : Fin n → ℝ)
    (γ : Fin p → ℝ)
    (β : ℝ) : Prop where
  validOnSet : is_valid_inequality ((Fin.appendEquiv n p) '' S) (Fin.append α γ) β
  strictViolation : β < α ⬝ᵥ xy0.1 + γ ⬝ᵥ xy0.2

/-- Build a cutting plane at `xy0` from validity on `S` and strict violation at `xy0`. -/
def isCuttingPlaneAt.ofConditions
    (S : Set (MixedRealPoint n p))
    (xy0 : MixedRealPoint n p)
    (α : Fin n → ℝ)
    (γ : Fin p → ℝ)
    (β : ℝ)
    (hvalid : is_valid_inequality ((Fin.appendEquiv n p) '' S) (Fin.append α γ) β)
    (hcutsOff : β < α ⬝ᵥ xy0.1 + γ ⬝ᵥ xy0.2) :
    isCuttingPlaneAt S xy0 α γ β :=
  ⟨hvalid, hcutsOff⟩

/-- Unfolding `isCuttingPlaneAt` yields flattened validity on `S` together with strict violation
at the chosen mixed point `(x0, y0)`. -/
theorem isCuttingPlaneAt_iff
    (S : Set (MixedRealPoint n p))
    (x0 : Fin n → ℝ)
    (y0 : Fin p → ℝ)
    (α : Fin n → ℝ)
    (γ : Fin p → ℝ)
    (β : ℝ) :
    isCuttingPlaneAt S (x0, y0) α γ β ↔
      is_valid_inequality ((Fin.appendEquiv n p) '' S) (Fin.append α γ) β ∧
        β < α ⬝ᵥ x0 + γ ⬝ᵥ y0 := by
  constructor
  · intro hcut
    exact ⟨hcut.validOnSet, hcut.strictViolation⟩
  · rintro ⟨hvalid, hcutsOff⟩
    exact isCuttingPlaneAt.ofConditions S (x0, y0) α γ β hvalid hcutsOff

/-- A cutting plane at `xy0` is valid on the flattened image of `S`. -/
theorem isCuttingPlaneAt.valid
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p}
    {α : Fin n → ℝ}
    {γ : Fin p → ℝ}
    {β : ℝ}
    (hcut : isCuttingPlaneAt S xy0 α γ β) :
    is_valid_inequality ((Fin.appendEquiv n p) '' S) (Fin.append α γ) β :=
  hcut.validOnSet

/-- A cutting plane at `xy0` is strictly violated by the chosen mixed point. -/
theorem isCuttingPlaneAt.cutsOff
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p}
    {α : Fin n → ℝ}
    {γ : Fin p → ℝ}
    {β : ℝ}
    (hcut : isCuttingPlaneAt S xy0 α γ β) :
    β < α ⬝ᵥ xy0.1 + γ ⬝ᵥ xy0.2 :=
  hcut.strictViolation

/-- A cutting plane at `xy0` excludes `xy0` from the feasible set `S`. -/
theorem isCuttingPlaneAt.not_mem
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p}
    {α : Fin n → ℝ}
    {γ : Fin p → ℝ}
    {β : ℝ}
    (hcut : isCuttingPlaneAt S xy0 α γ β) :
    xy0 ∉ S := by
  intro hxy0
  have hvalidOnSet : ∀ ⦃x : Fin (n + p) → ℝ⦄,
      x ∈ ((Fin.appendEquiv n p) '' S) → (Fin.append α γ) ⬝ᵥ x ≤ β :=
    (is_valid_inequality_iff.mp hcut.validOnSet)
  have hflatValid :
      (Fin.append α γ) ⬝ᵥ (Fin.appendEquiv n p xy0) ≤ β :=
    hvalidOnSet (Set.mem_image_of_mem (Fin.appendEquiv n p) hxy0)
  have hvalid : α ⬝ᵥ xy0.1 + γ ⬝ᵥ xy0.2 ≤ β := by
    simpa [Fin.appendEquiv, dotProduct, Fin.sum_univ_add] using hflatValid
  exact (not_lt_of_ge hvalid) hcut.strictViolation

end
