/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Strictly positive real numbers

`PosReal` is the subtype of real numbers greater than zero. It carries
the multiplicative monoid structure and the usual addition, inverse,
and division. Coercion lemmas express these operations in `ℝ`, and
`PosReal.toNNReal` gives the same value as a nonnegative real.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 8.
-/

@[expose] public section

noncomputable section

/-- The type of strictly positive real numbers. -/
abbrev PosReal := Set.Ioi (0 : ℝ)

namespace PosReal

/-- A strictly positive real number regarded as a nonnegative real number. -/
def toNNReal (x : PosReal) : NNReal :=
  ⟨x, x.2.le⟩

-- Preserve interval-shaped instance lookup used by existing source consumers.
instance : One PosReal := ⟨1, by simp⟩

/-- The strictly positive reals form a monoid under ordinary real multiplication, with unit `1`. -/
instance instMonoid : Monoid PosReal :=
  inferInstanceAs (Monoid {x : ℝ // 0 < x})

instance : Add PosReal := ⟨fun x y ↦ ⟨(x : ℝ) + y, by simpa using add_pos x.2 y.2⟩⟩

instance : Inv PosReal := ⟨fun x ↦ ⟨(x : ℝ)⁻¹, by
  change 0 < ((x : ℝ)⁻¹)
  have hx : 0 < x.1 := x.2
  exact inv_pos.mpr hx⟩⟩

instance : Div PosReal := ⟨fun x y ↦ ⟨(x : ℝ) / y, by simpa using div_pos x.2 y.2⟩⟩

/-- Coercing the positive real number `1` to `ℝ` gives `1`. -/
@[simp, norm_cast] theorem coe_one : ((1 : PosReal) : ℝ) = 1 := by
  rfl

/-- Coercion from positive reals to `ℝ` preserves addition. -/
@[simp, norm_cast] theorem coe_add (x y : PosReal) : ((x + y : PosReal) : ℝ) = (x : ℝ) + y := by
  cases x
  cases y
  rfl

/-- Coercion from positive reals to `ℝ` preserves inversion. -/
@[simp, norm_cast] theorem coe_inv (x : PosReal) : ((x⁻¹ : PosReal) : ℝ) = (x : ℝ)⁻¹ := by
  cases x
  rfl

/-- Coercion from positive reals to `ℝ` preserves division. -/
@[simp, norm_cast] theorem coe_div (x y : PosReal) : ((x / y : PosReal) : ℝ) = (x : ℝ) / y := by
  change (x : ℝ) * (y : ℝ)⁻¹ = (x : ℝ) / y
  rw [div_eq_mul_inv]

/-- The underlying real number of a positive real is strictly positive. -/
@[simp] theorem coe_pos (x : PosReal) : 0 < (x : ℝ) := x.2

/-- Converting a positive real to `NNReal` preserves its underlying real value. -/
@[simp] theorem coe_toNNReal (x : PosReal) : ((PosReal.toNNReal x : NNReal) : ℝ) = x := rfl

end PosReal
