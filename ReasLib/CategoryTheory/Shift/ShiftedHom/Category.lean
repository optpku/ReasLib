/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Graded
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The shifted-Hom category

For a preadditive category with integer shifts, `ShiftedHomCategory` wraps the
original objects and defines the total Hom space as the direct sum of maps
`X ⟶ Y⟦n⟧` over all integers `n`. The identity lies in degree zero, and
composing homogeneous maps adds their degrees. Shifting an object uses the
shift of its underlying object.

The construction follows the graded-category construction in the Stacks
Project, [Section 22.25](https://stacks.math.columbia.edu/tag/09P3).
-/

@[expose] public section

open scoped DirectSum

noncomputable section

universe w v u

namespace CategoryTheory

section

variable (C : Type u) [Category.{v} C]

/-- Remark 22.25.7 (09P3): if `C` has shifts by `ℤ`, then `Cᵍʳ` is the category with the same
objects as `C` and total Hom from `X` to `Y` given by `⨁ n : ℤ, ShiftedHom X Y n`. With a
compatible linear structure, these summands define the canonical grading on `Cᵍʳ`. -/
@[stacks 09P3]
structure ShiftedHomCategory where
  /-- The object of the original category underlying a shifted-Hom category object. -/
  obj : C

namespace ShiftedHomCategory

/-- The category whose morphisms are direct sums of shifted morphisms in `C`. -/
scoped notation:max C:max "ᵍʳ" => ShiftedHomCategory C

/-- A shifted-Hom category object coerces to its underlying object. -/
instance instCoe : CoeTC (Cᵍʳ) C where
  coe X := X.obj

/-- Regard an object of `C` as an object of its shifted-Hom category. -/
def of (X : C) : Cᵍʳ :=
  ⟨X⟩

section Basic

open scoped ShiftedHomCategory

variable [Preadditive C] [HasShift C ℤ]

/-- The homogeneous degree-`n` morphisms in `Cᵍʳ`. -/
abbrev shiftedHom (X Y : Cᵍʳ) (n : ℤ) : Type v :=
  ShiftedHom (X : C) (Y : C) n

/-- The total Hom in `Cᵍʳ` is the direct sum of the shifted-Hom groups. -/
@[stacks 09P3]
abbrev homSpace (X Y : Cᵍʳ) :=
  ⨁ n : ℤ, ShiftedHom (X : C) (Y : C) n

/-- The degree-zero identity in `Cᵍʳ`, viewed as a shifted morphism. -/
def idHom (X : Cᵍʳ) : ShiftedHom (X : C) (X : C) (0 : ℤ) :=
  ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (X : C))

/-- The identity morphism in `Cᵍʳ`, concentrated in degree zero. -/
def idSpace (X : Cᵍʳ) : homSpace C X X :=
  DirectSum.of (fun n ↦ shiftedHom C X X n) 0 (idHom C X)

/-- Composition of degree-`n` and degree-`m` shifted morphisms, in degree `n + m`. -/
@[stacks 09P3]
abbrev compHomDegree {X Y Z : Cᵍʳ} {m n : ℤ}
    (g : ShiftedHom (Y : C) (Z : C) m) (f : ShiftedHom (X : C) (Y : C) n) :
    ShiftedHom (X : C) (Z : C) (n + m) :=
  ShiftedHom.comp f g (add_comm m n)

section Composition

variable [shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]

end Composition

/-- The object `X[n]` of `Cᵍʳ`, obtained by shifting its underlying object in `C`. -/
abbrev shiftObj (X : Cᵍʳ) (n : ℤ) : Cᵍʳ :=
  of C ((X : C)⟦n⟧)

section Shift

variable [shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]

end Shift

end Basic

section Linear

open scoped ShiftedHomCategory

variable (R : Type w) [Ring R]
variable [Preadditive C] [Linear R C] [HasShift C ℤ]

section Grading

variable [shift_additive : ∀ n : ℤ, (shiftFunctor C n).Additive]
variable [shift_linear : ∀ n : ℤ, Functor.Linear R (shiftFunctor C n)]

variable (X Y : Cᵍʳ) (n : ℤ)

end Grading

end Linear

end ShiftedHomCategory

end

end CategoryTheory
