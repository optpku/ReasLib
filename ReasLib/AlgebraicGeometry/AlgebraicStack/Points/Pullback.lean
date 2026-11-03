/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points

/-!
# Points of a 2-fibre product of algebraic stacks

A 2-commutative square of algebraic stacks induces a comparison from points of its apex to
the set-theoretic fibre product of points. For a 2-fibre product square, this comparison is
surjective, though not in general injective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Bicategory

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Points

section

variable {S : Scheme.{u}} {P X Z Y : GroupoidsOver S}

variable {fst : P ⟶ X} {snd : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}

end

end AlgebraicGeometry.AlgebraicStack.Points
