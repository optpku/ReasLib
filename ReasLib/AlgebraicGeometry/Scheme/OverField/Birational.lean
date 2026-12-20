/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.OpenSubschemes
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField

/-!
# Birational varieties over a field

This file relates birationality of varieties over a field to their function
fields, open subschemes, and birational morphisms from open subschemes.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- An open subscheme of `X` admits a birational morphism to `Y` over the base field. -/
def HasBirationalOpenTo (X Y : SchemeOverField k) : Prop :=
  ∃ U : X.left.Opens,
    ∃ f : Over.mk (U.ι ≫ X.hom) ⟶ Y, IsBirational f.left

end AlgebraicGeometry.SchemeOverField
