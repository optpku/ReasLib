/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
import Mathlib.Tactic.CrossRefAttribute

/-!
# Function-Field Degrees of Scheme Morphisms

This leaf gives the numerical degree of a morphism of integral schemes once
the associated extension of function fields has been supplied.  It is kept
next to the birational infrastructure because it is the common numerical
input for generic-fibre, birational, and alteration arguments.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The degree of a morphism of integral schemes whose induced extension of
function fields is finite.  The `Algebra` instance is intentionally explicit:
Mathlib owns the function fields, while applications supply the particular
extension induced by the morphism. -/
noncomputable abbrev functionFieldDegree {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [Algebra Y.functionField X.functionField]
    [FiniteDimensional Y.functionField X.functionField] : ℕ :=
  Module.finrank Y.functionField X.functionField

end AlgebraicGeometry.Scheme.Hom
