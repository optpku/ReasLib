/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Objects
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Modifications of Integral Schemes

This leaf owns the standard property of a proper birational morphism between
integral schemes.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section

variable {X' X : Scheme.{u}}

/-- A modification is a proper birational morphism between integral schemes. -/
class IsModification (f : X' ⟶ X) : Prop extends IsProper f where
  /-- The source of a modification is integral. -/
  isIntegralSource : IsIntegral X'
  /-- The target of a modification is integral. -/
  isIntegralTarget : IsIntegral X
  /-- A modification is birational. -/
  toIsBirational : IsBirational f

attribute [instance] IsModification.isIntegralSource IsModification.isIntegralTarget

end

end AlgebraicGeometry
