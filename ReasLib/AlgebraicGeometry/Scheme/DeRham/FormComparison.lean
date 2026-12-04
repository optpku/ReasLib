/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal

/-!
# Commutative squares for absolute and relative differential forms

`absoluteSquare` expresses the compatibility of a scheme morphism with the
canonical maps to the terminal scheme. For `g : X ⟶ S`,
`absoluteToRelativeSquare` compares the two bases using the identity of `X` and
the terminal map from `S`. These squares give the base diagrams for comparing
absolute and relative forms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

/-- A scheme morphism commutes with the structure morphisms to the terminal scheme. -/
theorem absoluteSquare {X Y : Scheme.{u}} (f : Y ⟶ X) :
    CommSq f (terminal.from Y) (terminal.from X) (𝟙 _) := by
  constructor
  simp

-- The scoped visibility option exports private implementation dependencies needed by the
-- exposed comparison, while keeping these one-use names out of the public mathematical API.

-- Export the private implementation for the exposed comparison while keeping its names private.

/-- The canonical square comparing absolute and relative forms for a scheme over a base. -/
theorem absoluteToRelativeSquare {S X : Scheme.{u}} (g : X ⟶ S) :
    CommSq (𝟙 X) g (terminal.from X) (terminal.from S) := by
  constructor
  simp

end AlgebraicGeometry.Scheme.RelativeDifferentials
