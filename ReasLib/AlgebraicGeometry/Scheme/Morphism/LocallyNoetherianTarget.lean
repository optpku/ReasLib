/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OfObjectProperty
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Fppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The property of a scheme morphism whose target is locally Noetherian. -/
def LocallyNoetherianTarget : MorphismProperty Scheme.{u} :=
  MorphismProperty.ofObjectProperty ⊤
    (IsLocallyNoetherian : ObjectProperty Scheme.{u})

namespace LocallyNoetherianTarget

end LocallyNoetherianTarget

end AlgebraicGeometry
