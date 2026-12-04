/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Extension by zero along an open immersion

For an open subscheme `U ⊆ X`, the stalks of a sheaf extended by zero are
the original stalks at geometric points of `U` and zero at geometric points
of its complement. This module brings together étale extension by zero,
pullback, and geometric stalks for this setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}}

end AlgebraicGeometry.Scheme
