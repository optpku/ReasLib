/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.DerivedCategory.SmallHom

@[expose] public section

/-!
# Small Hom Types for Grothendieck Derived Categories

K-injective replacements make the localization of the homotopy category locally small.  The
core statement only asks for replacements; the Grothendieck specialization obtains them from the
reusable functorial-resolution owner.
-/

open CategoryTheory.Localization
open ComplexShape

universe w v u

namespace CategoryTheory.DerivedCategory.HomotopyLocalizedHom

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.DerivedCategory.HomotopyLocalizedHom
