/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.HomotopyCategory.Acyclic.Retract
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Kernel

@[expose] public section

/-!
# Acyclic Objects in a Derived Localization

This leaf records the objectwise kernel of the standard homotopy-to-derived localization.  The
retract stability of the acyclic subcategory comes from the generic homological-kernel API.
-/

open CategoryTheory ComplexShape

universe w v u

namespace DerivedCategory

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end DerivedCategory
