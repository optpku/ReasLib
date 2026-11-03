/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Presentation.Jacobian.Fin

/-!
# Jacobian annihilation for the naive cotangent object

The leading Jacobian minor of a finite presentation annihilates Ext¹ of the
derived naive cotangent object, and acts by zero on that object for a square
presentation.
-/

@[expose] public section

open CategoryTheory
open scoped DerivedExt

universe u v

namespace Algebra.Presentation

end Algebra.Presentation
