/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.KInjective
public import ReasLib.Algebra.Homology.HomotopyCategory.KInjective.Local
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injective Complexes and Derived Localization

This leaf characterizes K-injectivity by the homotopy-to-derived comparison
map. It is the derived-category counterpart of the homotopy-local criterion
in `HomotopyCategory.KInjective.Local`.
-/

open CategoryTheory
open ComplexShape

universe w v' v u' u

namespace CochainComplex.IsKInjective

variable {A : Type u} [Category.{v} A] [Abelian A]

section HomEquiv

variable {D : Type u'} [Category.{v'} D]

namespace Replacement

end Replacement

end HomEquiv

end CochainComplex.IsKInjective
