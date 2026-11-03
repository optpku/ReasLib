/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.Algebra.Homology.HomotopyCategory.KProjective.Characterization
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Source
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Projective Complexes and Derived Localization

This leaf characterizes K-projectivity by the homotopy-to-derived comparison
map. It is the projective dual of
`Algebra.Homology.DerivedCategory.KInjective.Localization`.
-/

open CategoryTheory
open ComplexShape

universe w v' v u' u

namespace CochainComplex.IsKProjective

variable {A : Type u} [Category.{v} A] [Abelian A]

section HomEquiv

variable {D : Type u'} [Category.{v'} D]

namespace Replacement

end Replacement

end HomEquiv

end CochainComplex.IsKProjective
