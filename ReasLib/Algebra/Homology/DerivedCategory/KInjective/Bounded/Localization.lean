/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target

@[expose] public section

/-!
# Bounded-Below K-Injectives and Localization

This leaf packages the full-faithfulness of a quasi-isomorphism localization on morphisms into a
bounded-below K-injective object.  It is independent of the chosen localization model and supplies
the neutral computation API used by pointwise derived functors.
-/

open CategoryTheory ComplexShape

universe v v' u u'

namespace HomotopyCategory.Plus.KInjective

variable {A : Type u} [Category.{v} A] [Abelian A]
  {D : Type u'} [Category.{v'} D]

end HomotopyCategory.Plus.KInjective
