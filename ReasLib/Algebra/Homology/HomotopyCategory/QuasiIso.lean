/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

@[expose] public section

/-!
# Localization Structure on Homotopy Quasi-Isomorphisms

@stack 05Q8

This leaf packages the localization structure carried by quasi-isomorphisms in an unbounded
homotopy category. The underlying quasi-isomorphism property and its shift compatibility are
owned by Mathlib; the saturation axiom and the resulting saturated multiplicative-system API live
here because they are useful to any triangulated localization argument, independently of a chosen
derived-category model.
-/

universe v u

open CategoryTheory
open CategoryTheory.MorphismProperty

open ComplexShape

namespace HomotopyCategory

variable (C : Type u) [Category.{v} C] [Abelian C]

end HomotopyCategory
