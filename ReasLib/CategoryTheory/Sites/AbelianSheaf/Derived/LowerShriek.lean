/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Functor.Derived.Exact

/-!
# Imports for derived lower shriek on abelian sheaves

This module re-exports results on additive functors for abelian sheaves and
the derived inverse-image machinery. It also exports adjunctions on homotopy
categories, comparisons between derived adjoints and localization lifts,
and results on computing right-derived functors of exact functors.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u z

namespace CategoryTheory.Functor.AbelianLowerShriek

end CategoryTheory.Functor.AbelianLowerShriek
