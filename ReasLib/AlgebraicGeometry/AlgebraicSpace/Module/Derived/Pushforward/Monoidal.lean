/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # The derived module adjunction and monoidal pushforward

The module pullback–pushforward adjunction induces an adjunction on the unbounded
derived categories. A monoidal structure on derived pullback then determines a
lax monoidal structure on derived pushforward.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ModuleDerived

end ModuleDerived

end AlgebraicGeometry.AlgebraicSpace
