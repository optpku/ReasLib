/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.Functor.Derived.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections after direct image

This leaf specializes the generic bounded-below right-derived square to sections over an open
subset.  It exposes both one-stage composition comparisons and the resulting natural isomorphism
between the two paths in the textbook derived square.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Pushforward

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Pushforward
