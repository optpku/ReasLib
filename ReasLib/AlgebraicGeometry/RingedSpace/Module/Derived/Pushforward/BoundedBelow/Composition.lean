/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedBelow.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of bounded-below derived pushforwards on ringed spaces

The generic bounded-below right-derived composition API is specialized here using the canonical
underived composition isomorphism for direct images of module sheaves.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.moduleDerivedPushforwardPlus

variable {X Y Z : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.moduleDerivedPushforwardPlus
