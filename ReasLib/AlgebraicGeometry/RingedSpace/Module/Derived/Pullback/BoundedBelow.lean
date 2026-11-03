/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below derived pullback along a flat morphism

Flat pullback is exact, so its bounded-below derived action is the direct action of a bundled exact
functor.  The flatness assumption is kept on the public owner because a general pullback need not
preserve the intended exact model.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

-- Reuse additivity supplied by the existing exact flat-pullback owner.

namespace moduleDerivedPullbackPlus

end moduleDerivedPullbackPlus

end AlgebraicGeometry.RingedSpace
