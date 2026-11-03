/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Composition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Vertical composition of unbounded ringed-space base-change maps

This leaf owns the outer-rectangle comparison and the composite of two objectwise mate maps.
The comparison isomorphisms and adjunctions are explicit inputs, so the data layer does not select
inverses from unfinished proof fields.
-/

open AlgebraicGeometry CategoryTheory
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange.Composition

variable {X' X Y' Y Z' Z : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange.Composition
