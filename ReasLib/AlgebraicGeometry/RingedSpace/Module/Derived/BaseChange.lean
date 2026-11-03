/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.BaseChange
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded base change for modules on ringed spaces

This leaf presents the unbounded base-change mate for a commutative square of ringed spaces.
The square of derived pullbacks and the two derived adjunctions are explicit inputs, so the
construction remains reusable before geometric comparison-isomorphism proofs are completed.
-/

open AlgebraicGeometry CategoryTheory
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange

end AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange

namespace AlgebraicGeometry.RingedSpace

open Hom.DerivedBaseChange

variable {X X' S S' : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
