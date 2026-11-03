/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.SingleFunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below derived pushforward of a single object

This file specializes the generic map from a bounded-below cochain map into a right-derived value
to direct image of module sheaves.  The public comparison is expressed with the canonical
single-object functors in `D⁺`; cochain and homotopy localization models remain internal bridges.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.moduleDerivedPushforwardPlus

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.moduleDerivedPushforwardPlus
