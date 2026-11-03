/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Below Derived Pushforward on Ringed Spaces

This file specializes the canonical bounded-below right-derived functor to direct image of
module sheaves. The public API hides the homotopy localization and quasi-isomorphism denominator,
which are implementation details already owned by the generic bounded right-derived API.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace moduleDerivedPushforwardPlus

end moduleDerivedPushforwardPlus

end AlgebraicGeometry.RingedSpace
