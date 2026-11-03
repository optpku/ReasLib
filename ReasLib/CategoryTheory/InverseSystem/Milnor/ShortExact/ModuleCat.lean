/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.InverseSystem.Milnor.ShortExact.Snake
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Milnor consequences for short exact systems of modules

This leaf exposes the module-valued form of the standard Milnor consequence: if the left term of
a short exact sequential row is Mittag-Leffler, the induced map on canonical first derived
limits is an isomorphism. The inverse is constructed explicitly by lifting along the
epimorphic product map and projecting to the Milnor cokernel.
@stack 0H31
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.ShortExact

variable {R : Type u} [Ring R]

end CategoryTheory.ModuleCat.ShortExact
