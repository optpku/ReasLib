/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution
public import ReasLib.CategoryTheory.DisplayedCategory.Transport

/-!
# Displayed category of finite filtered-injective resolutions

This leaf packages strict filtered-injective resolutions and their dependent maps as a displayed
category over bounded-below complexes of finite filtered objects.  The concrete identity and
composition owners remain in `Resolution.Map`; this file supplies only the neutral displayed
packaging and its equality-transport bridge.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredInjectivePlus.Resolution

end FilteredInjectivePlus.Resolution

end CochainComplex
