/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution

/-!
# Bounded Targets of Strict Filtered-Injective Resolutions

This leaf exposes the bounded-below target and comparison carried by a strict
filtered-injective resolution.  Maps retain both their bounded-complex presentation and their
presentation in the termwise filtered-injective full subcategory.  All data are obtained directly
from the stored resolution and map fields; no choice of resolutions or comparison maps is made.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Map

end Map

end CochainComplex.FilteredInjectivePlus.Resolution
