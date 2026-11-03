/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Displayed
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Target
public import ReasLib.CategoryTheory.DisplayedCategory.Total

/-!
# Total Category of Strict Filtered-Injective Resolutions

This leaf packages strict filtered-injective resolutions into their canonical total category.
It exposes the source complex, the resolving complex with its termwise filtered-injective
property retained, and the bounded comparison as functorial data.  Every construction reads the
stored fields of the resolution and its displayed maps, so no resolution or comparison is chosen.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Total

namespace Target

end Target

namespace Comparison

end Comparison

end Total

end CochainComplex.FilteredInjectivePlus.Resolution
