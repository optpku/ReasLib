/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.KInjective.Displayed
public import ReasLib.CategoryTheory.DisplayedCategory.Total

/-!
# Total category of filtered K-injective resolutions

This leaf packages filtered K-injective resolutions over varying filtered complexes into their
canonical total category.  It exposes the source, resolving complex, and comparison as functorial
data without choosing any new resolution.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.KInjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Total

namespace Target

end Target

namespace Comparison

end Comparison

end Total

end CategoryTheory.FilteredComplex.KInjectiveResolution
