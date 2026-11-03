/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.KInjective.Total
public import ReasLib.CategoryTheory.DisplayedCategory.Functor
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.Total

/-!
# Resolution projection from total unbounded right-derived realizations

Every realization retains a filtered K-injective resolution, and every realization map retains a
map of those resolutions.  This leaf packages those projections as displayed and ordinary
functors and exposes the comparison with the source filtered complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

namespace Total

end Total

namespace Total

end Total

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization
