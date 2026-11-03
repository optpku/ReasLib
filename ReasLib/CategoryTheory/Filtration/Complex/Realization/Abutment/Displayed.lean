/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Total
public import ReasLib.CategoryTheory.Filtration.Complex.Realization.Abutment

/-!
# Displayed Realizations with Functorial Abutments

This leaf organizes realizations with a functorial abutment as a displayed category.  Its total
category is the canonical ordinary category of a base object together with such a realization.
The degreewise abutment comparisons then assemble into natural isomorphisms on that total category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v v' u u'

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization.WithAbutment

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type u'} [Category.{v'} I]
variable (H : ℤ → (I ⥤ C))

namespace Displayed

end Displayed

namespace ForgetRealization

end ForgetRealization

namespace Source

end Source

end CategoryTheory.FilteredComplex.SpectralSequence.Realization.WithAbutment
