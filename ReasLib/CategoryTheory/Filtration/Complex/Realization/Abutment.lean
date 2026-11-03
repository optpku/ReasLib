/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization

/-!
# Filtered Spectral-Sequence Realizations with a Functorial Abutment

This file extends a generic filtered spectral-sequence realization by a degreewise comparison
with the values of a family of functors.  It is independent of the construction of the filtered
complex and of the mathematical interpretation of the abutment.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v v' u u'

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type u'} [Category.{v'} I]

namespace WithAbutment

variable (H : ℤ → (I ⥤ C))

namespace Map

end Map

end WithAbutment

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
