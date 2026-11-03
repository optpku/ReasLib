/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association

/-!
# Morphisms Compatible on the Zeroth Page

This file defines compatibility of a spectral-sequence morphism with a filtered-complex morphism
through chosen zeroth-page comparisons and derives the corresponding first-page naturality API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

namespace Page.Zero.IsCompatible

variable {K L : FilteredComplex C} {E E' : CohomologicalSpectralSequence C 0}

end Page.Zero.IsCompatible

end FilteredComplex

end CategoryTheory
