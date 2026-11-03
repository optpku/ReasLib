/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.PageZeroMorphism

/-!
# Morphisms of Associated Spectral Sequences

This file packages spectral-sequence morphisms compatible with a filtered-complex morphism and
provides their identity, composition, uniqueness, existence, and first-page computation API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

namespace Association.IsCompatible

end Association.IsCompatible

namespace Association.Hom

end Association.Hom

end FilteredComplex

end CategoryTheory
