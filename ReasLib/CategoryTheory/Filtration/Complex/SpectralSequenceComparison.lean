/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison

/-!
# Comparison of Spectral Sequences of Filtered Complexes

This leaf records the reusable page-one comparison criterion. It is independent of any
particular source of the filtered complexes, such as injective resolutions or derived functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Association.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.FilteredComplex.Association.Hom
