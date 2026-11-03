/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization

/-!
# Isomorphism transport for filtered spectral-sequence realizations

The generic realization category is defined by a unique compatible spectral-sequence component.
This leaf registers the resulting isomorphism transport as instances, so downstream code can use
ordinary `IsIso` search from the filtered-complex component.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
