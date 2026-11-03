/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Realizations of Filtered Spectral Sequences

This file owns the common concrete data of a bounded convergent cohomological spectral sequence
associated to a filtered complex. Derived-functor and double-complex applications add their page
and abutment identifications in their own modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Realization

namespace Map

end Map

end Realization

end CategoryTheory.FilteredComplex.SpectralSequence
