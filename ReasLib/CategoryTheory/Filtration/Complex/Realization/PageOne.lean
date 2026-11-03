/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization.ToTotal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# First-page functors for filtered spectral-sequence realizations

This neutral leaf packages the generic first-page comparison carried by a realization.  Derived,
bounded, and abutment-specific applications can compose these functors instead of rebuilding the
same page-evaluation and graded-piece-homology square.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
