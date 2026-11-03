/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association.Total
public import Mathlib.Tactic.CrossRefAttribute

/-!
# First-page functors for total associated spectral sequences

This leaf packages the generic first-page comparison at the neutral association level.  Bounded
realizations and derived applications can reuse it without inheriting unrelated convergence data.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.AssociatedSpectralSequence.Total

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Hom

end Hom

end CategoryTheory.FilteredComplex.AssociatedSpectralSequence.Total
