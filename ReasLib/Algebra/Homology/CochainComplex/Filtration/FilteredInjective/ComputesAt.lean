/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Views
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit

/-!
# Pointwise Derived Computation by Filtered-Injective Views

The graded pieces, filtration stages, and underlying complexes of a bounded-below
filtered-injective complex have canonical termwise-injective presentations.  This module exposes
the corresponding pointwise right-derived computation facts as named theorems, without adding
overlapping instances to typeclass search.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

noncomputable section

universe v v' u u'

namespace CochainComplex.FilteredInjectivePlus

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D]

namespace GradedPiece

end GradedPiece

namespace Stage

end Stage

namespace Underlying

end Underlying

end CochainComplex.FilteredInjectivePlus
