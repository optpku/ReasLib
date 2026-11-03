/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.ComputesAt
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.QuasiIso
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Replacement

/-!
# Pointwise Derived Values Computed by Filtered-Injective Resolutions

The graded-piece and underlying comparisons of a strict filtered-injective resolution are
bounded-below quasi-isomorphisms with termwise-injective targets.  They therefore compute the
pointwise right-derived values of the corresponding source complexes.  The explicit interfaces
in this module require no local computation or pointwise-definedness instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

noncomputable section

universe v v' u u'

namespace CochainComplex.FilteredInjectivePlus.Resolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D]

namespace GradedPiece

end GradedPiece

namespace Underlying

end Underlying

namespace Map.GradedPiece

end Map.GradedPiece

namespace Map.Underlying

end Map.Underlying

end CochainComplex.FilteredInjectivePlus.Resolution
