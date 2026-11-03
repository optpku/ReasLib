/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Total
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Views

/-!
# Graded-Piece Functors on the Total Strict-Resolution Category

This leaf applies the bounded graded-piece functor to the source and target functors of the total
category of strict filtered-injective resolutions.  Its comparison transformations are obtained
by whiskering the total resolution comparison.  The homotopy layer is then obtained uniformly by
postcomposing with the bounded-below homotopy quotient.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution.Total.GradedPiece

variable (C : Type u) [Category.{v} C] [Abelian C]

/-! ## Homotopy view -/

namespace Homotopy

end Homotopy

end CochainComplex.FilteredInjectivePlus.Resolution.Total.GradedPiece
