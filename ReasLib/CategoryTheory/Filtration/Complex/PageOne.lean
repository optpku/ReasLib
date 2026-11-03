/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
public import ReasLib.CategoryTheory.Filtration.Complex.MorphismShift
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep.Naturality
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The First Page of a Filtered Complex

This file gives the concrete boundary-map model for the first page of the spectral sequence of a
filtered cochain complex.  The construction is organized around the canonical two-step quotient
sequence

`0 ⟶ K.gradedPiece (p+1) ⟶ K.stage p / K.stage (p+2) ⟶ K.gradedPiece p ⟶ 0`.

It also develops the more specialized API for a differential which raises the filtration.  In
that case the differentials on the graded-piece complexes vanish, and the first differential is
the map on graded pieces induced by the original differential.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FilteredComplex

/-! ## The explicit boundary page -/

namespace Page.One

namespace Boundary

variable [Abelian C]

end Boundary

namespace Differential

variable [Abelian C]

end Differential

variable [Abelian C]

namespace Functor

end Functor

end Page.One

/-! ## Differentials which raise the filtration -/

namespace RaisesFiltration

section GradedPiece

variable [HasZeroMorphisms C] [HasCokernels C] {K : FilteredComplex C}

end GradedPiece

namespace Page.One

variable [Abelian C] {K : FilteredComplex C}

end Page.One

end RaisesFiltration

/-! ## Comparison with an associated spectral sequence -/

namespace Page.One

end Page.One

end FilteredComplex

end CategoryTheory
