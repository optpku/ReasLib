/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Plus
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Bounded
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Stage
public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Injective
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Injective Views of Bounded-Below Filtered-Injective Complexes

The graded pieces, filtration stages, and underlying complexes of a bounded-below complex of
finite filtered-injective objects are bounded-below complexes of injective objects.  This module
packages those three operations as functors landing directly in `CochainComplex.InjectivePlus`,
so downstream derived-functor constructions do not need local injectivity instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace GradedPiece

namespace functor

end functor
end GradedPiece

namespace Stage

namespace functor

end functor
end Stage

namespace Underlying

namespace functor

end functor
end Underlying

end CochainComplex.FilteredInjectivePlus
