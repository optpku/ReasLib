/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.Functors

/-!
# Computation rules for filtered complexes

The constructions in `Filtration.Complex.Functors` are induced by functors on filtered objects.
This leaf exposes their term, differential, morphism, and short-complex computations so
applications do not have to unfold `mapHomologicalComplex`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

namespace FilteredComplex

open DecreasingFilteredObject

variable {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroMorphisms 𝒜]

section Graded

variable [HasCokernels 𝒜]

end Graded

end FilteredComplex

end CategoryTheory
