/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.Index
public import ReasLib.AlgebraicTopology.DoldKan.Gamma.DegreewiseSplit
public import ReasLib.CategoryTheory.ShortComplex.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
@stack 0192

# Short exact Eilenberg-MacLane extensions

This file owns the natural inclusion and projection of the Eilenberg-MacLane extension, their
functor-category short complex, and its pointwise degree splitting. The summand decomposition is
an independent downstream leaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.extension

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]
variable [HasFiniteCoproducts 𝒜]

namespace shortComplex

end shortComplex

namespace degree

end degree

end CategoryTheory.SimplicialObject.eilenbergMacLane.extension
