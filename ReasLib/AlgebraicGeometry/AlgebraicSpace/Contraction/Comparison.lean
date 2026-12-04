/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Solution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.ComplementMap

/-!
# Functors of points in contraction comparisons

This module reexports contraction solution and functor modules, open complements
of closed subsets, and the restriction of the functor of points to locally
Noetherian test schemes. On a test scheme `V` over `S`, the restricted functor of
points of `X` takes the set of morphisms from `V` to `X` over `S`, with
precomposition along morphisms of test schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization AlgebraicGeometry.Scheme.Over

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

namespace SolutionFor

variable  {X : AlgebraicSpace S}

end SolutionFor

end ContractionSituation

end AlgebraicGeometry.AlgebraicSpace
