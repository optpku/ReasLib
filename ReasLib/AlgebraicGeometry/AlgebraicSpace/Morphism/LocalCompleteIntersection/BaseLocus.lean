/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Koszul.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization

/-!
# Local complete intersection base loci

For a triangle `X ⟶ Y ⟶ Z` with closed composite, the points of `Z` over
which the first morphism is Koszul everywhere form a canonical open subspace.
When both structure maps are flat and locally of finite presentation, this
open subspace represents the local complete intersection base-change locus.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsLocalCompleteIntersection

end AlgebraicGeometry.AlgebraicSpace.IsLocalCompleteIntersection
