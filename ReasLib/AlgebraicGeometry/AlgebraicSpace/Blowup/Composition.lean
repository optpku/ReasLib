/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute

/-!
# Composition of successive blowups

Blowing up a quasi-coherent ideal and then the inverse image of a second
quasi-coherent ideal gives a blowup in their product, uniquely isomorphic over
the base to any chosen blowup in that product.

Successive blowups of a quasi-compact quasi-separated algebraic space in
finitely presented closed subspaces compose to a blowup in a finitely presented
closed subspace whose underlying point-set is the union of the first center and
the image of the second.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsBlowup

end AlgebraicGeometry.AlgebraicSpace.IsBlowup

namespace AlgebraicGeometry.AlgebraicSpace.Blowup

end AlgebraicGeometry.AlgebraicSpace.Blowup
