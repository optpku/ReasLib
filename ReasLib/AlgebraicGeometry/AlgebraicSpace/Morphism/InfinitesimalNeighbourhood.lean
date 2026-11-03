/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Inclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Coborder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Power
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FiniteOrder

/-!
# Infinitesimal neighbourhoods of immersions of algebraic spaces

The `n`th infinitesimal neighbourhood of an immersion `i : Z ⟶ X` is the closed
subspace of the coborder open cut out by the `(n + 1)`st power of the coborder
kernel ideal. The canonical maps `Z ⟶ Z_n ⟶ X` realize this as an `n`th-order
thickening of `Z` over `X`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace Hom.InfinitesimalNeighbourhood

variable {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

end Hom.InfinitesimalNeighbourhood

end AlgebraicGeometry.AlgebraicSpace
