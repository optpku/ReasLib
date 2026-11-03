/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Basic
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.OnSpace
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory CategoryTheory.TwoFibreProduct

universe u

/- 94.9.1.1: choose an algebraic space `Fy` representing the slice base change
of `f` along `y`, with structure morphism `fy : Fy ⟶ ofOver U`. The representing
equivalence identifies the first projection with `fy` via `ofOverSliceEquiv`.
The right square is the canonical 2-commutative 2-fibre product, with projections
`TwoFibreProduct.fst` and `TwoFibreProduct.snd` and invertible comparison cell
`TwoFibreProduct.comparisonIso`; its universal property is
`TwoFibreProduct.cone.isBilimit`. The leftward squiggly arrows pass to the
associated sheaf of isomorphism classes, using `Functor.fiberIsoClassPresheaf`
and `FiberedCategoryOver.Setoids.associatedSets`. The on-space comparison below
identifies both presheaves with the functors of points of `Fy` and `ofOver U`
after universe lift, and carries the canonical first projection to `fy`. -/

section
variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
variable {U : Over S} 
variable (Fy : AlgebraicSpace S) (fy : Fy ⟶ ofOver U)

end
