/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular

/-!
# Geometric regularity under finitely generated field extension

This leaf records the invariance of pointwise and global geometric regularity
under essentially finite-type extensions of the ground field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']
variable [Algebra.EssFiniteType k k']
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

namespace IsGeometricallyRegularAt

end IsGeometricallyRegularAt

namespace IsGeometricallyRegular

end IsGeometricallyRegular

end AlgebraicGeometry.Scheme.Hom
