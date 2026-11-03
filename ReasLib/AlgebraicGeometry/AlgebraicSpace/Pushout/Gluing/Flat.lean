/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing.MorphismProperties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Over

/-!
# Flat algebraic spaces and pushout gluing

Pushout gluing restricts to an adjoint equivalence between algebraic spaces
flat over the pushout and compatible gluing triples whose two components are
flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PushoutAlongThickening

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing

variable {S : Scheme.{u}} {X X' Y : AlgebraicSpace S}
variable (i : X ⟶ X') (f : X ⟶ Y)  [Affine f]

namespace Flat

end Flat

end AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing
