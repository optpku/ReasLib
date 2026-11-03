/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Field-homomorphism restriction of groupoids in algebraic spaces

This module records the restriction of a groupoid in algebraic spaces along an
explicit field homomorphism `ι : k →+* k'` of its object space, together with
the induced identification of the restricted object space with `Spec(k')`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The morphism `Spec(k') ⟶ U` of algebraic spaces induced by a field homomorphism
`ι : k →+* k'` and an identification `U ≅ Spec(k)` over `S`. -/
abbrev fieldRestrictionOfHomMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    ofOver (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ σ)) ⟶ G.U.left :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom ι)) rfl ≫ eU.inv

/-- The object space over `B` obtained by extending the field of objects along `ι`. -/
abbrev fieldRestrictionOfHomOver {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    Over B :=
  Over.mk (fieldRestrictionOfHomMap G eU ι ≫ G.U.hom)

/-- The canonical morphism over `B` from the field-homomorphism object space to the
original object space. -/
abbrev fieldRestrictionOfHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    fieldRestrictionOfHomOver G eU ι ⟶ G.U :=
  Over.homMk (fieldRestrictionOfHomMap G eU ι) rfl

/-- The underlying algebraic-space map of `fieldRestrictionOfHom` is
`fieldRestrictionOfHomMap`. -/
theorem fieldRestrictionOfHom_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    (fieldRestrictionOfHom G eU ι).left = fieldRestrictionOfHomMap G eU ι :=
  rfl

/-- The restricted object space is `Spec(k')` as an algebraic space over `S`. -/
theorem fieldRestrictionOfHomOver_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    (fieldRestrictionOfHomOver G eU ι).left =
      ofOver (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ σ)) :=
  rfl

section FieldRestriction

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k k' : Type u} [Field k] [Field k'] {σ : Spec (.of k) ⟶ S}
variable (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) (ι : k →+* k')

end FieldRestriction

section FieldBase

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k : Type u} [Field k] {σ : Spec (.of k) ⟶ S}

end FieldBase

section FieldRestrictionArrow

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k k' : Type u} [Field k] [Field k'] {σ : Spec (.of k) ⟶ S}
variable (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) (ι : k →+* k')

end FieldRestrictionArrow

end AlgebraicGeometry.GroupoidAlgebraicSpace
