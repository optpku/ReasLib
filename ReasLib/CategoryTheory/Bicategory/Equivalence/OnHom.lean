/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition

/-!
# Adjoint-equivalence structures on fixed bicategorical morphisms

This module owns chosen adjoint-equivalence data whose forward `1`-morphism
is fixed in advance. It is the equivalence analogue of
`Bicategory.RightAdjoint`: the carrier morphism is not duplicated, while the
chosen inverse, unit, counit, and triangle coherence remain explicit data.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory.Equivalence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B}

/-- Chosen adjoint-equivalence data on a fixed `1`-morphism.

Unlike `Bicategory.Equivalence x y`, this owner does not store a second copy
of the forward morphism. This avoids equality transports when equivalence data
must be attached to a morphism already present in another structure. -/
@[stacks 0040 "adjoint-equivalence data on a fixed morphism"]
structure OnHom (hom : x ⟶ y) where
  /-- The chosen inverse of the fixed forward morphism. -/
  inv : y ⟶ x
  /-- The unit isomorphism of the chosen adjoint equivalence. -/
  unit : 𝟙 x ≅ hom ≫ inv
  /-- The counit isomorphism of the chosen adjoint equivalence. -/
  counit : inv ≫ hom ≅ 𝟙 y
  /-- The unit and counit satisfy the left triangle identity. -/
  left_triangle :
    Bicategory.leftZigzagIso unit counit =
      λ_ hom ≪≫ (ρ_ hom).symm

namespace OnHom

variable {f : x ⟶ y} {g : y ⟶ z}

/-- Assemble fixed-morphism adjoint-equivalence data into a bicategorical
equivalence. -/
@[stacks 0040 "equivalence carried by fixed-morphism data"]
def toEquivalence (h : OnHom f) : x ≌ y where
  hom := f
  inv := h.inv
  unit := h.unit
  counit := h.counit
  left_triangle := h.left_triangle

/-- Forget invertibility while retaining the chosen right adjoint of the fixed
forward morphism. -/
@[stacks 0040 "right adjoint carried by fixed-morphism equivalence data"]
def toRightAdjoint (h : OnHom f) : Bicategory.RightAdjoint f :=
  ⟨h.inv, h.toEquivalence.toAdjunction⟩

/-- The unit obtained by replacing the fixed forward morphism along an
invertible `2`-cell. -/
@[stacks 0040 "unit after changing a fixed equivalence morphism"]
def changeHom.unitIso {f' : x ⟶ y} (h : OnHom f) (i : f ≅ f') :
    𝟙 x ≅ f' ≫ h.inv :=
  h.unit ≪≫ Bicategory.whiskerRightIso i h.inv

/-- The counit obtained by replacing the fixed forward morphism along an
invertible `2`-cell. -/
@[stacks 0040 "counit after changing a fixed equivalence morphism"]
def changeHom.counitIso {f' : x ⟶ y} (h : OnHom f) (i : f ≅ f') :
    h.inv ≫ f' ≅ 𝟙 y :=
  (Bicategory.whiskerLeftIso h.inv i).symm ≪≫ h.counit

/-- Restrict a bicategorical equivalence to adjoint-equivalence data on its
forward morphism. -/
@[stacks 0040 "fixed-morphism data of a bicategorical equivalence"]
def ofEquivalence (e : x ≌ y) : OnHom e.hom where
  inv := e.inv
  unit := e.unit
  counit := e.counit
  left_triangle := e.left_triangle

/-- The identity morphism carries its canonical identity equivalence data. -/
@[stacks 0040 "fixed-morphism identity equivalence data"]
def id (x : B) : OnHom (𝟙 x) :=
  ofEquivalence (Bicategory.Equivalence.id x)

/- Data audit (mathlib 4.32): `OnHom` owns all non-`Prop` inverse, unit, and
counit data explicitly. `toEquivalence`, `toRightAdjoint`, `ofEquivalence`,
`changeHom`, `id`, `symm`, and `trans` only repackage canonical data; deferred
content is confined to triangle fields and projection/round-trip
propositions. -/

end OnHom

end Bicategory.Equivalence

end CategoryTheory
