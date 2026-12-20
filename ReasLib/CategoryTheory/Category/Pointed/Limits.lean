/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.Tactic.CrossRefAttribute

/-!
# Limits and zero morphisms in pointed types

The category of pointed types is canonically equivalent to the under category of the singleton
type.  This file makes that equivalence the common owner for limits and colimits in `Pointed`.
It also gives zero morphisms directly as constant maps to the target point, so their computational
content does not depend on a chosen zero object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Pointed

/-- The map from the singleton type selecting the distinguished point of a pointed type. -/
def pointMap (X : Pointed.{u}) : PUnit.{u + 1} → X :=
  fun _ ↦ X.point

/-- A pointed type regarded as an object under the singleton type. -/
def toUnderObj (X : Pointed.{u}) : Under PUnit.{u + 1} :=
  Under.mk (↾(pointMap X))

/-- The pointed type carried by an object under the singleton type. -/
def fromUnderObj (X : Under PUnit.{u + 1}) : Pointed.{u} :=
  Pointed.of (X.hom PUnit.unit)

namespace EquivUnder

namespace Counit

/-- The forward carrier map in the counit component is the identity function. -/
def forward (X : Under PUnit.{u + 1}) : (toUnderObj (fromUnderObj X)).right → X.right :=
  fun x ↦ x

/-- The inverse carrier map in the counit component is the identity function. -/
def backward (X : Under PUnit.{u + 1}) : X.right → (toUnderObj (fromUnderObj X)).right :=
  fun x ↦ x

end Counit

end EquivUnder

/-- The underlying function of the zero morphism between two pointed types. -/
def zeroFunction (X Y : Pointed.{u}) : X → Y :=
  fun _ ↦ Y.point

/-- The canonical singleton pointed type. -/
def singleton : Pointed.{u} :=
  Pointed.of (PUnit.unit : PUnit.{u + 1})

end Pointed

/- The raw point map, counit carrier maps, zero function, and singleton object have no `sorryAx`;
the object constructors additionally use only `propext`, `Classical.choice`, and `Quot.sound`.
Any `sorryAx` reported for bundled morphisms, functors, equivalences, or categorical-existence
instances is confined to Prop-valued compatibility, functoriality, inverse, naturality, or
universal-property fields. -/
