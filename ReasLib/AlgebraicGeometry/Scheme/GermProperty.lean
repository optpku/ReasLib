/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local

/-!
# Properties of scheme germs

This module defines properties of schemes at points and their invariance under morphisms
that are étale or smooth at the selected point.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A property of scheme germs, represented by a property of a scheme at a point. -/
abbrev GermProperty := (X : Scheme.{u}) → X → Prop

namespace GermProperty

/-- A property of scheme germs is étale local when it is invariant along every morphism
that is étale at the selected source point. -/
def IsEtaleLocal (P : GermProperty.{u}) : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X),
    f.EtaleAt x → (P Y (f x) ↔ P X x)

/-- A property of scheme germs is smooth local when it is invariant along every morphism
that is smooth at the selected source point. -/
def IsSmoothLocal (P : GermProperty.{u}) : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X),
    f.SmoothAt x → (P Y (f x) ↔ P X x)

end GermProperty
end AlgebraicGeometry
