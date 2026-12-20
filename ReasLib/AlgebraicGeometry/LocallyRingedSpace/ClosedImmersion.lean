/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion

/-!
# Closed immersions of locally ringed spaces

This leaf transports the reusable closed-immersion API for ringed spaces along
`LocallyRingedSpace.Hom.toShHom`. It is independent of scheme-specific
closed-subscheme constructions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

/-- A morphism of locally ringed spaces is a closed immersion when its
underlying morphism of ringed spaces is a closed immersion. -/
@[stacks 01HK]
abbrev IsClosedImmersion {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) : Prop :=
  RingedSpace.IsClosedImmersion i.toShHom

/-- The morphism-property view of locally-ringed-space closed immersions. -/
@[stacks 01HK "closed-immersion morphism property"]
abbrev IsClosedImmersion.morphismProperty : MorphismProperty LocallyRingedSpace.{u} :=
  MorphismProperty.inverseImage RingedSpace.IsClosedImmersion.morphismProperty
    LocallyRingedSpace.forgetToSheafedSpace

section

variable {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X)

end

variable {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

variable {Y : LocallyRingedSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
  [IsClosedImmersion f] [IsClosedImmersion g]

end AlgebraicGeometry.LocallyRingedSpace
