/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Pullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of ideals on locally ringed spaces

This leaf is the thin locally-ringed-space specialization of inverse-image ideal subobjects.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.IdealSubobject

/-- The pulled-back ideal map `f^*I ⟶ 𝒪_Y`. -/
@[stacks 01HQ "locally-ringed-space inverse-image ideal map"]
noncomputable abbrev pullbackMap
    {X Y : LocallyRingedSpace.{u}} (I : IdealSubobject X) (f : Y ⟶ X) :=
  RingedSpace.IdealSubobject.pullbackMap I f.toShHom

/-- The inverse-image ideal subobject along a locally ringed-space morphism. -/
@[stacks 01HQ "inverse-image ideal"]
noncomputable abbrev pullback
    {X Y : LocallyRingedSpace.{u}} (I : IdealSubobject X) (f : Y ⟶ X) : IdealSubobject Y :=
  RingedSpace.IdealSubobject.pullback I f.toShHom

/-- The canonical factorization of a pulled-back ideal map through its image ideal. -/
@[stacks 01HQ "locally-ringed-space inverse-image ideal factor"]
noncomputable abbrev pullbackFactor
    {X Y : LocallyRingedSpace.{u}} (I : IdealSubobject X) (f : Y ⟶ X) :
    (RingedSpace.Hom.pullback f.toShHom).obj I.toModule ⟶
      (I.pullback f).toModule :=
  RingedSpace.IdealSubobject.pullbackFactor I f.toShHom

end AlgebraicGeometry.LocallyRingedSpace.IdealSubobject
