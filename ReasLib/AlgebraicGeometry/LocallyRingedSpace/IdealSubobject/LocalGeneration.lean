/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.LocalGeneration
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally generated ideals on locally ringed spaces
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

/-- Local generation of an ideal subobject by sections. -/
@[stacks 01HN "locally generated ideal subobject"]
abbrev IdealSubobject.IsLocallyGeneratedBySections
    {X : LocallyRingedSpace.{u}} (I : IdealSubobject X) : Prop :=
  RingedSpace.IdealSubobject.IsLocallyGeneratedBySections I

end AlgebraicGeometry.LocallyRingedSpace
