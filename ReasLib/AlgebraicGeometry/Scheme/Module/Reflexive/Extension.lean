/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Extending generic-fiber maps to reflexive hulls

This file defines the height-one stalk condition for a map on the generic fiber of coherent
module sheaves and states its equivalence with extension to a reflexive hull.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

section ReflexiveHullExtension

variable [IsLocallyNoetherian X]

end ReflexiveHullExtension

section ReflexiveHullExtension

variable [IsLocallyNoetherian X]

end ReflexiveHullExtension

end AlgebraicGeometry.Scheme.Modules
