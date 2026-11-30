/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Reflexive
public import ReasLib.AlgebraicGeometry.Scheme.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
import Mathlib.AlgebraicGeometry.Properties

/-!
# Reflexive scheme modules and stalk depth

This file relates reflexivity of a coherent scheme module to reflexivity and depth of its stalks.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]

namespace IsReflexive

end IsReflexive

end AlgebraicGeometry.Scheme.Modules
