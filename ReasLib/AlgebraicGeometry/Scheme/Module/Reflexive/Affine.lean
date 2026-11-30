/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.Dual.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive

/-!
# Reflexive modules on affine opens

Reflexivity of coherent module sheaves on integral locally Noetherian schemes can be detected on
the modules of sections over affine opens.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
variable [AlgebraicGeometry.IsLocallyNoetherian X]

namespace IsReflexive

end IsReflexive

end AlgebraicGeometry.Scheme.Modules
