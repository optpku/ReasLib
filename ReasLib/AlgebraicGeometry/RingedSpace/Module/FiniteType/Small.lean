/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent

/-!
# Smallness of finite-type quasi-coherent modules

Finite-type quasi-coherent module sheaves on a ringed space form an essentially small
object property.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u})

end AlgebraicGeometry.RingedSpace
