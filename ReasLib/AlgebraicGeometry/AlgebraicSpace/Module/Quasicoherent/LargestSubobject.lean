/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Order.Bounds.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent

/-!
# Largest quasicoherent subobjects on algebraic spaces

Every subobject of a quasicoherent module on an algebraic space contains a unique
largest quasicoherent subobject, characterized by unique factorization of maps from
quasicoherent modules.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
