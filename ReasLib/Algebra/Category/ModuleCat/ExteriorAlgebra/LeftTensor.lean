/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-one multiplication on exterior algebras

This file bundles left multiplication by a degree-one generator as a morphism
`M ⊗ Λ(M) ⟶ Λ(M)`.  The construction belongs to `ModuleCat`: presheaves and sheaves only
transport this concrete linear-algebra datum.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace ModuleCat.exteriorAlgebra

variable {R : Type u} [CommRing R]

/-- Left multiplication in the exterior algebra by the degree-one generator associated to a
module element. -/
def leftMulFn (M : ModuleCat.{u} R) (x : M) (a : ExteriorAlgebra R M) :
    ExteriorAlgebra R M :=
  ExteriorAlgebra.ι R x * a

end ModuleCat.exteriorAlgebra
