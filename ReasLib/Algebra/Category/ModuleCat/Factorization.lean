/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Factorization through injective module maps

These statements express range containment as the canonical criterion for factoring one module
map through a monomorphism.  The comap formulation is included for arguments that naturally build
preimage submodules.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace ModuleCat.Factorization

variable {R : Type u} [Ring R]
variable {X Y Z : ModuleCat.{v} R}

/-- The inverse-image submodule of the range of `i` along `f`. It consists of the elements of
`Z` whose image under `f` already lies in the image of `i`. -/
def preimage (i : X ⟶ Y) (f : Z ⟶ Y) : Submodule R Z :=
  Submodule.comap f.hom (LinearMap.range i.hom)

end ModuleCat.Factorization
