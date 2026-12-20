/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Morphisms of sheaves of modules from basiswise linearity

This module promotes an additive morphism between the underlying presheaves of two sheaves of
modules to a module-sheaf morphism when scalar linearity is known on a topological basis.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open TopologicalSpace.Opens

noncomputable section

universe u

namespace SheafOfModules

variable {X : TopCat.{u}}

/-- An additive morphism between the underlying presheaves of two sheaves of modules is linear on
`B` when its component over every member of `B` commutes with the scalar action. -/
def IsLinearOnBasis
    {R : TopCat.Sheaf RingCat.{u} X} (M N : SheafOfModules.{u} R)
    (B : Set (Opens X)) (f : M.val.presheaf ⟶ N.val.presheaf) : Prop :=
  ∀ (U : Opens X), U ∈ B → ∀ (r : R.obj.obj (op U)) (m : M.val.presheaf.obj (op U)),
    f.app (op U) (r • m) = r • f.app (op U) m

end SheafOfModules
