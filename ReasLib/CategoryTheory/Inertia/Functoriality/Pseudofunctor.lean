/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import ReasLib.CategoryTheory.Inertia.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict-pseudofunctor owner for inertia

This module contains the concrete Cat-level data owner. The public projection and computation
API is split into sibling modules so consumers can depend only on the layer they use.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v

namespace CategoryTheory
namespace Inertia

section PseudofunctorImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The bundled inertia category attached to an object of Cat. -/
private def objOwner (C : Cat.{v, u}) : Cat.{v, max u v} :=
  Cat.of (Inertia C)

/-- The bundled inertia functor attached to a 1-morphism of Cat. -/
private def mapOwner {C D : Cat.{v, u}} (F : C ⟶ D) :
    objOwner C ⟶ objOwner D :=
  (Inertia.map F.toFunctor).toCatHom

end PseudofunctorImplementation

end Inertia
end CategoryTheory
