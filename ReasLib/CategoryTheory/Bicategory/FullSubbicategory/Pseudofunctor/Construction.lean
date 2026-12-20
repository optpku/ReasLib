/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctor lifts to full subbicategories

An arbitrary pseudofunctor whose image objects satisfy an object property
factors canonically through the associated full subbicategory.  This file
contains only the construction; its computation and factorization lemmas live
in `FullSubbicategory.Pseudofunctor.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v'

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

variable {P : ObjectProperty D}

section PseudofunctorLift

variable {A : Type u'} [Bicategory.{w', v'} A]

namespace Implementation

/-- The object, morphism, and `2`-morphism data of the pseudofunctor lift. -/
private def prelaxStruct (G : Pseudofunctor A D)
    (obj_mem : ∀ X : A, P (G.obj X)) :
    PrelaxFunctorStruct A P.FullSubbicategory where
  obj := fun X ↦ mk P (G.obj X) (obj_mem X)
  map := fun f ↦ Bicategory.InducedBicategory.mkHom (G.map f)
  map₂ := fun eta ↦ Bicategory.InducedBicategory.mkHom₂ (G.map₂ eta)

end Implementation

end PseudofunctorLift

end FullSubbicategory

end ObjectProperty

end CategoryTheory
