/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.Module
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Change of rings for cosimplicial modules

A morphism of cosimplicial commutative rings induces a morphism of ring
presheaves on the opposite simplex category. `commRingMap` constructs this
morphism by reindexing along the functor that removes the two opposites.
`commRingMap_app` identifies each component with the original ring map at
that simplex.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

variable {A B : CosimplicialObject CommRingCat.{u}}

/-- The morphism of commutative-ring presheaves induced by a cosimplicial ring morphism. -/
abbrev commRingMap (f : A ⟶ B) : cosimplicialCommRing A ⟶ cosimplicialCommRing B :=
  Functor.whiskerLeft (unopUnop SimplexCategory) f

/-- The components of the induced ring-presheaf morphism are the original ring maps. -/
theorem commRingMap_app (f : A ⟶ B) (X : (SimplexCategoryᵒᵖ)ᵒᵖ) :
    (commRingMap f).app X = f.app (unop (unop X)) :=
  rfl

namespace CosimplicialModule

end CosimplicialModule

namespace CosimplicialModule

end CosimplicialModule

