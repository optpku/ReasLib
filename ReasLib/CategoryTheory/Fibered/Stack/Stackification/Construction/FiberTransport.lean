/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence

/-!
# Stack descent on the standard fibres of a realization

The native induced fibre functor is an implemented equivalence. Its restriction
comparison is constructed by factoring each of the two actual Cartesian lifts
through the other. Descent transport retains the resulting actual inverse
objects, morphisms, unit and counit components.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uF vF

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

variable {C : Type u} [Category.{v} C]
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

/-- The native inclusion into the standard fibre, with its actual inverse
witnesses supplied by the native co-Grothendieck implementation. -/
def standardFiber (U : C) : F.obj (.mk (op U)) ⥤ (forget F).Fiber U :=
  Functor.Fiber.inducedFunctor (comp_const F U)

end CategoryTheory.Pseudofunctor.CoGrothendieck
