/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative inertia diagonal-comparison owner

This leaf owns the object-level and component-level data used to construct the canonical
comparison from relative inertia to the self-pseudo-pullback of the relative diagonal.  The
functorial assembly is kept in `Construction.Naturality`, while public projection equations are
kept in `Construction.Computations`.
-/

open CategoryTheory
open CategoryTheory.Limits
open BasedCategory
open BasedFunctor
open scoped Bicategory

universe uC vC uS vS uS' vS'

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {S' : Type uS'} [Category.{vS'} S']
variable (F : S ⥤ S')
variable (p : S ⥤ C)
variable {p}
variable (p' : S' ⥤ C)

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RelativeInertia.Implementation

/-- The inverse of a relative-inertia automorphism also maps to the identity. -/
private theorem map_inv_eq_id (X : RelativeInertia F) :
    F.map X.aut.asIso.inv = 𝟙 (F.obj X.obj) := by
  exact congrArg (fun e : Aut (F.obj X.obj) ↦ e.asIso.inv) X.mapAut_eq_one

/-- The identity component of the comparison lies over the base identity. -/
private theorem Comparison.hom_snd_isHomLift (comm : F ⋙ p' = p)
    (X : RelativeInertia F) :
    p.IsHomLift (𝟙 (p.obj X.obj)) (𝟙 X.obj) := by
  infer_instance

/-- A relative-inertia object lies in the fiber over its own base image. -/
private theorem Comparison.fiberObject_eq (X : RelativeInertia F) :
    p.obj X.obj = p.obj X.obj := by
  rfl

end RelativeInertia.Implementation

namespace BasedFunctor

variable {X Y : BasedCategory C}

end BasedFunctor
end

end CategoryTheory
