/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule

/-!
# Pullback-sections module presheaves

This module re-exports the reusable construction of the module presheaf whose values are
global sections of pullbacks.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u v w

variable {C : Type w} [Category.{v} C] {B : Scheme.{u}}
variable (p : C ⥤ CategoryTheory.Over B) (F : B.Modules)

#check (AlgebraicGeometry.Scheme.Over.structurePresheaf p : Cᵒᵖ ⥤ RingCat.{u})

#check (AlgebraicGeometry.Scheme.Modules.pullbackSectionsObj p F :
  ∀ U : Cᵒᵖ,
    ModuleCat.{u} ((AlgebraicGeometry.Scheme.Over.structurePresheaf p).obj U))

