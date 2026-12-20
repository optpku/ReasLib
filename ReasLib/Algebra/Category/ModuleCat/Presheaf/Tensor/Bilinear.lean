/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bilinear maps of presheaves of modules

A restriction-compatible family of bilinear maps between module presheaves is canonically
equivalent to a morphism from their pointwise tensor product.  This is the site-independent
owner of the bilinear universal property used by module sheaves and geometric specializations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ CommRingCat.{w})

/-- A family of bilinear maps on sections which commutes with every restriction map. -/
@[stacks 03L6 "bilinear maps of module presheaves"]
structure BilinearMap
    (F G H : PresheafOfModules.{w} (ringPresheaf R)) where
  /-- The bilinear map over an object of the indexing category. -/
  app (U : Cᵒᵖ) :
    F.obj U →ₗ[R.obj U] G.obj U →ₗ[R.obj U] H.obj U
  /-- The objectwise bilinear maps commute with restriction. -/
  naturality {U V : Cᵒᵖ} (i : U ⟶ V) (x : F.obj U) (y : G.obj U) :
    H.map i (app U x y) = app V (F.map i x) (G.map i y)

namespace BilinearMap

variable {R}
variable {F G H : PresheafOfModules.{w} (ringPresheaf R)}

/-- The objectwise tensor-product morphism represented by a compatible bilinear map. -/
noncomputable def toHomApp (b : BilinearMap R F G H) (U : Cᵒᵖ) :
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R) F G).obj U ⟶ H.obj U :=
  ModuleCat.ofHom (TensorProduct.lift (b.app U))

/-- The objectwise bilinear map obtained by evaluating a tensor morphism on pure tensors. -/
noncomputable def ofHomApp
    (f : PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R) F G ⟶ H) (U : Cᵒᵖ) :
    F.obj U →ₗ[R.obj U] G.obj U →ₗ[R.obj U] H.obj U :=
  (TensorProduct.mk (R.obj U) (F.obj U) (G.obj U)).compr₂ (f.app U).hom

end BilinearMap

end PresheafOfModules

