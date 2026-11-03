/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.QCoh.Basic
public import ReasLib.AlgebraicGeometry.SimplicialScheme.Module.LocalPresentation
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Components of modules on a simplicial scheme

Restriction to a stage and the pullback comparisons along simplex operators.
-/

-- Exposed constructions use private implementation bodies without exporting their names.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty Opposite AlgebraicGeometry
open TopCat TopologicalSpace
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

namespace QCoh

end QCoh

private def moduleComponentHom {U : SimplicialObject Scheme.{u}} {n : SimplexCategoryᵒᵖ}
    {W Z : (Opens ((forgetToTop.obj U).obj n))ᵒᵖ} (f : W ⟶ Z) :
    DiagramOpens.ofOpens (forgetToTop.obj U) n Z.unop ⟶
      DiagramOpens.ofOpens (forgetToTop.obj U) n W.unop :=
  DiagramOpens.homOfLE (leOfHom f.unop)

private def simplexDiagramHom (U : SimplicialObject Scheme.{u})
    {n m : SimplexCategory} (φ : n ⟶ m)
    (V : Opens ((forgetToTop.obj U).obj (op n))) :
    DiagramOpens.ofOpens (forgetToTop.obj U) (op m)
        ((Opens.map ((forgetToTop.obj U).map φ.op)).obj V) ⟶
      DiagramOpens.ofOpens (forgetToTop.obj U) (op n) V :=
  DiagramOpens.homMk φ.op (fun _ hx ↦ hx)

private theorem simplexDiagramHom_base (U : SimplicialObject Scheme.{u})
    {n m : SimplexCategory} (φ : n ⟶ m)
    (V : Opens ((forgetToTop.obj U).obj (op n))) :
    (simplexDiagramHom U φ V).base = φ.op := rfl

end AlgebraicGeometry.SimplicialObject
