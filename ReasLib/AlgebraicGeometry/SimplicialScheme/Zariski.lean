/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Site

/-!
# The structure sheaf on the simplicial Zariski site

The structure sheaves of the stages assemble into a ring sheaf on the
identity-stage open-cover site of a simplicial scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject Opposite AlgebraicGeometry
open TopologicalSpace TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

/-- The underlying simplicial space of a simplicial scheme. -/
abbrev forgetToTop : SimplicialObject Scheme.{u} ⥤ SimplicialObject TopCat.{u} :=
  (SimplicialObject.whiskering Scheme TopCat).obj Scheme.forgetToTop

/-- On objects, `forgetToTop` is postcomposition with `Scheme.forgetToTop`. -/
theorem forgetToTop_obj (U : SimplicialObject Scheme.{u}) :
    forgetToTop.obj U = U ⋙ Scheme.forgetToTop :=
  rfl

/-- Components of `forgetToTop.map f` are the underlying maps of the components of `f`. -/
theorem forgetToTop_map_app {V U : SimplicialObject Scheme.{u}} (f : V ⟶ U)
    (n : SimplexCategoryᵒᵖ) :
    (forgetToTop.map f).app n = Scheme.forgetToTop.map (f.app n) :=
  rfl

/-- Restriction of the structure presheaf of a simplicial scheme along a morphism of
diagram opens, assembled from the stagewise map `toRingCatSheafHom`. -/
def structurePresheafMap {U : SimplicialObject Scheme.{u}}
    {W Z : (zariskiSite (forgetToTop.obj U))ᵒᵖ} (η : W ⟶ Z) :
    (U.obj W.unop.base).ringCatSheaf.obj.obj (op W.unop.opens) ⟶
      (U.obj Z.unop.base).ringCatSheaf.obj.obj (op Z.unop.opens) :=
  (U.map η.unop.base).toRingCatSheafHom.hom.app (op W.unop.opens) ≫
    (U.obj Z.unop.base).ringCatSheaf.obj.map
      (homOfLE (fun _ hx ↦ η.unop.mapsTo hx)).op

end AlgebraicGeometry.SimplicialObject
