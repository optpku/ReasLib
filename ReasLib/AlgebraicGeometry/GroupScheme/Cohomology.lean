/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.GroupScheme.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Fppf cohomology of commutative group schemes

The additive sheaf of represented points gives the coefficients for fppf
cohomology and its restriction to the function field of an integral base.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

namespace AlgebraicGeometry.GroupScheme

/-- The additive presheaf of scheme-valued points of a commutative group scheme,
with restriction given by precomposition. -/
def additiveFppfPresheaf {W : Scheme.{u}} (G : GroupScheme W) [IsCommMonObj G.X] :
    (Over W)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive (U.unop ⟶ G.X))
  map f := AddCommGrpCat.ofHom (((yonedaGrp.obj G).map f).hom.toAdditive)
  map_id U := by
    apply AddCommGrpCat.ext
    intro s
    change Additive.ofMul (𝟙 U.unop ≫ s.toMul) = s
    exact congrArg (fun (h : U.unop ⟶ G.X) => Additive.ofMul h)
      (Category.id_comp (Additive.toMul (α := U.unop ⟶ G.X) s))
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro s
    change Additive.ofMul ((g.unop ≫ f.unop) ≫ s.toMul) =
      Additive.ofMul (g.unop ≫ (f.unop ≫ s.toMul))
    exact congrArg Additive.ofMul (Category.assoc _ _ _)

end AlgebraicGeometry.GroupScheme
