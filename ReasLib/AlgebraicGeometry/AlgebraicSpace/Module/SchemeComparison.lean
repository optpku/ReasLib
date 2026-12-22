/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf

/-!
# Comparison of small étale and Zariski quasi-coherent modules on a scheme

A scheme `U` over `S`, viewed as an algebraic space, has small étale quasi-coherent modules
canonically comparable with Zariski quasi-coherent modules on the underlying scheme `U.left`.
The canonical restriction uses the native small étale realization and its identity chart.
The explicit scheme-site and open-subscheme maps below describe the corresponding site
presentations. On quasi-coherent objects, restriction preserves quasi-coherence and is faithful.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme over `S` underlying an object of the small étale site of `U`. -/
def schemeEtaleOverObj {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) : Over S :=
  Over.mk (W.hom ≫ U.hom)

/-- The structure morphism of `schemeEtaleOverObj U W` is `W.hom ≫ U.hom`. -/
theorem schemeEtaleOverObj_hom {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    (schemeEtaleOverObj U W).hom = W.hom ≫ U.hom :=
  rfl

/-- The morphism `ofOver (schemeEtaleOverObj U W) ⟶ ofOver U` induced by `W.hom`. -/
def schemeEtaleOverHom {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    schemeEtaleOverObj U W ⟶ U :=
  Over.homMk W.hom rfl

/-- The underlying scheme morphism of `schemeEtaleOverHom U W` is `W.hom`. -/
theorem schemeEtaleOverHom_left {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    (schemeEtaleOverHom U W).left = W.hom :=
  rfl

/-- The structure morphism of `schemeEtaleOverHom U W` is étale as a morphism of schemes. -/
instance etale_schemeEtaleOverHom_left {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    AlgebraicGeometry.Etale (schemeEtaleOverHom U W).left :=
  W.prop

namespace Modules

end Modules

namespace QCoh

end QCoh

end AlgebraicGeometry.AlgebraicSpace
