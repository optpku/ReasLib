/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.FieldPoints

/-!
# Infinitesimal flatness over a Noetherian affine base

A coherent module on an algebraic space locally of finite presentation over a
Noetherian affine base is relatively flat above `V(I)` if its pullback to every
positive ideal-power thickening is relatively flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {A : Type u} [CommRing A]

/-- The infinitesimal neighbourhood `Spec(A ⧸ I ^ n)`, as an algebraic space over
`Spec A`. -/
def idealPowerSpace (I : Ideal A) (n : ℕ) :
    AlgebraicSpace (Spec (CommRingCat.of A)) :=
  ofOver (Over.mk (Spec.quotientMap (R := CommRingCat.of A) (I ^ n)))

/-- The infinitesimal neighbourhood is represented by the affine quotient closed immersion. -/
theorem idealPowerSpace_eq (I : Ideal A) (n : ℕ) :
    idealPowerSpace I n =
      ofOver (Over.mk (Spec.quotientMap (R := CommRingCat.of A) (I ^ n))) :=
  rfl

/-- The canonical inclusion of `Spec(A ⧸ I ^ n)` into the base algebraic space. -/
def idealPowerι (I : Ideal A) (n : ℕ) :
    idealPowerSpace I n ⟶ ofOver (Over.mk (𝟙 (Spec (CommRingCat.of A)))) :=
  ofOverHomMk (Spec.quotientMap (R := CommRingCat.of A) (I ^ n))
    (Category.comp_id (Spec.quotientMap (R := CommRingCat.of A) (I ^ n)))

/-- The infinitesimal inclusion is the algebraic-space morphism induced by the quotient map. -/
theorem idealPowerι_eq (I : Ideal A) (n : ℕ) :
    idealPowerι I n =
      ofOverHomMk (Spec.quotientMap (R := CommRingCat.of A) (I ^ n))
        (Category.comp_id (Spec.quotientMap (R := CommRingCat.of A) (I ^ n))) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Modules
