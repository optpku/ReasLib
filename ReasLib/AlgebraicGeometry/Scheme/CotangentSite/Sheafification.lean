/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.AffineRealization
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.AlgebraicGeometry.Scheme.Sites.FunctionSheaves
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Associated structure sheaves of polynomial affine diagrams

Global functions on the target and on the open vertex specify presheaves.
Their associated sheaves are formed after lifting coefficients to the successor
universe. In particular, raw target functions are not asserted to satisfy the
sheaf condition for empty coverings. The topology includes all inherited
Zariski coverings. A common construction for schemes and algebraic spaces over
a base site is a natural further generalization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

variable (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]

/-- The topology on polynomial affine diagrams inherited from the small Zariski site. -/
abbrev topology : GrothendieckTopology (category Λ X) :=
  (forgetZariski Λ X).inheritedTopology X.smallZariskiTopology

/-- The raw presheaf of global functions on the affine target. -/
def structurePresheafComm : (category Λ X)ᵒᵖ ⥤ CommRingCat.{u} :=
  Scheme.Site.commStructurePresheaf (affineRealization Λ X)

/-- Raw affine-target functions evaluate to the global sections of the target scheme. -/
theorem structurePresheafComm_obj (P : category Λ X) :
    (structurePresheafComm Λ X).obj (op P) = Γ(P.right.obj.left, ⊤) := rfl

/-- The raw presheaf of functions on the open vertex. -/
def inverseImageStructurePresheafComm : (category Λ X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (forgetZariski Λ X).op ⋙
    Scheme.Site.commStructurePresheaf (SmallStandardTopology.toScheme .zariski X)

/-- Raw open-vertex functions evaluate to the global sections of the open subscheme. -/
theorem inverseImageStructurePresheafComm_obj (P : category Λ X) :
    (inverseImageStructurePresheafComm Λ X).obj (op P) = Γ(P.left.left, ⊤) := rfl

end AlgebraicGeometry.Scheme.CotangentSite
