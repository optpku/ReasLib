/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion

/-!
# Module-valued geometric étale cohomology

This leaf owns ordinary and compactly supported geometric étale cohomology of a
sheaf of `Λ`-modules, extracted as site cohomology of the restriction to
`X_k̄` (respectively of the extension by zero along a compactification).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open Opposite
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {Λ : Type (u + 1)} [CommRing Λ]
variable (X : SchemeOverField k)

variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify (geometricBaseChange X).smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ P : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (smallEtalePullback (geometricToArithmeticHom X)).op.HasLeftKanExtension P]
variable [HasSheafify (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt (Sheaf (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [(geometricBaseChange X).smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]

/-- Restriction of a sheaf of `Λ`-modules to the geometric fibre `X_k̄`. -/
def geometricModuleRestriction
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Sheaf (geometricBaseChange X).smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  ((smallEtalePullback (geometricToArithmeticHom X)).sheafPullback (ModuleCat.{u + 1} Λ)
      X.left.smallEtaleTopology (geometricBaseChange X).smallEtaleTopology).obj F

/-- Unfolding of geometric restriction as small-étale sheaf pullback along
`X_k̄ ⟶ X`. -/
theorem geometricModuleRestriction_eq
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    geometricModuleRestriction X F =
      ((smallEtalePullback (geometricToArithmeticHom X)).sheafPullback (ModuleCat.{u + 1} Λ)
          X.left.smallEtaleTopology (geometricBaseChange X).smallEtaleTopology).obj F :=
  rfl

variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [Etale (Compactification.Of.ι P)]
variable [HasWeakSheafify P.obj.right.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify
    (FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom).smallEtaleTopology
    (ModuleCat.{u + 1} Λ)]
variable [∀ G : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension G]
variable [∀ G : P.obj.right.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (smallEtalePullback
        (FieldExtension.toSource k (AlgebraicClosure k) P.obj.right.hom)).op.HasLeftKanExtension G]
variable [HasSheafify
    (FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom).smallEtaleTopology
    AddCommGrpCat.{u + 1}]
variable [HasExt
    (Sheaf
      (FieldExtension.baseChange k (AlgebraicClosure k)
        P.obj.right.hom).smallEtaleTopology
      AddCommGrpCat.{u + 1})]
variable [(FieldExtension.baseChange k (AlgebraicClosure k)
      P.obj.right.hom).smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]

end AlgebraicGeometry.SchemeOverField
