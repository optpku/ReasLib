/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

/-- The étale cohomology presheaf on `Y.Etale` obtained by pulling back the degree-`p`
cohomology presheaf along `smallEtalePullback f`. -/
def etalePullbackCohomologyPresheaf
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (p : ℕ) :
    Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (presheafInverseImage (smallEtalePullback f) AddCommGrpCat.{u}).obj
    ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology p).obj F)

/-- Evaluation of `etalePullbackCohomologyPresheaf` at `V` is the cohomology of `F` on
the base-change object `(smallEtalePullback f).obj V`. -/
theorem etalePullbackCohomologyPresheaf_obj
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (p : ℕ) (V : Y.Etale) :
    (etalePullbackCohomologyPresheaf f F p).obj (op V) =
      (F.cohomologyPresheaf p).obj (op ((smallEtalePullback f).obj V)) :=
  rfl

variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme
