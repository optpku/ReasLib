/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SiteExtComparison
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Forgetting the Galois action in the geometric étale comparison

For a field `k` and a finite commutative coefficient ring `A`,
`ResidualGeometricSiteComparison.forget` takes a discrete `A`-module with
continuous action of the Galois group of an algebraic closure of `k` to
its underlying `A`-module. This is the forgetful functor used to view
Galois-equivariant geometric étale cohomology as ordinary coefficient
modules.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

/- Central trace-coefficient comparison over an arbitrary field. The central
ring A is commutative; this does not impose commutativity on the original R. -/
namespace ResidualGeometricSiteComparison
variable {k : Type u} [Field k]
variable (A : Type (u + 1)) [CommRing A] [Finite A]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} A)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} A),
    (smallEtalePullback f).op.HasLeftKanExtension F]
variable (X : SchemeOverField k) [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- Forget only the specified Galois action, retaining the coefficient module. -/
def forget : DiscreteModuleCat A Gal(AlgebraicClosure k/k) ⥤ ModuleCat.{u + 1} A :=
  (openStabilizer A Gal(AlgebraicClosure k/k)).ι ⋙
    Action.forget (ModuleCat.{u + 1} A) Gal(AlgebraicClosure k/k)

variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} A))]
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} A))

variable [EnoughInjectives (Sheaf (geometricBaseChange X).smallEtaleTopology (ModuleCat.{u + 1} A))]
variable [HasSheafify (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [EnoughInjectives (Sheaf (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [(geometricBaseChange X).smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u + 1} A) AddCommGrpCat.{u + 1})]

end ResidualGeometricSiteComparison
