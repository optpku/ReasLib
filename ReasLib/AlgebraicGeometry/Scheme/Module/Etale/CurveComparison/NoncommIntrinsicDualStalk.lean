/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCoefficient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearHomStalk

/-!
# The field map at a geometric point for dual stalks

For a scheme over an algebraically closed field `K`, the geometric point gives
a composite from its spectrum to `Spec K`. Applying global sections and the
affine global-sections isomorphisms yields `fieldMap`, the homomorphism from
`K` to the field of the point used for the roots-of-unity coefficients.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace NoncommIntrinsicDualStalk
variable {K : Type u} [Field K] [hclosed : IsAlgClosed K]
variable (X : SchemeOverField K) [ConnectedSpace X.left] (xbar : GeometricPoint X.left)
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]

variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify X.left.smallEtaleTopology
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]

/-- The ground-field embedding is read from the geometric point's actual
structure morphism, using the affine global-sections counits. -/
def fieldMap : K →+* xbar.K :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    Scheme.Γ.map (xbar.hom ≫ X.hom).op ≫
    (Scheme.ΓSpecIso (CommRingCat.of xbar.K)).hom).hom

variable (hΛ : IsUnit (Nat.card Λ : K))
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))
variable [hF : Sheaf.IsFiniteTypeLocallyConstantModule F]

end NoncommIntrinsicDualStalk
