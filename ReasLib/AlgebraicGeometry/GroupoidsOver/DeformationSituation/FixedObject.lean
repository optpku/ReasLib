/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation

/-!
# Deformation situations over a fixed object

Transport of coefficient rings and kernel modules along equality of objects
over affine spectra.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.DeformationSituation

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}

/-- A deformation situation lies over a fixed object when their underlying
objects over spectra agree. -/
def IsOver (σ : DeformationSituation X) (ξ : ObjectOverSpec X) : Prop :=
  σ.toObjectOverSpec = ξ

/-- The identity coefficient homomorphism transported between situations over
the same object. -/
def ringHomIdOver {σ τ : DeformationSituation X} {ξ : ObjectOverSpec X}
    (hσ : σ.IsOver ξ) (hτ : τ.IsOver ξ) : σ.carrier →+* τ.carrier :=
  Eq.recOn (motive := fun (η : ObjectOverSpec X) (_ : σ.toObjectOverSpec = η) ↦
    σ.carrier →+* η.carrier) (hσ.trans hτ.symm) (RingHom.id σ.carrier)

/-- The identity arrow on the fixed object transported between two situations. -/
def objHomIdOver {σ τ : DeformationSituation X} {ξ : ObjectOverSpec X}
    (hσ : σ.IsOver ξ) (hτ : τ.IsOver ξ) : τ.obj ⟶ σ.obj :=
  eqToHom ((congrArg ObjectOverSpec.obj hτ).trans (congrArg ObjectOverSpec.obj hσ).symm)

/-- The stored square-zero extension transported to the fixed coefficient ring. -/
def toCarrierOverMap {σ : DeformationSituation X} {ξ : ObjectOverSpec X}
    (hσ : σ.IsOver ξ) : RingHom.SquareZeroExtension.Map σ.source ξ.carrier :=
  Eq.recOn (motive := fun (η : ObjectOverSpec X) (_ : σ.toObjectOverSpec = η) ↦
    RingHom.SquareZeroExtension.Map σ.source η.carrier) hσ σ.extension

/-- The homomorphism of the transported square-zero extension. -/
abbrev toCarrierOver {σ : DeformationSituation X} {ξ : ObjectOverSpec X}
    (hσ : σ.IsOver ξ) : σ.source →+* ξ.carrier :=
  (toCarrierOverMap hσ).hom

/-- The transported homomorphism is a square-zero extension. -/
theorem toCarrierOver_isSquareZero {σ : DeformationSituation X}
    {ξ : ObjectOverSpec X} (hσ : σ.IsOver ξ) :
    (toCarrierOver hσ).IsSquareZeroExtension :=
  (toCarrierOverMap hσ).property

end AlgebraicGeometry.GroupoidsOver.DeformationSituation
