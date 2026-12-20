/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField

/-!
# Global sections of residue-field fibres

The structure morphism of a residue-field fibre induces a canonical map from the
residue field to its ring of global sections, constructed using an atlas equalizer.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

/-- The morphism of schemes over `S` from the chosen atlas of the field-valued
fibre `X_ξ` to `Spec κ(ξ)`. -/
noncomputable def genericFiberAtlasOverHom {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (f : X ⟶ Y) (ξ : Points Y) :
    (chosenPresentation (fieldFiber f (FieldValuedPoint.residuePoint ξ))).U ⟶
      (FieldValuedPoint.residuePoint ξ).overObj :=
  yonedaEquiv
    ((chosenPresentation (fieldFiber f (FieldValuedPoint.residuePoint ξ))).atlas ≫
      fieldFiberToSpec f (FieldValuedPoint.residuePoint ξ))

end AlgebraicGeometry.AlgebraicSpace.Hom
