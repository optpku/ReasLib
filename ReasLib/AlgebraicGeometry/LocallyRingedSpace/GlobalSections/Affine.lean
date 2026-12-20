/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms to affine schemes from global sections

The `Γ ⊣ Spec` adjunction identifies morphisms from a locally ringed space to
an affine scheme with contravariant maps on global sections.  This file owns
the transported equivalences, point formulas, and the complementary-open
affineness criterion.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

namespace GlobalSections

/-- Morphisms `X ⟶ Spec R` are equivalent to ring maps `R ⟶ Γ(X)`. -/
@[stacks 01I1 "morphisms to an affine spectrum"]
noncomputable def homEquivSpec (X : LocallyRingedSpace.{u}) (R : CommRingCat.{u}) :
    (X ⟶ (Spec R).toLocallyRingedSpace) ≃
      (R ⟶ LocallyRingedSpace.Γ.obj (op X)) :=
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm.trans
    (CategoryTheory.opEquiv _ _)

/-- Morphisms from `X` to an affine scheme `Y` are equivalent to maps
`Γ(Y) ⟶ Γ(X)`. -/
@[stacks 01I1]
noncomputable def homEquivAffine
    {X : LocallyRingedSpace.{u}} {Y : Scheme.{u}} [IsAffine Y] :
    (X ⟶ Y.toLocallyRingedSpace) ≃
      (Scheme.Γ.obj (op Y) ⟶ LocallyRingedSpace.Γ.obj (op X)) :=
  ((Iso.refl X).homCongr
      (Scheme.forgetToLocallyRingedSpace.mapIso Y.isoSpec)).trans <|
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X
      (op (Scheme.Γ.obj (op Y)))).symm.trans <|
        CategoryTheory.opEquiv _ _

end GlobalSections

namespace Hom

end Hom

end AlgebraicGeometry.LocallyRingedSpace
