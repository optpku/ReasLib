/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.GraphClass
public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension
public import ReasLib.AlgebraicGeometry.BivariantClass.GysinAtInfinity.Pushforward
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/-- Projection from the inverse image of the affine-line part of a compactification to `X`. -/
def affineDeformationProjection
    {S : Scheme.{u}} {X : Over S} {W : Scheme.{u}}
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (b ⁻¹ᵁ BivariantClass.GysinAtInfinity.affinePart X).toScheme ⟶ X.left :=
  (b ⁻¹ᵁ BivariantClass.GysinAtInfinity.affinePart X).ι ≫ b ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- `affineDeformationProjection` is induced by the first projection of
`X ×ₛ ℙ¹ₛ`. -/
theorem affineDeformationProjection_def
    {S : Scheme.{u}} {X : Over S} {W : Scheme.{u}}
    (b : W ⟶ ProjectiveLineFamily.space X) :
    affineDeformationProjection b =
      (b ⁻¹ᵁ BivariantClass.GysinAtInfinity.affinePart X).ι ≫ b ≫
        pullback.fst X.hom (ProjectiveSpace.toBase 1 S) := rfl

namespace ClassConstruction

end ClassConstruction

namespace GlobalProducer

end GlobalProducer

namespace ClassConstruction

end ClassConstruction

end AlgebraicGeometry.LocalizedChern
