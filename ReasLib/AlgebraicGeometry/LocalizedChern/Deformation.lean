/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps
public import ReasLib.AlgebraicGeometry.ChowGroup.Envelope
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
import Mathlib.CategoryTheory.Sites.Point.Conservative
import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Stalk
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import ReasLib.CategoryTheory.Sites.FiniteRefinement
import ReasLib.CategoryTheory.Sites.Point.SeparatingSections
import Mathlib.Algebra.Homology.BifunctorShift
import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
import Mathlib.Topology.Sheaves.Points
public import ReasLib.AlgebraicGeometry.LocalizedChern.Situation
public import ReasLib.AlgebraicGeometry.LocalizedChern.GlobalProducer
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward

/-!
# The projection on the affine part of a deformation

For a morphism from a scheme `W` to the projective-line family over `X`,
`affineDeformationProjection` maps the inverse image of the affine-line open
to `X`. It composes the open immersion into `W` and the given morphism with
the first projection from `X ×ₛ ℙ¹ₛ` to `X`.
-/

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
