/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberRank
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAt

/-!
# Complete dévissages over a point

This file packages the finite scheme-and-module diagram of a complete dévissage over a point of
the base scheme. The one-step conditions are kept as a predicate on explicit diagram data so
that successive cokernels can occur in a homogeneous finite family.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The explicit diagram data satisfy the conditions for a one-step dévissage of `F / X / S`
over `s`. -/
structure IsOneStepDevissageOver {S : Scheme.{u}} (X : Over S) (F : X.left.Modules) (s : S)
    (Z Y : Over S) (i : Z ⟶ X) (π : Z ⟶ Y) (G : Z.left.Modules) : Prop where
  /-- The structure morphism of the source is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType X.hom
  /-- The source module is quasicoherent. -/
  sourceQuasicoherent : F.IsQuasicoherent
  /-- The source module is of finite type. -/
  sourceFiniteType : F.IsFiniteType
  /-- The base scheme is affine. -/
  isAffineS : IsAffine S
  /-- The source scheme is affine. -/
  isAffineX : IsAffine X.left
  /-- The scheme carrying `G` is affine. -/
  isAffineZ : IsAffine Z.left
  /-- The smooth model is affine. -/
  isAffineY : IsAffine Y.left
  /-- The map into the source scheme is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i.left
  /-- The map into the source scheme is of finite presentation. -/
  finitePresentation : Scheme.Hom.FinitePresentation i.left
  /-- The auxiliary module is quasicoherent. -/
  quasicoherent : G.IsQuasicoherent
  /-- The auxiliary module is of finite type. -/
  finiteType : G.IsFiniteType
  /-- Pushing the auxiliary module forward along `i` recovers the source module. -/
  moduleIso : Nonempty (F ≅ (Scheme.Modules.pushforward i.left).obj G)
  /-- The morphism from the auxiliary scheme to the smooth model is finite. -/
  finite : IsFinite π.left
  /-- The structure morphism of the model is smooth. -/
  smooth : Smooth Y.hom
  /-- The fibres of the model over the base are geometrically irreducible. -/
  geometricallyIrreducible : GeometricallyIrreducible Y.hom
  /-- Every model fibre has dimension equal to the support dimension of `F` over `s`. -/
  fiberDimension :
    Y.hom.fiberDimension = fun _ ↦ fiberSupportDimension X.hom F s

namespace IsOneStepDevissageOver

/-- Regard explicit one-step data satisfying `IsOneStepDevissageOver` as the canonical bundled
`OneStepDevissage`. -/
def toOneStepDevissage {S : Scheme.{u}} {X : Over S} {F : X.left.Modules} {s : S}
    {Z Y : Over S} {i : Z ⟶ X} {π : Z ⟶ Y} {G : Z.left.Modules}
    (D : IsOneStepDevissageOver X F s Z Y i π G) :
    @OneStepDevissage S X F D.locallyOfFiniteType D.sourceQuasicoherent D.sourceFiniteType s :=
  @OneStepDevissage.mk S X F D.locallyOfFiniteType D.sourceQuasicoherent D.sourceFiniteType s
    Z Y i π G D.isAffineS D.isAffineX D.isAffineZ D.isAffineY D.isClosedImmersion
    D.finitePresentation D.quasicoherent D.finiteType D.moduleIso D.finite D.smooth
    D.geometricallyIrreducible D.fiberDimension

end IsOneStepDevissageOver

namespace OneStepDevissageAt

variable {S : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [LocallyOfFiniteType X.hom] [F.IsQuasicoherent] [F.IsFiniteType] {x : X.left}

end OneStepDevissageAt

namespace CompleteDevissageOver

namespace Stage

end Stage

end CompleteDevissageOver

namespace CompleteDevissageOver

end CompleteDevissageOver

end AlgebraicGeometry.Scheme.Modules
