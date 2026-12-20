/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion.Locality
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.GlobalSections.AffineKernel
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenImmersion
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine models of closed immersions

Closed immersions into affine schemes are classified using the canonical
kernel ideal on global sections. The same API applies after restriction to
an affine chart of an arbitrary target scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

namespace AffineQuotient

/-- The map from the coordinate ring of an affine target to the global
sections of the source. -/
@[stacks 01IN "global-sections map of an affine closed subspace"]
def sectionsMap
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    CommRingCat.of R ⟶ LocallyRingedSpace.Γ.obj (Opposite.op Z) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ LocallyRingedSpace.Γ.map i.op

/-- The spectrum of the quotient by the global-sections kernel ideal. -/
@[stacks 01IN "canonical affine quotient spectrum"]
abbrev spec
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) : Scheme.{u} :=
  Spec (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal))

/-- The map from the quotient coordinate ring to the global sections of the
source, induced by the universal property of the quotient by a kernel. -/
@[stacks 01IN "affine quotient-to-sections map"]
def quotientToSections
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal) ⟶
      LocallyRingedSpace.Γ.obj (Opposite.op Z) :=
  CommRingCat.ofHom (sectionsMap i).hom.kerLift

/-- The canonical inclusion of the affine quotient into the original affine
target. -/
@[stacks 01IN "canonical affine quotient inclusion"]
def ι
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    (spec i).toLocallyRingedSpace ⟶
      (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
  (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk i.globalSectionsKernelIdeal))).toLRSHom

/-- The canonical comparison from a locally ringed space over `Spec R` to the
spectrum of the quotient by its global-sections kernel. -/
@[stacks 01IN "canonical affine quotient comparison"]
def comparison
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    Z ⟶ (spec i).toLocallyRingedSpace :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv Z
    (Opposite.op (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal)))
    (quotientToSections i).op

end AffineQuotient

namespace AffineChart

/-- The canonical restriction of a morphism to a chosen affine chart, followed by the chart
identification with an affine spectrum. -/
@[stacks 01IN "canonical morphism over an affine chart"]
noncomputable abbrev restrictedMap
    {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) {R : Type u} [CommRing R]
    (U : Opens X) (eU : X.restrict U.isOpenEmbedding ≅
      (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    Z.restrict (i.preimageOpen U).isOpenEmbedding ⟶
      (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
  i.restrictToPreimageOpen U ≫ eU.hom

end AffineChart

namespace AffineOpen

/-- The canonical locally-ringed-space identification of an affine open with the spectrum of its
section ring. -/
@[stacks 01IN "affine-open target identification"]
noncomputable abbrev targetIso {X : Scheme.{u}} (U : X.affineOpens) :
    X.toLocallyRingedSpace.restrict U.1.isOpenEmbedding ≅
      (Spec (CommRingCat.of Γ(X, U))).toLocallyRingedSpace :=
  Scheme.forgetToLocallyRingedSpace.mapIso U.2.isoSpec

/-- The canonical restriction to an affine open, viewed as a morphism to the spectrum of its
section ring. -/
@[stacks 01IN "canonical morphism over an affine open"]
noncomputable abbrev restrictedMap
    {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ X.toLocallyRingedSpace) (U : X.affineOpens) :
    Z.restrict (i.preimageOpen U.1).isOpenEmbedding ⟶
      (Spec (CommRingCat.of Γ(X, U))).toLocallyRingedSpace :=
  AffineChart.restrictedMap i U.1 (targetIso U)

end AffineOpen

end AlgebraicGeometry.LocallyRingedSpace.Hom
