/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Distance
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.AdicCompletion.CompleteModule

/-!
# Local rings in affine formal algebraization

At a point of the open subscheme, this file extends the defining ideal of the
affine algebraization setup to the local ring and forms the adic completion
with respect to that ideal. It identifies the open and ambient stalk rings and
defines the extensions of the defining ideal and the stalk maximal ideal to
the completed ring.

It also identifies points of the closed fibre that lie over the open subscheme
and defines the closed subset of the fibre cut out by the image of the auxiliary
ideal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The canonical map from `A` to the local ring of `U` at `y`. -/
noncomputable def localRingMap (S : AffineAlgebraizationSetup A) (y : S.U) :
    A →+* (S.U.toScheme).presheaf.stalk y :=
  ((S.U.toScheme).presheaf.germ ⊤ y (Set.mem_univ y)).hom.comp
    (Scheme.Hom.sectionsMap S.U.ι ⊤)

/-- The extension of the defining ideal `S.I` to the stalk of `U` at `y`. -/
noncomputable def stalkIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    Ideal ((S.U.toScheme).presheaf.stalk y) :=
  S.I.map (localRingMap S y)

/-- The canonical identification of the local rings on `U` and `X` at `y`, used to compare their `I`-adic completions. -/
noncomputable def openStalkRingEquiv (S : AffineAlgebraizationSetup A) (y : S.U) :
    (S.U.toScheme).presheaf.stalk y ≃+* S.X.presheaf.stalk (S.U.ι y) :=
  (S.U.stalkIso y).commRingCatIsoToRingEquiv

/-- The canonical map from `A` to the ambient stalk of `X` at the image of `y`. -/
noncomputable def ambientLocalRingMap (S : AffineAlgebraizationSetup A) (y : S.U) :
    A →+* S.X.presheaf.stalk (S.U.ι y) :=
  (openStalkRingEquiv S y).toRingHom.comp (localRingMap S y)

/-- The `I`-adic completed local ring of `U` at `y`. -/
abbrev completedLocalRing (S : AffineAlgebraizationSetup A) (y : S.U) :=
  AdicCompletion (stalkIdeal S y) ((S.U.toScheme).presheaf.stalk y)

/-- The extension of `S.I` to the completed local ring at `y`. -/
noncomputable def completedIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    Ideal (completedLocalRing S y) :=
  (stalkIdeal S y).map
    (algebraMap ((S.U.toScheme).presheaf.stalk y) (completedLocalRing S y))

/-- The extension of the stalk maximal ideal to the `I`-adic completed local ring. -/
noncomputable def completedMaximalIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    Ideal (completedLocalRing S y) := by
  letI : IsLocalRing ((S.U.toScheme).presheaf.stalk y) :=
    S.U.toScheme.toLocallyRingedSpace.isLocalRing y
  exact (IsLocalRing.maximalIdeal ((S.U.toScheme).presheaf.stalk y)).map
    (algebraMap ((S.U.toScheme).presheaf.stalk y) (completedLocalRing S y))

/-- Embed an extended natural number in the extended integers. -/
def enatToEInt (n : ℕ∞) : EInt :=
  (WithTop.map Int.ofNat n : WithTop ℤ)

/-- A point of `Y` lying over `U`, regarded as the corresponding point of `U`. -/
def closedFiberOpenPoint (S : AffineAlgebraizationSetup A) (y : S.Y)
    (hy : S.y y ∈ S.U) : S.U :=
  ⟨S.y y, hy⟩

/-- The closed subset `Z ⊆ Y` cut out by the image of `S.a` in `A ⧸ S.I`. -/
noncomputable def algebraizationClosedSubset (S : AffineAlgebraizationSetup A) : Closeds S.Y :=
  (Scheme.idealSheafDataOfIdealOnSpec
    (S.a.map (Ideal.Quotient.mk S.I))).support

end AlgebraicGeometry.Scheme.CoherentFormalModules
