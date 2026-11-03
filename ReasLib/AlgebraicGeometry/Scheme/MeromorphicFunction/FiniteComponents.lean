/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Affine
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction
public import ReasLib.AlgebraicGeometry.Scheme.WeaklyAssociatedPoints
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ZeroDivisor
public import ReasLib.Topology.Presheaf.Localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Meromorphic functions on schemes with locally finite components

The meromorphic-function sheaf of a scheme whose quasi-compact opens have finitely many
irreducible components can be described using the stalks at the generic points of those
components. This file also records the resulting quasi-coherence and total-quotient properties.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The canonical morphism from the spectrum of the local ring at a generic point to the
scheme. -/
abbrev genericPointStalkMap (η : genericPoints X) :
    Spec (CommRingCat.of (X.presheaf.stalk η.1)) ⟶ X :=
  X.fromSpecStalk η.1

/-- The direct image on `X` of the structure sheaf of the spectrum of the local ring at a
generic point. -/
abbrev genericPointStalkPushforwardSheaf (η : genericPoints X) :
    TopCat.Sheaf CommRingCat X.toTopCat :=
  (TopCat.Sheaf.pushforward CommRingCat (genericPointStalkMap X η).base).obj
    (Spec (CommRingCat.of (X.presheaf.stalk η.1))).sheaf

/-- The product of the direct images of the generic-point local-ring structure sheaves. -/
abbrev genericPointStalkPushforwardProductSheaf :
    TopCat.Sheaf CommRingCat X.toTopCat :=
  ∏ᶜ fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η

namespace Scheme

end Scheme

/-- The submonoid of the local ring at `x` consisting of germs represented locally by
meromorphic-function denominators. -/
noncomputable def meromorphicDenominatorStalk (X : Scheme.{u}) (x : X) :
    Submonoid (X.presheaf.stalk x) :=
  ⨆ (U : X.Opens) (hx : x ∈ U),
    Submonoid.map (X.presheaf.germ U x hx).hom
      ((X.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U))

end AlgebraicGeometry
