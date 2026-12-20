/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion.Primary
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension

/-!
# Vanishing and finiteness predicates for étale cohomology of curves

This module formulates vanishing of global étale cohomology above degree two
and above degree one in the affine case or for locally `p`-power torsion
coefficients in characteristic `p > 0`. It also formulates finiteness in
every degree for constructible abelian sheaves with local torsion prime to
the characteristic, and for constructible abelian sheaves on proper schemes.
Constructibility uses étale inverse image to test finite local constancy on
the strata.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.CurveCohomology

variable {k : Type u} [Field k]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Y : Scheme.{u}, HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) AddCommGrpCat.{u}]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S),
  ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]

/-- Global étale cohomology vanishes in every degree greater than two. -/
def Vanishing (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∀ degree : ℕ, 2 < degree → IsZero (F.H' degree (globalEtale X.left))

/-- Global étale cohomology on an affine scheme vanishes in degrees greater than one. -/
def AffineVanishing (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  IsAffine X.left → ∀ degree : ℕ, 1 < degree → IsZero (F.H' degree (globalEtale X.left))

/-- In positive characteristic `p`, locally `p`-power torsion coefficients have vanishing
global étale cohomology in degrees greater than one. -/
def PrimaryVanishing (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∀ characteristic : ℕ, 0 < characteristic → ringChar k = characteristic →
    IsLocallyPPowerTorsion characteristic F →
      ∀ degree : ℕ, 1 < degree → IsZero (F.H' degree (globalEtale X.left))

/-- Constructible coefficients locally of torsion prime to the field characteristic
have finite global étale cohomology in every degree. Constructibility uses the canonical
inverse image and finite locally constant abelian sheaves on each stratum. -/
def PrimeToCharFiniteness (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  IsConstructibleEtale
    (fun {Y} inclusion G ↦
      ((smallEtalePullback inclusion).sheafPullback AddCommGrpCat.{u}
        X.left.smallEtaleTopology Y.smallEtaleTopology).obj G)
    (fun {Y} G ↦ IsFiniteLocallyConstantAddCommGrp G) F →
      IsLocallyPrimeToCharTorsion k F →
        ∀ degree : ℕ, Finite (F.H' degree (globalEtale X.left))

/-- Constructible coefficients on a proper scheme have finite global étale cohomology
in every degree. Constructibility uses canonical inverse images and finite locally
constant abelian sheaves. -/
def ProperFiniteness (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  IsProper X.hom →
    IsConstructibleEtale
      (fun {Y} inclusion G ↦
        ((smallEtalePullback inclusion).sheafPullback AddCommGrpCat.{u}
          X.left.smallEtaleTopology Y.smallEtaleTopology).obj G)
      (fun {Y} G ↦ IsFiniteLocallyConstantAddCommGrp G) F →
        ∀ degree : ℕ, Finite (F.H' degree (globalEtale X.left))

end AlgebraicGeometry.Scheme.Etale.CurveCohomology

open AlgebraicGeometry.Scheme.Etale.CurveCohomology

