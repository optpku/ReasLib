/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.MvPolynomial.Solution
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.RingTheory.RingHom.Fiber.ResidueField
public import ReasLib.RingTheory.AlgHom.Lifting
public import ReasLib.RingTheory.RingHom.SmallExtension
public import ReasLib.RingTheory.RingHom.SquareZero.Local
public import ReasLib.RingTheory.Smooth.AtPrime
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Approximation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.Approximation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.GRingNecessity.Basic

/-!
# Necessity of the G-ring hypothesis for approximating versal objects

For a Noetherian ring `Λ` and a maximal ideal `m`, characteristic groupoids of
factorizations through `U ⨿ Spec(C)` are limit preserving on objects and carry
an effective versal formal object over `Λ_m^∧`. If every such groupoid admits
an approximate versal object, then `Λ_m` is a G-ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Groupoids.Hom
open AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity
open CategoryTheory.FiberedCategoryOver.Groupoids
open PrimeSpectrum
open Algebra.IsSmoothAt

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity

variable {Λ : Type u} [CommRing Λ] [noetherian : IsNoetherianRing Λ]
variable (m : MaximalSpectrum Λ)

/-- A maximal ideal `mA` of a `Λ`-algebra lies over `m` and identifies residue fields `κ(m) =
κ(mA)`. -/
def ResidueOverMaximal {A : Type u} [CommRing A] [Algebra Λ A]
    (mA : MaximalSpectrum A) : Prop :=
  PrimeSpectrum.comap (algebraMap Λ A) mA.toPrimeSpectrum = m.toPrimeSpectrum ∧
    RingHom.ResidueField.IsBijectiveAt (algebraMap Λ A) mA.toPrimeSpectrum

variable {C : Type u} [CommRing C] [Algebra Λ C]

variable (φ : C →ₐ[Λ] CompletedLocalRing m.toPrimeSpectrum)

end AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity
